theory Kolmogorov_Inequality
  imports "HOL-Probability.Probability"
    "Lp.Lp"
    Filtration_Sequence_Auxiliary
begin

text\<open>helper lemmas for Kolmogorov\<close>
primrec list_of_list :: "'a list \<Rightarrow> 'a list list" where
"list_of_list [] = []" |
"list_of_list (x#xs) = ([x])#(list_of_list xs)"

definition list_from_fun :: "nat \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a list" where
"list_from_fun len f = map f [0..<len]"

lemma list_from_fun_length:"length (list_from_fun len f) = len"
  by (simp add: list_from_fun_def)

lemma list_from_fun_correct:"\<forall>n<len. (list_from_fun len f)!n = f n"
proof -
  {fix n :: nat
    assume "n<len"
    then have "(list_from_fun len f)!n = f n"
    proof (cases "len = 0")
      case True
      then show ?thesis
        using \<open>n<len\<close> 
        by auto
    next
      case False
      then show ?thesis
        by (simp add: \<open>n<len\<close> list_from_fun_def)
    qed}
  then show ?thesis
    by blast
qed

lemma lollen:"length (list_of_list A) = length A"
proof (induction A)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case by simp
qed

lemma loladd:"list_of_list (A@B) = (list_of_list A)@(list_of_list B)"
proof (induction A)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by simp
qed

lemma lolcorrect:"\<forall>i\<in>{0..<length A}. (list_of_list A)!i=[A!i]"
proof (induction A)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then have "list_of_list (x#xs) = [x]#(list_of_list xs)"
    by auto
  then have "\<And>i. list_of_list (x#xs)!i = (if i=0 then [x] else (list_of_list xs)!(i-1))"
    by force
  then show ?case
    using Cons 
    by auto
qed

lemma lolrev:"list_of_list (rev A) = rev (list_of_list A)"
proof (induction A)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have "rev (list_of_list (x#xs)) = rev ([x]#(list_of_list xs))"
    by simp
  then have "rev (list_of_list (x#xs)) = (rev (list_of_list xs))@[[x]]"
    by simp
  then have "rev (list_of_list (x#xs)) = (list_of_list (rev xs)@[[x]])"
    using Cons
    by simp
  then have "rev (list_of_list (x#xs)) = (list_of_list (rev xs)@(list_of_list [x]))"
    by simp
  then have "rev (list_of_list (x#xs)) = (list_of_list ((rev xs)@[x]))"
    using loladd Cons
    by metis
  then show ?case 
    by simp
qed

lemma lollenlen:
  shows "\<forall>i<length (list_of_list A). length ((list_of_list A)!i) = 1"
proof (cases "length A>0")
  case True
  have "\<forall>i. (i\<in>{0..<length A}) = (i\<in>{0..length (list_of_list A)-1})"
    using True Suc_diff_1 atLeastLessThanSuc_atLeastAtMost lollen
    by metis
  then show ?thesis
    using lolcorrect
    by fastforce
next
  case False
  then show ?thesis
    by simp
qed

lemma set_integral_const:
  fixes A :: "'a set" and Y :: "'a measure" and r :: real
  assumes "A \<in> sets Y"
  shows "(\<integral>x\<in>A. r \<partial>Y) = r * measure Y A"
proof -
  have "(\<integral>x\<in>A. r \<partial>Y) = (\<integral>x. (indicat_real A x *\<^sub>R r) \<partial>Y)"
    using set_lebesgue_integral_def 
    by blast
  then have "(\<integral>x\<in>A. r \<partial>Y) = (\<integral>x. (indicat_real A x * r) \<partial>Y)"
    using real_scaleR_def lebesgue_integral_def
    by presburger
  then have "(\<integral>x\<in>A. r \<partial>Y) = r * (\<integral>x. (indicat_real A x) \<partial>Y)"
    by simp
  then show ?thesis
    using Bochner_Integration.integral_indicator 
    by (simp add: assms(1))
qed

lemma set_integral_ge:
  fixes A :: "'a set" and Y :: "'a measure" and f :: "'a \<Rightarrow> real" and r :: real
  assumes "A \<in> sets Y" "\<forall>x\<in>A. f x \<ge> r" "set_integrable Y A f" "emeasure Y A < \<infinity>"
  shows "(\<integral>x\<in>A. (f x) \<partial>Y) \<ge> r * measure Y A"
proof -
  have "set_integrable Y A (\<lambda>x. r)"
    using assms(1,4) integrable_indicator real_scaleR_def set_integrable_def
    by fast
  then have "(\<integral>x\<in>A. (f x) \<partial>Y) \<ge> (\<integral>x\<in>A. r \<partial>Y)"
    using assms(2,3) set_integral_mono 
    by fast
  then show ?thesis
    using set_integral_const assms(1) 
    by metis
qed

lemma integral_ge_set_integral_pos:
  fixes A :: "'a set" and Y :: "'a measure" and f :: "'a \<Rightarrow> real"
  assumes "A \<in> sets Y" "\<forall>x. f x \<ge> 0" "integrable Y f" "finite_measure Y"
  shows "(\<integral>x. (f x) \<partial>Y) \<ge> (\<integral>x\<in>A. (f x) \<partial>Y)"
proof -
  have 0:"(space Y-A) \<in> sets Y"
    using assms(1) 
    by blast
  have "\<forall>S. emeasure Y S < \<infinity>"
    using assms(4) finite_measure.emeasure_finite top.not_eq_extremum
    by auto
  then have 1:"set_integrable Y A f \<and> set_integrable Y (space Y - A) f"
    using assms(1,3) integrable_mult_indicator set_integrable_def 0 
    by metis
  have 2:"A\<union>((space Y)-A) = space Y"
    using Diff_partition assms(1) sets.sets_into_space
    by fast
  then have "(\<integral>x. (f x) \<partial>Y) = (\<integral>x\<in>space Y. (f x) \<partial>Y)"
    by (simp add: assms(3) set_integral_space)
  then have 3:"(\<integral>x. (f x) \<partial>Y) = (\<integral>x\<in>A. (f x) \<partial>Y) + (\<integral>x\<in>(space Y-A). (f x) \<partial>Y)"
    using 1 2 Diff_disjoint set_integral_Un
    by metis
  have "(\<integral>x\<in>(space Y-A). (f x) \<partial>Y) \<ge> 0 * measure Y (space Y-A)"
    using 0 assms(2) 1 \<open>\<forall>S. emeasure Y S < \<infinity>\<close> set_integral_ge 
    by blast
  then have "(\<integral>x\<in>(space Y-A). (f x) \<partial>Y) \<ge> 0"
    by argo
  then show ?thesis
    using 3 
    by linarith
qed

lemma set_integral_add_M:
  fixes f g :: "'a \<Rightarrow> real"
    and M :: "'a measure"
    and A :: "'a set"
  assumes "integrable M f" "integrable M g" "A \<in> sets M"
  shows "(\<integral>x\<in>A. (f x + g x) \<partial>M) = (\<integral>x\<in>A. (f x) \<partial>M) + (\<integral>x\<in>A. (g x) \<partial>M)"
proof -
  have "set_integrable M A f \<and> set_integrable M A g"
    using assms integrable_mult_indicator set_integrable_def
    by metis
  then show ?thesis
    using set_integral_add 
    by blast
qed


lemma (in prob_space) AE_add_eq:
  fixes f g h :: "'a \<Rightarrow> real" and fr gr :: real
  assumes "AE x in M. f x = fr" "AE x in M. g x = gr" "f \<in> borel_measurable M" 
    "g \<in> borel_measurable M"
  shows "AE x in M. f x + g x = fr + gr"
proof -
  have 0:"(AE x in M. f x = fr \<and> g x = gr) \<and> {x\<in>space M. f x = fr \<and> g x = gr}\<in>events"
    using assms eventually_conj 
    by simp
  then show ?thesis 
    by fast
qed

lemma (in prob_space) AE_sum_eq:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real" and fr :: "nat \<Rightarrow> real" and n :: nat
  assumes "\<forall>i\<in>{0..n}. AE x in M. f i x = fr i" "\<forall>i\<in>{0..n}. f i \<in> borel_measurable M"
  shows "AE x in M. (\<Sum>i\<in>{0..n}. f i x) = (\<Sum>i\<in>{0..n}. fr i)"
proof (insert assms, induction n)
  case 0
  then show "AE x in M. (\<Sum>i\<in>{0..0}. f i x) = (\<Sum>i\<in>{0..0}. fr i)"
    using assms(1) by simp
next
  case (Suc m)
  then show ?case
    using AE_add_eq Suc assms
    by force
qed

lemma (in prob_space) AE_part_sum_eq:
  fixes f h :: "nat \<Rightarrow> 'a \<Rightarrow> real" and fr :: "nat \<Rightarrow> real" and m n :: nat
  assumes "\<forall>i\<in>{m..m+n}. AE x in M. f i x = fr i" "\<forall>i\<in>{m..m+n}. f i \<in> borel_measurable M"
  shows "AE x in M. (\<Sum>i\<in>{m..m+n}. f i x) = (\<Sum>i\<in>{m..m+n}. fr i)"
proof -
  have "\<And>x. {m..m+n} = ((+) m) ` {0..n}"
    by simp
  then have "\<And>x. (\<Sum>i\<in>((+) m) ` {0..n}. f i x) = (\<Sum>i\<in>{m..m+n}. f i x)
      \<and> (\<Sum>i\<in>((+) m) ` {0..n}. fr i ) = (\<Sum>i\<in>{m..m+n}. fr i)"
    by presburger
  then have 1:"\<And>x. (\<Sum>i\<in>{0..n}. f (i+m) x) = (\<Sum>i\<in>{m..m+n}. f i x)
      \<and> (\<Sum>i\<in>{0..n}. fr (i+m)) = (\<Sum>i\<in>{m..m+n}. fr i)"
    using image_add_atLeastAtMost sum.cong sum.shift_bounds_cl_nat_ivl
    by (metis (mono_tags, lifting))
  have "\<forall>i\<in>{0..n}. AE x in M. f (i+m) x = fr (i+m) \<and> f (i+m) \<in> borel_measurable M"
    using assms
    by auto
  then have "AE x in M. (\<Sum>i\<in>{0..n}. f (i+m) x) = (\<Sum>i\<in>{0..n}. fr (i+m))"
    using AE_sum_eq
    by auto
  then show ?thesis
    using 1 
    by force
qed

lemma (in finite_measure) integrable_second_moment:
  fixes X Y :: "'a \<Rightarrow> real"
  assumes "X \<in> borel_measurable M" "Y \<in> borel_measurable M"
    "integrable M (\<lambda>x. (X x)^2)" "integrable M (\<lambda>x. (Y x)^2)"
  shows "integrable M (\<lambda>x. (X x) * (Y x))"
  using assms Holder_inequality(1) [where ?p="2" and ?q="2" and ?f="X" and ?g="Y" and ?M="M"]
  by auto

subsection\<open>Kolmogorov inequality: more general than the typical statement,
as there is no requirement for independent random variables, but random variables can be
dependent on natural filtrations from sequences of other random variables\<close>
lemma (in prob_space) kolmogorov_inequality: 
  fixes f g :: "nat \<Rightarrow> 'a \<Rightarrow> real" 
    and m :: nat
    and \<epsilon> :: real
  assumes f2int:"\<forall>n. integrable M (\<lambda>x. (f n x)^2)" and
    gint:"\<forall>n. integrable M (g n)" and
    fexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f (Suc n)) x = 0" and
    epos:"\<epsilon>>0" and
    fadg:"\<forall>n. f n \<in> borel_measurable (filtration_sequence n M g borel)"
  shows "prob {x\<in>space M. Max ((\<lambda>k. \<bar>(\<Sum>i\<in>{0..k}. f i x)\<bar>) ` {0..m}) \<ge> \<epsilon>} 
    \<le> (\<Sum>i\<in>{0..m}. expectation (\<lambda>x. (f i x)^2)) / (\<epsilon>^2)"
proof -
  have fint:"\<forall>n. integrable M (f n)"
    using f2int assms filtration_sequence_filtration(2) integrableD(1) measurable_from_subalg 
      square_integrable_imp_integrable
    by metis
  then have fmes:"\<forall>n. f n \<in> borel_measurable M"
    by blast
  have fexptr:"\<forall>n. \<forall>k>n. AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f k)) x = 0"
    using real_cond_exp_Suc_r_imp_AE_geq fint fexp gint 
    by blast
  have fijint:"\<forall>j k. integrable M (\<lambda>x. f j x * f k x)"
  proof -
    {fix j k :: nat
      have "integrable M (\<lambda>x. f j x * f k x)"
        using assms integrable_second_moment [where ?X="f j" and ?Y="f k"] fmes
        by blast}
    then show ?thesis
      by auto
  qed
  have f2mes:"\<forall>n x. (\<lambda>x. (f n x)^2) \<in> borel_measurable M"
    using f2int 
    by blast
  have gmes:"\<forall>n. g n \<in> borel_measurable M"
    using gint 
    by blast
  have "\<And>n x. (\<lambda>x. (f n x)^2) x = (f n x)^2"
    by blast
  have fin:"\<forall>n::nat. finite' {0..n}"
    by simp
  let ?F="\<lambda>n. filtration_sequence n M g borel"
  have 0:"\<forall>n. \<forall>i\<le>n. f i \<in> borel_measurable (?F n)"
  proof -
    have "\<forall>n. \<forall>i\<le>n. subalgebra (?F n) (?F i)"
      using filtration_sequence_nested gmes 
      by blast
    then show ?thesis
      using fadg measurable_from_subalg
      by fast
  qed
  have SFAF:"\<forall>n. sigma_finite_subalgebra M (?F n)"
    unfolding sigma_finite_subalgebra_def
    using filtration_sequence_filtration(2) finite_measure.sigma_finite_measure 
      finite_measure_axioms finite_measure_restr_to_subalg gmes
    by metis
  have "\<forall>n. space (?F n) = space M"
    using gmes filtration_sequence_filtration(2) subalgebra_def
    by metis
  let ?S="\<lambda>n x. (\<Sum>i\<in>{0..n}. f i x)"
  let ?S2="\<lambda>n x. (\<Sum>i\<in>{0..n}. (f i x)^2)"
  have Smes:"\<forall>n. ?S n \<in> borel_measurable M"
    using assms(1)
    by (simp add: borel_measurable_sum fmes)
  have fint1m:"\<forall>n m. integrable M (f (m+1+n))"
    using fint 
    by blast
  have fmesm:"\<forall>n m. f (m+1+n) \<in> borel_measurable M"
    using fint1m
    by blast
  have Smes:"\<forall>n. ?S n \<in> borel_measurable (?F n)"
    using 0 atLeastAtMost_iff borel_measurable_sum
    by metis
  have Sint:"\<forall>n. integrable M (?S n)"
    using fint
    by auto
  then have Smesm:"\<forall>n. ?S n \<in> borel_measurable M"
    by blast
  have S2int:"\<forall>n. integrable M (\<lambda>x. (?S n x)^2)"
  proof -
    {fix n :: nat
    have "(\<lambda>x. (?S n x)^2) \<in> borel_measurable M"
      using borel_measurable_power borel_measurable_sum fmes
      by metis
    have "integrable M (\<lambda>x. ?S2 n x)"
    proof -
      have 0:"finite ({0..n}::nat set)" by simp
      have "\<And>i. i \<in> {0..n} \<Longrightarrow> integrable M (\<lambda>x. (f i x)^2)"
        using f2int by blast
      then show ?thesis
        using 0 Bochner_Integration.integrable_sum 
        by fast
    qed
    have "integrable M (\<lambda>x. (n + 1) * ?S2 n x)"
      using Bochner_Integration.integrable_mult_right \<open>integrable M (\<lambda>x. \<Sum>i = 0..n. (f i x)\<^sup>2)\<close> 
      by blast
    have "\<And>x. (?S n x)^2 \<le> (n + 1) * ?S2 n x"
    proof -
      {fix x :: 'a
      have "(\<Sum>i\<in>{0..n}. f i x)^2 \<le> (\<Sum>i\<in>{0..n}. (f i x)^2) * (\<Sum>i\<in>{0..n}. (1::real)^2)"
        using Cauchy_Schwarz_ineq_sum power2_eq_square power_mult_distrib power_one 
          verit_prod_simplify(1) verit_prod_simplify(2)
      proof -
        have f1: "\<forall>f fa N. (\<Sum>n\<in>N. (f (n::nat)::real) * fa n)\<^sup>2 \<le> (\<Sum>n\<in>N. (f n)\<^sup>2) * (\<Sum>n\<in>N. (fa n)\<^sup>2)"
          using Cauchy_Schwarz_ineq_sum by blast
        have "\<exists>fa. (\<lambda>n. (fa n)\<^sup>2) = (\<lambda>n. 1) \<and> (\<lambda>n. f n x * fa n) = (\<lambda>n. f n x)"
          by (meson power_one verit_prod_simplify(2))
        then show ?thesis
          using f1 by (metis (no_types) power_one)
      qed}
      then show "\<And>x. (?S n x)^2 \<le> (n + 1) * ?S2 n x"
        by (simp add: mult_ac)
    qed
    then have "AE x in M. norm ((?S n x)^2) \<le> (n + 1) * ?S2 n x"
      by simp
    then have "AE x in M. norm ((?S n x)^2) \<le> norm ((n + 1) * ?S2 n x)"
      by force
    have "integrable M (\<lambda>x. (?S n x)^2)"
      using Bochner_Integration.integrable_bound [where ?M="M" and ?f="\<lambda>x. (n+1)*?S2 n x"
          and ?g="\<lambda>x. (?S n x)^2"] 
          \<open>integrable M (\<lambda>x. (n + 1) * ?S2 n x)\<close>
          \<open>AE x in M. norm ((?S n x)^2) \<le> norm ((n + 1) * ?S2 n x)\<close> 
          \<open>(\<lambda>x. (?S n x)^2) \<in> borel_measurable M\<close>
      by blast}
    then show ?thesis 
      by blast
  qed
  have Sijint:"\<forall>j k. integrable M (\<lambda>x. (?S j x) * (?S k x))"
  proof -
    {fix j k :: nat
      have "integrable M (\<lambda>x. ?S j x * ?S k x)"
        using S2int integrable_second_moment [where ?X="?S j" and ?Y="?S k"] Smesm
        by blast
    }
    then show ?thesis
      by auto
  qed
  have S2int:"\<forall>n. integrable M (\<lambda>x. (?S n x)^2)"
  proof -
    have "\<And>n. \<forall>x. (?S n x)*(?S n x) = (?S n x)^2"
      by algebra
    have "\<forall>n. integrable M (\<lambda>x. (?S n x)*(?S n x))"
      using Sijint 
      by presburger
    then show ?thesis
      using \<open>\<And>n. \<forall>x. (?S n x)*(?S n x) = (?S n x)^2\<close>
      by auto
  qed
  {fix n i :: nat
    have "integrable M (\<lambda>x. 2 * (?S n x * ?S i x))"
      using Sijint integrable_mult_right [where ?c="2" and ?M="M" and ?f="\<lambda>x. ?S n x * ?S i x"]
      by blast}
  then have Sints:"\<forall>n i. integrable M (\<lambda>x. 2 * (?S n x * ?S i x))"
    by blast
  let ?A="\<lambda>n. {x\<in>space M. \<bar>?S n x\<bar>\<ge>\<epsilon>}"
  have "\<forall>n. \<forall>a\<in>sets (?F n). a \<in> fmeasurable (?F n)"
    using filtration_sequence_measure emeasure_real ennreal_less_top fmeasurableI gmes 
      infinity_ennreal_def
    by (metis (mono_tags, opaque_lifting))
  have "\<forall>n. ?A n \<in> sets (?F n)"
  proof -
    have "\<forall>n. (\<lambda>x. \<bar>?S n x\<bar>)\<in> borel_measurable (?F n)"
      using \<open>\<forall>n. ?S n \<in> borel_measurable (?F n)\<close> borel_measurable_abs 
      by blast
    have "\<forall>n. ?A n = (\<lambda>x. \<bar>?S n x\<bar>) -` {x::real. x \<ge> \<epsilon>} \<inter> space M"
    proof -
      {fix n :: nat
        {fix x :: 'a
          have "(x\<in>?A n) = (x\<in>(\<lambda>x. \<bar>?S n x\<bar>) -` {x::real. x \<ge> \<epsilon>} \<inter> space M)"
            by blast}
        then have "?A n = (\<lambda>x. \<bar>?S n x\<bar>) -` {x::real. x \<ge> \<epsilon>} \<inter> space M"
          by blast}
      then show ?thesis
        by blast
    qed
    have "{x::real. x \<ge> \<epsilon>} \<in> sets borel"
      using borel_closed 
      by auto
    then have "\<forall>n. (\<lambda>x. \<bar>?S n x\<bar>) -` {x::real. x \<ge> \<epsilon>} \<inter> space M \<in> sets (?F n)"
      using \<open>\<forall>n. (\<lambda>x. \<bar>?S n x\<bar>) \<in> borel_measurable (?F n)\<close> measurable_sets 
        \<open>\<forall>n. space (?F n) = space M\<close>
      by (metis (no_types, lifting))
    then show ?thesis
      using \<open>\<forall>n. {x \<in> space M. \<epsilon> \<le> \<bar>\<Sum>i = 0..n. f i x\<bar>} 
        = (\<lambda>x. \<bar>\<Sum>i = 0..n. f i x\<bar>) -` {x. \<epsilon> \<le> x} \<inter> space M\<close> 
      by presburger
  qed
  then have "\<forall>n m. ?A n \<in> sets (?F (n+m))"
  proof -
    have "\<forall>n m :: nat. n \<le> n + m"
      by force
    have "filtration (space M) ?F"
      using filtration_sequence_filtration(1) \<open>\<forall>n. g n \<in> borel_measurable M\<close>
      by blast
    then have "\<forall>n m :: nat. sets (?F n) \<subseteq> sets (?F (n+m))"
      using filtration_def  \<open>\<forall>n m. n \<le> n + m\<close>
      by fast
    then show ?thesis
      using \<open>\<forall>n. ?A n \<in> sets (?F n)\<close>
      by fast
  qed
  then have "\<forall>n m. ?A n \<in> fmeasurable (?F (n+m))"
    using fmeasurable_def \<open>\<forall>n. \<forall>a\<in>sets (?F n). a \<in> fmeasurable (?F n)\<close>
    by blast
  have "\<forall>n. (disjointed ?A n) \<in> sets (?F n)"
  proof -
    {fix n :: nat
      have "\<forall>m\<le>n. ?A m \<in> sets (?F n)"
        using \<open>\<forall>n m. ?A n \<in> sets (?F (n+m))\<close> le_iff_add
        by (metis (mono_tags, lifting))
      then have "\<Union> (?A ` {0..<n}) \<in> sets (?F n)"
        by fastforce
      then have "(?A n - \<Union> (?A ` {0..<n})) \<in> sets (?F n)"
        using \<open>\<forall>n. ?A n \<in> sets (?F n)\<close> 
        by blast
      then have "disjointed ?A n \<in> sets (?F n)"
        using disjointed_def [where ?A="?A" and ?n="n"]
        by argo}
    then show ?thesis
      by blast
  qed
  then have "\<forall>n. (disjointed ?A n) \<in> sets M"
    using SFAF sigma_finite_subalgebra_def subalgebra_def
    by fast
  then have "\<forall>n. (disjointed ?A n) \<in> fmeasurable M"
    using fmeasurable_eq_sets 
    by blast
  then have "\<forall>n. (disjointed ?A n) \<in> fmeasurable (?F n)"
    using fmeasurable_def \<open>\<forall>n. \<forall>a\<in>sets (?F n). a \<in> fmeasurable (?F n)\<close>  
      \<open>\<forall>n. (disjointed ?A n) \<in> sets (?F n)\<close>
    by blast
  let ?B="\<lambda>n. (\<Union>i\<in>{0..n}. disjointed ?A i)"
  have "\<forall>n. pairwise (\<lambda>i j. disjnt (disjointed ?A i) (disjointed ?A j)) {0..n}"
    using disjoint_family_disjointed disjoint_family_on_def  disjnt_def disjnt_sym 
      less_disjoint_disjointed linorder_neqE_nat pairwise_def
    by (smt (verit))
  let ?T="\<lambda>n. {x\<in> space M. Max ((\<lambda>k. \<bar>?S k x\<bar>) ` {0..n}) \<ge> \<epsilon>}"
  have "\<forall>n. ?T n = (\<Union>i\<in>{0..n}. ?A i)"
  proof -
    {fix n :: nat
      {fix x :: 'a
        {assume "x \<in> ?T n"
          then have "x\<in>space M"
            by blast
          then have "Max ((\<lambda>k. \<bar>?S k x\<bar>) ` {0..n}) \<ge> \<epsilon>"
            using \<open>x\<in>?T n\<close>
            by blast
          then have "\<exists>k\<in>{0..n}. \<bar>?S k x\<bar> \<ge> \<epsilon>"
            using fin Max_in finite_imageI image_iff image_is_empty
            by (metis (no_types, lifting))
          then have fin2:"finite' {i\<in>{0..n}. \<bar>?S i x\<bar>\<ge>\<epsilon>}"
            by fastforce
          then obtain k where "k = Min {i\<in>{0..n}. \<bar>?S i x\<bar>\<ge>\<epsilon>}"
            by blast
          then have k_d1:"\<bar>?S k x\<bar> \<ge> \<epsilon> \<and> k \<in> {0..n}"
            using fin2 Min_in Min_gr_iff abs_idempotent all_not_in_conv atLeastAtMost_iff 
              eucl_less_le_not_le le0 le_trans less_irrefl_nat less_or_eq_imp_le 
              linorder_neqE_linordered_idom mem_Collect_eq
            by (smt (verit, best))
          then have "x \<in> ?A k"
            using \<open>x\<in>space M\<close>
            by blast
          then have "x \<in> (\<Union>i\<in>{0..n}. ?A i)"
            using k_d1 
            by blast}
        then have oneway:"x\<in>?T n \<Longrightarrow> x\<in>(\<Union>i\<in>{0..n}. ?A i)"
          by blast
        {assume "x \<in> (\<Union>i\<in>{0..n}. ?A i)"
          then obtain k where "k\<in>{0..n} \<and> \<bar>?S k x\<bar> \<ge> \<epsilon>"
            by blast
          then have "Max ((\<lambda>k. \<bar>?S k x\<bar>) ` {0..n}) \<ge> \<epsilon>"
            using fin finite_imageI image_iff image_is_empty Max_ge_iff
            by (metis (mono_tags, lifting))
          then have "x \<in> ?T n"
            using \<open>x \<in> (\<Union>i\<in>{0..n}. ?A i)\<close>
            by blast}
        then have "(x\<in>?T n) = (x\<in>(\<Union>i\<in>{0..n}. ?A i))"
          using oneway 
          by argo}
      then have "?T n = (\<Union>i\<in>{0..n}. ?A i)"
        by blast}
    then show ?thesis
      by blast
  qed
  then have "\<forall>n. ?T n = ?B n"
    using atLeastLessThanSuc_atLeastAtMost finite_UN_disjointed_eq
    by (smt (verit))
  then have "\<forall>n. prob (?T n) = prob (\<Union>i\<in>{0..n}. disjointed ?A i)"
    by presburger
  {fix n :: nat
    have "prob (?T n) = prob (\<Union>i\<in>{0..n}. disjointed ?A i)"
      using \<open>\<forall>n. prob (?T n) = prob (\<Union>i\<in>{0..n}. disjointed ?A i)\<close>
      by blast
    then have "prob (?T n) = (\<Sum>i\<in>{0..n}. prob (disjointed ?A i))"
      using fin \<open>\<forall>n. (disjointed ?A n) \<in> fmeasurable M\<close>
        \<open>\<forall>n. pairwise (\<lambda>i j. disjnt (disjointed ?A i) (disjointed ?A j)) {0..n}\<close>
        measure_UNION' [where ?I="{0..n}" and ?F="disjointed ?A" and ?M="M"]
      by presburger}
  then have "\<forall>n. prob (?T n) = (\<Sum>i\<in>{0..n}. prob (disjointed ?A i))"
    by argo
  have "\<forall>n. \<forall>x\<in>(disjointed ?A n). \<bar>?S n x\<bar> \<ge> \<bar>\<epsilon>\<bar>"
    using disjointed_subset epos
    by fastforce
  then have "\<forall>n. \<forall>x\<in>(disjointed ?A n). (?S n x)^2 \<ge> \<epsilon>^2"
    using abs_le_square_iff
    by blast
  {fix n :: nat
    fix p :: nat
    assume "p\<le>n"
    have disjAi:"(disjointed ?A p) \<in> sets M"
      using \<open>\<forall>n. (disjointed ?A n) \<in> sets M\<close>
      by blast
    have intend:"integrable M (\<lambda>x. (?S p x)^2)"
      using S2int 
      by blast
    have "(\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) = (\<lambda>x. (\<Sum>j = p + 1..n. f j x) 
      * (\<Sum>k = 0..p. f k x))"
      by blast
    then have "(\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) 
      = (\<lambda>x. (\<Sum>j = p + 1..n. (\<Sum>k = 0..p. f j x * f k x)))"
      using sum_product 
      by blast
    then have intmid:"integrable M (\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x))"
      using fijint 
      by auto
    then have im2:"integrable M (\<lambda>x. (?S p x) * (\<Sum>j\<in>{p+1..n}. f j x))"
      using Bochner_Integration.integrable_cong mult.commute
      by meson
    then have 0:"integrable M (\<lambda>x. 2 * ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))"
      using integrable_mult_right intmid
      by blast
    have int2mid:"integrable M (\<lambda>x. 2 * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x))"
    proof -
      have "\<And>x. 2 * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x) = 2 * ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x))"
        by linarith
      then show ?thesis 
        using 0
        by presburger
    qed
    then have "(\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x)^2) = (\<lambda>x. (\<Sum>j\<in>{p+1..n}. (\<Sum>k\<in>{p+1..n}. f j x * f k x)))"
      using power2_eq_square sum_product
      by (metis (no_types))
    then have intstart:"integrable M (\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x)^2)"
      using fijint 
      by simp
    then have intmidstart:"integrable M (\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x)^2 + 2 * (\<Sum>j\<in>{p+1..n}. f j x) 
      * (?S p x))"
      using int2mid by fast
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
      = (\<integral>x\<in>(disjointed ?A p). ((?S n x - ?S p x + ?S p x)^2) \<partial>M)"
      by auto
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((?S n x - ?S p x + ?S p x) * (?S n x - ?S p x + ?S p x)) \<partial>M)"
      by (simp add: power2_eq_square)
    then have 0:"(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((?S n x - ?S p x)^2 + 2 * (?S n x - ?S p x) 
          * (?S p x) + (?S p x)^2) \<partial>M)"
    proof -
      { fix aa :: 'a
        have "\<And>r ra. (r::real)\<^sup>2 + (ra\<^sup>2 + 2 * r * ra) = (r + ra)\<^sup>2"
          by (simp add: power2_sum)
        then have "\<And>a. ((\<Sum>n = 0..n. f n a) - (\<Sum>n = 0..p. f n a))\<^sup>2 + 2 
          * ((\<Sum>n = 0..n. f n a) - (\<Sum>n = 0..p. f n a)) 
            * (\<Sum>n = 0..p. f n a) + (\<Sum>n = 0..p. f n a)\<^sup>2 = (\<Sum>n = 0..n. f n a)\<^sup>2"
          by (metis (no_types) add.assoc add.commute diff_add_cancel)
        then have "((\<Sum>n = 0..n. f n aa) - (\<Sum>n = 0..p. f n aa))\<^sup>2 + 2 
          * ((\<Sum>n = 0..n. f n aa) - (\<Sum>n = 0..p. f n aa)) 
            * (\<Sum>n = 0..p. f n aa) + (\<Sum>n = 0..p. f n aa)\<^sup>2 = (\<Sum>n = 0..n. f n aa)\<^sup>2"
          by meson }
      then show ?thesis
        by (metis (no_types))
    qed
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2 + 2 
          * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x) + (?S p x)^2) \<partial>M)"
    proof -
      have "{0..n} - {0..p} = {p+1..n}"
        by fastforce
      then have "\<And>x. ?S n x - ?S p x = (\<Sum>j\<in>{p+1..n}. f j x)"
        using sum_diff fin \<open>p\<le>n\<close> atLeastatMost_subset_iff le_numeral_extra(3)
        by metis
      then show ?thesis
        using 0
        by presburger
    qed
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). (((\<Sum>j\<in>{p+1..n}. f j x)^2 
          + 2 * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) + (?S p x)^2) \<partial>M)"
      by blast
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2 
          + 2 * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) \<partial>M) 
          + (\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M)"
      using intmidstart disjAi intend set_integral_add_M
      by auto
    then have 0:"(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M)
          + (\<integral>x\<in>(disjointed ?A p). (2 * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) \<partial>M) 
          + (\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M)"
      using intstart int2mid disjAi intend set_integral_add_M
      by auto
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M)
          + (\<integral>x\<in>(disjointed ?A p). (2 * (\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) x) \<partial>M) 
          + (\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M)"
    proof -
      {fix x :: 'a
        have "2 * (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x) = 2 * (\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) x"
          by argo}
      then show ?thesis using 0 
        by presburger
    qed
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M)
          + 2 * (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)) \<partial>M) 
          + (\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M)"
      using set_integral_mult_right set_lebesgue_integral_def
      by simp
    then have unzerod:"(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M)
          + 2 * set_lebesgue_integral M (disjointed ?A p) (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))
          + (\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M)"
      by simp
    then have 5:"(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) 
        = (\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M)
          + (\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M)"
      using set_lebesgue_integral_def
    proof -
      have "set_lebesgue_integral M (disjointed ?A p) (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))
        = expectation (\<lambda>x. indicat_real (disjointed ?A p) x 
          *\<^sub>R (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x))) x)"
        using set_lebesgue_integral_def
        by blast
      then have "set_lebesgue_integral M (disjointed ?A p) (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))
        = expectation (\<lambda>x. (\<lambda>x. indicat_real (disjointed ?A p) x 
          *\<^sub>R (\<Sum>j\<in>{p+1..n}. f j x)) x * (\<lambda>x. (?S p x)) x)"
        by (metis (no_types, lifting) Bochner_Integration.integral_cong mult_scaleR_left)
      then have 0:"set_lebesgue_integral M 
          (disjointed ?A p) (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))
        = expectation (\<lambda>x. (\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x) x 
          * (\<lambda>x. indicat_real (disjointed ?A p) x *\<^sub>R ?S p x) x)"
        by (smt (verit, best) Bochner_Integration.integral_cong mult.commute mult_scaleR_right)
      have 4:"set_lebesgue_integral M (disjointed ?A p) (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))
          = expectation (\<lambda>x. (real_cond_exp M (?F p) (\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x) x) 
            * (indicat_real (disjointed ?A p) x *\<^sub>R ?S p x))"
        using sigma_finite_subalgebra.real_cond_exp_intg
      proof -
        have 1:"(\<lambda>x. indicat_real (disjointed ?A p) x *\<^sub>R ?S p x) \<in> borel_measurable (?F p)"
          using \<open>\<forall>n. ?S n \<in> borel_measurable (?F n)\<close> \<open>\<forall>n. disjointed ?A n \<in> sets (?F n)\<close>
            borel_measurable_indicator borel_measurable_scaleR 
          by blast
        have 2:"(\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x) \<in> borel_measurable M"
          using fmes borel_measurable_sum
          by metis
        have "integrable M (\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x)"
          using fint 
          by blast
        have 3:"integrable M (\<lambda>x. indicat_real (disjointed ?A p) x 
          *\<^sub>R (?S p x * (\<Sum>j\<in>{p+1..n}. f j x)))"
          using disjAi integrable_mult_indicator im2
          by blast
        then have "integrable M (\<lambda>x. (indicat_real (disjointed ?A p) x *\<^sub>R ?S p x) 
          * (\<Sum>j\<in>{p+1..n}. f j x))"
        proof -
          have "\<And>x. indicat_real (disjointed ?A p) x *\<^sub>R (?S p x * (\<Sum>j\<in>{p+1..n}. f j x))
            = (indicat_real (disjointed ?A p) x *\<^sub>R ?S p x) * (\<Sum>j\<in>{p+1..n}. f j x)"
            by simp
          then show ?thesis
            using 3 integrable_cong 
            by presburger
        qed
        then show ?thesis
          using 0 1 2 SFAF sigma_finite_subalgebra.real_cond_exp_intg [where ?M="M" and ?F="?F p"
            and ?g="\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x" 
            and ?f="\<lambda>x. indicat_real (disjointed ?A p) x *\<^sub>R ?S p x"]
            Bochner_Integration.integral_cong mult.commute
          by (smt (verit, ccfv_SIG))
      qed
      then have "set_lebesgue_integral M (disjointed ?A p) (\<lambda>x. ((\<Sum>j\<in>{p+1..n}. f j x) * (?S p x)))
          = 0"
      proof -
        have rcf:"\<And>x. \<forall>k>p. (AE x in M. real_cond_exp M (?F p) (f k) x = 0)
          \<and> real_cond_exp M (?F p) (f k) \<in> borel_measurable M"
          using fexptr
          by auto
        then have "AE x in M. real_cond_exp M (?F p) (\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x) x = 0"
        proof (cases "p=n")
          case True
          then have "\<And>x. \<forall>k\<in>{p+1..n}. real_cond_exp M (?F p) (f k) x = 0"
            by simp
          then show ?thesis
            using SFAF fint sigma_finite_subalgebra.real_cond_exp_sum 
              [where ?I="{p+1..n}" and ?M="M" and ?f="f" and ?F="?F p"]
            by simp
        next
          case False
          then have "p+1\<le>n"
            using \<open>p\<le>n\<close> 
            by fastforce
          then show "AE x in M. real_cond_exp M (?F p) (\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x) x = 0"
          proof -
            have rcf2:"\<forall>i\<in>{p+1..p+1+(n-p-1)}. (AE x in M. real_cond_exp M (?F p) (f i) x = 0)
              \<and> real_cond_exp M (?F p) (f i) \<in> borel_measurable M"
              using fexptr
              by auto
            then have "AE x in M. (\<Sum>i\<in>{p+1..p+1+(n-p-1)}. 
              real_cond_exp M (filtration_sequence p M g borel) (f i) x) = 0"
              using AE_part_sum_eq [where ?m="p+1" and ?n="n-p-1" 
                  and ?f="\<lambda>i x. real_cond_exp M (filtration_sequence p M g borel) (f i) x"
                and ?fr="\<lambda>i. 0"] 
              by simp
            then have "AE x in M. (\<Sum>i\<in>{p+1..n}. 
              real_cond_exp M (filtration_sequence p M g borel) (f i) x) = 0"
              using \<open>p+1\<le>n\<close> 
              by fastforce
            then show ?thesis
              using SFAF fint sigma_finite_subalgebra.real_cond_exp_sum [where ?M="M" 
                  and ?F="?F p" and ?f="f" and ?I="{p+1..n}"]
              by auto
          qed
        qed
        then have "AE x in M. real_cond_exp M (?F p) (\<lambda>x. \<Sum>j\<in>{p+1..n}. f j x) x 
          * (indicat_real (disjointed ?A p) x *\<^sub>R ?S p x) = 0"
          by force
        then show ?thesis
          using 4
          by (simp add: integral_eq_zero_AE)
      qed
      then show ?thesis
        using unzerod 
        by linarith
    qed
    then have "(\<integral>x\<in>(disjointed ?A p). ((?S n x)^2) \<partial>M) \<ge> \<epsilon>^2 * prob (disjointed ?A p)"
    proof -
      have 0:"set_integrable M (disjointed ?A p) (\<lambda>x. (?S p x)^2)"
        using intend set_integrable_def disjAi integrable_mult_indicator 
        by blast
      have 1:"emeasure M (disjointed ?A p) < \<infinity>"
        using disjAi fmeasurable_def fmeasurable_eq_sets 
        by blast
      have "\<forall>x\<in>(disjointed ?A p). (?S p x)^2 \<ge> \<epsilon>^2"
        using \<open>\<forall>n. \<forall>x\<in>(disjointed ?A n). (?S n x)^2 \<ge> \<epsilon>^2\<close> 
        by presburger
      then have 2:"(\<integral>x\<in>(disjointed ?A p). ((?S p x)^2) \<partial>M) \<ge> \<epsilon>^2 * prob (disjointed ?A p)"
        using disjAi 0 1 set_integral_ge 
        by fast
      have 3:"set_integrable M (disjointed ?A p) (\<lambda>x. (\<Sum>j\<in>{p+1..n}. f j x)^2)"
        using disjAi integrable_mult_indicator set_integrable_def intstart
        by blast
      have 4:"\<forall>x\<in>(disjointed ?A p). (\<Sum>j\<in>{p+1..n}. f j x)^2 \<ge> 0"
        by force
      then have "(\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M) \<ge> 0 * prob (disjointed ?A p)"
        using disjAi 1 3 set_integral_ge 
        by fast
      then have "(\<integral>x\<in>(disjointed ?A p). ((\<Sum>j\<in>{p+1..n}. f j x)^2) \<partial>M) \<ge> 0"
        by linarith
      then show ?thesis
        using 2 5 
        by argo
    qed}
  then have res:"\<forall>n. \<forall>i\<le>n. (\<integral>x\<in>(disjointed ?A i). ((?S n x)^2) \<partial>M) \<ge> \<epsilon>^2 * prob (disjointed ?A i)"
    by blast
  then have "\<forall>n. \<forall>x. (?S n x)^2 \<ge> 0"
    by fastforce
  have "\<forall>n. disjoint_family_on (disjointed ?A) {0..n}"
    using disjoint_family_disjointed disjoint_family_on_mono subset_UNIV 
    by blast
  have "\<forall>n k. set_integrable M (disjointed ?A n) (\<lambda>x. (?S k x)^2)"
    using set_integrable_def S2int \<open>\<forall>n. disjointed ?A n \<in> events\<close> integrable_mult_indicator 
    by blast
  have "\<forall>n. ?T n \<in> events"
    using \<open>\<forall>n. ?T n = ?B n\<close> 
    by (simp add: \<open>\<forall>n. disjointed ?A n \<in> events\<close> sets.finite_UN)
  then have res2:"\<forall>n. expectation (\<lambda>x. (?S n x)^2) \<ge> (\<integral>x\<in>?T n. ((?S n x)^2) \<partial>M)"
    using S2int \<open>\<forall>n. \<forall>x. (?S n x)^2 \<ge> 0\<close> integral_ge_set_integral_pos finite_measure_axioms
    by (metis (no_types, lifting))
  {fix n :: nat
    have 0:"expectation (\<lambda>x. (?S n x)^2) \<ge> (\<integral>x\<in>?T n. ((?S n x)^2) \<partial>M)"
      using \<open>\<forall>n. expectation (\<lambda>x. (?S n x)^2) \<ge> (\<integral>x\<in>?T n. ((?S n x)^2) \<partial>M)\<close>
      by blast
    have 1:"finite {0..n}"
      using fin by blast
    have 2:"disjoint_family_on (disjointed ?A) {0..n}"
      using \<open>\<forall>n. disjoint_family_on (disjointed ?A) {0..n}\<close>
      by blast
    have 3:"(\<And>i. i \<in> {0..n} \<Longrightarrow> set_integrable M (disjointed ?A i) (\<lambda>x. (?S n x)\<^sup>2))"
      using \<open>\<forall>n k. set_integrable M (disjointed ?A n) (\<lambda>x. (?S k x)^2)\<close> 
      by blast
    have 4:"?T n = ?B n"
      using \<open>\<forall>n. ?T n = ?B n\<close> 
      by presburger
    have 5:"(\<And>i. i \<in> {0..n} \<Longrightarrow> (disjointed ?A i) \<in> events)"
      using \<open>\<forall>n. disjointed ?A n \<in> events\<close>
      by blast
    have "(\<integral>x\<in>?B n. ((?S n x)^2) \<partial>M) = (\<Sum>i\<in>{0..n}. (\<integral>x\<in>disjointed ?A i. ((?S n x)^2) \<partial>M))"
      using 1 2 3 5 set_integral_finite_Union
      by blast
    then have 6:"(\<integral>x\<in>?T n. ((?S n x)^2) \<partial>M) = (\<Sum>i\<in>{0..n}. (\<integral>x\<in>disjointed ?A i. ((?S n x)^2) \<partial>M))"
      using 4 
      by presburger
    then have "(\<integral>x\<in>?T n. ((?S n x)^2) \<partial>M) \<ge> (\<Sum>i\<in>{0..n}. \<epsilon>^2 * prob (disjointed ?A i))"
    proof -
      have "\<forall>i\<in>{0..n}. i \<le> n"
        by force
      then have "\<forall>i\<in>{0..n}. (\<integral>x\<in>disjointed ?A i. ((?S n x)^2) \<partial>M) \<ge> \<epsilon>^2 * prob (disjointed ?A i)"
        using res
        by blast
      then show ?thesis
        using 6 sum_mono
        by (metis (no_types, lifting))
    qed
    then have "expectation (\<lambda>x. (?S n x)^2) \<ge> (\<Sum>i\<in>{0..n}. \<epsilon>^2 * prob (disjointed ?A i))"
      using res2 0
      by linarith
    then have "expectation (\<lambda>x. (?S n x)^2) \<ge> \<epsilon>^2 * (\<Sum>i\<in>{0..n}. prob (disjointed ?A i))"
      by (simp add: sum_distrib_left)
    then have "expectation (\<lambda>x. (?S n x)^2) / (\<epsilon>^2) \<ge> (\<Sum>i\<in>{0..n}. prob (disjointed ?A i))"
      using epos mult.commute pos_le_divide_eq zero_less_power
      by (smt (verit, del_insts))
    then have "expectation (\<lambda>x. (?S n x)^2) / (\<epsilon>^2) \<ge> prob (?T n)"
      using \<open>?T n = ?B n\<close> \<open>\<forall>n. prob {x \<in> space M. \<epsilon> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. f i x\<bar>)} 
        = (\<Sum>i = 0..n. prob (disjointed (\<lambda>n. {x \<in> space M. \<epsilon> \<le> \<bar>\<Sum>i = 0..n. f i x\<bar>}) i))\<close> 
        \<open>\<forall>n. prob {x \<in> space M. \<epsilon> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. f i x\<bar>)} 
          = prob (\<Union> (disjointed (\<lambda>n. {x \<in> space M. \<epsilon> \<le> \<bar>\<Sum>i = 0..n. f i x\<bar>}) ` {0..n}))\<close>
      by metis}
  then have "\<forall>n. expectation (\<lambda>x. (?S n x)^2) / (\<epsilon>^2) \<ge> prob (?T n)"
    by blast
  then have "prob (?T m) \<le> expectation (\<lambda>x. (?S m x)^2) / (\<epsilon>^2)"
    by blast
  {fix n :: nat
    have "expectation (\<lambda>x. (\<Sum>i\<in>{0..n}. f i x)^2) = expectation (\<lambda>x. (\<Sum>i\<in>{0..n}. (f i x)^2))"
    proof (induction n)
      case 0
      then show ?case
        by simp
    next
      case (Suc k)
      then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2) 
        = expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2))"
        by blast
      then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
        expectation (\<lambda>x. ((\<Sum>i\<in>{0..k}. f i x) + f (Suc k) x)^2)"
        by simp
      then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
        expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2 + 2 * (\<Sum>i\<in>{0..k}. f i x) 
          * (f (Suc k) x) + (f (Suc k) x)^2)"
      proof -
        have "\<forall>x. ((\<Sum>i\<in>{0..k}. f i x) + f (Suc k) x)^2
          = (\<Sum>i\<in>{0..k}. f i x)^2 + 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x) + (f (Suc k) x)^2"
          by algebra
        then show ?thesis
          using \<open>expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
            expectation (\<lambda>x. ((\<Sum>i\<in>{0..k}. f i x) + f (Suc k) x)^2)\<close>
          by presburger
      qed
      then show "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
        expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. (f i x)^2))"
      proof -
          let ?I = "[list_from_fun (Suc k) (\<lambda>x. nat x),list_from_fun (Suc k) (\<lambda>x. nat x)]"
          have "length ?I > 0 \<and> (\<forall>i\<in>{0..<length ?I}. length (?I!i) > 0)"
            using list_from_fun_length One_nat_def Suc_lessI Zero_not_Suc atLeastLessThan_iff 
              diff_self_eq_0 length_Cons list.size(3) not_less_eq nth_Cons' nth_non_equal_first_eq
            by metis
          have "{0..<length (list_from_fun (Suc k) (\<lambda>x. nat x))} = {0..k}"
            using list_from_fun_length 
            by (metis atLeastLessThanSuc_atLeastAtMost)
          have "\<forall>i<(Suc k). (list_from_fun (Suc k) (\<lambda>x. nat x))!i = i"
            using list_from_fun_correct 
            by auto
          then have "\<forall>x. \<forall>i'\<in>{0,1}. (\<Sum>i\<in>{0..k}. f i x) = (\<Sum>j\<in>{0..<length (?I!i')}. f (?I!i'!j) x)"
            using \<open>{0..<length (list_from_fun (Suc k) (\<lambda>x. nat x))} = {0..k}\<close>
            by auto
          then have "\<forall>x. (\<Sum>i\<in>{0..k}. f i x)^2 
            = (\<Prod>i\<in>{0..<length ?I}. (\<Sum>j\<in>{0..<length (?I!i)}. f (?I!i!j) x))" 
            using power2_eq_square 
            by auto
          then have "(\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2) 
            = (\<lambda>x. (\<Prod>i\<in>{0..<length ?I}. (\<Sum>j\<in>{0..<length (?I!i)}. f (?I!i!j) x)))" 
            by presburger
          then have "integrable M (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2)"
            using S2int 
            by blast
          then have "integrable M (\<lambda>x. (f (Suc k) x)^2)"
            using f2int 
            by presburger
          let ?I2= "[list_from_fun (Suc k) (\<lambda>x. nat x),[Suc k]]"
          have "{0..<length ?I2} = {0,1} \<and> length (?I2!0) = Suc k \<and> length (?I2!1) = 1"
            using list_from_fun_length
            by auto
          then have "length ?I2 > 0 \<and> (\<forall>i\<in>{0..<length ?I2}. length (?I2!i) > 0)"
            by force 
          then have "\<forall>x. (\<Sum>i\<in>{0..k}. f i x) = (\<Sum>j\<in>{0..<length (?I2!0)}. f (?I2!0!j) x)"
            using \<open>{0..<length (list_from_fun (Suc k) (\<lambda>x. nat x))} = {0..k}\<close>
              \<open>\<forall>i<(Suc k). (list_from_fun (Suc k) (\<lambda>x. nat x))!i = i\<close>
            by auto
          then have "\<forall>x. f (Suc k) x = (\<Sum>j\<in>{0..<length (?I2!1)}. f (?I2!1!j) x)"
            by auto
          then have "\<forall>x. (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x 
            = (\<Sum>j\<in>{0..<length (?I2!0)}. f (?I2!0!j) x)
              * (\<Sum>j\<in>{0..<length (?I2!1)}. f (?I2!1!j) x)"
            using \<open>\<forall>x. (\<Sum>i\<in>{0..k}. f i x) = (\<Sum>j\<in>{0..<length (?I2!0)}. f (?I2!0!j) x)\<close>
            by presburger
          then have "\<forall>x. (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x 
            = (\<Prod>i\<in>{0..<length ?I2}. (\<Sum>j\<in>{0..<length (?I2!i)}. f (?I2!i!j) x))"
            using \<open>{0..<length ?I2} = {0,1} \<and> length (?I2!0) = Suc k \<and> length (?I2!1) = 1\<close>
            by auto
          then have "(\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x)
            = (\<lambda>x. (\<Prod>i\<in>{0..<length ?I2}. (\<Sum>j\<in>{0..<length (?I2!i)}. f (?I2!i!j) x)))"
            by presburger
          then have "integrable M (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x)"
            using Smesm \<open>integrable M (\<lambda>x. (\<Sum>i = 0..k. f i x)\<^sup>2)\<close> 
              \<open>integrable M (\<lambda>x. (f (Suc k) x)\<^sup>2)\<close> fmes integrable_second_moment 
            by blast
          then have "integrable M (\<lambda>x. 2 * ((\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x))"
            using Bochner_Integration.integrable_mult_right
            by blast
          then have "integrable M (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x)"
          proof -
            have "\<forall>x. 2 * ((\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x)
              = 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x"
              by linarith
            then show ?thesis
              using \<open>integrable M (\<lambda>x. 2 * ((\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x))\<close>
              by presburger
          qed
          then have "integrable M (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x + (f (Suc k) x)^2)"
            using \<open>integrable M (\<lambda>x. (f (Suc k) x)^2)\<close>
            by simp
          then have "\<forall>x. (\<Sum>i\<in>{0..k}. f i x)^2 + 2 * (\<Sum>i\<in>{0..k}. f i x) 
                * f (Suc k) x + (f (Suc k) x)^2 
                = (\<Sum>i\<in>{0..k}. f i x)^2 + (2 * (\<Sum>i\<in>{0..k}. f i x) 
                * f (Suc k) x + (f (Suc k) x)^2)"
            by linarith
          then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2 + 2 * (\<Sum>i\<in>{0..k}. f i x) 
              * f (Suc k) x + (f (Suc k) x)^2) = 
              expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2)
              + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x + (f (Suc k) x)^2)"
            using \<open>integrable M (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2)\<close> 
              \<open>integrable M (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x + (f (Suc k) x)^2)\<close>
              Bochner_Integration.integral_add [where ?M="M" 
                and ?g="\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x + (f (Suc k) x)^2"
                and ?f="\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2"] 
            by presburger
          then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2 + 2 * (\<Sum>i\<in>{0..k}. f i x) 
              * f (Suc k) x + (f (Suc k) x)^2) = 
              expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2)
              + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x) 
              + expectation (\<lambda>x. (f (Suc k) x)^2)"
            using \<open>integrable M (\<lambda>x. (f (Suc k) x)^2)\<close> 
              \<open>integrable M (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x)\<close>
              Bochner_Integration.integral_add [where ?M="M" 
                and ?g="\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x"
                and ?f="\<lambda>x. (f (Suc k) x)^2"] 
            by simp
          then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) =
              expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2)
              + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * f (Suc k) x) 
              + expectation (\<lambda>x. (f (Suc k) x)^2)"
            using \<open>expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
              expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)^2 + 2 
                * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x) + (f (Suc k) x)^2)\<close>
            by presburger
        then have 2:"expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
          expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2)) 
          + expectation (\<lambda>x. (f (Suc k) x)^2)
          + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))" 
          using Suc 
          by simp
        have "integrable M (\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2))"
        proof -
          have "\<forall>i. integrable M (\<lambda>x. (f i x)^2)"
            using f2int
            by meson
          then show ?thesis 
            by auto
        qed
        then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
          expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2) + (f (Suc k) x)^2) 
          + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))"
          using Bochner_Integration.integral_add [where ?M="M" and ?f="\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2)"
              and ?g="\<lambda>x. (f (Suc k) x)^2"] 2 f2int
          by presburger
        then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
          expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. (f i x)^2)) 
          + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))"
          by auto
        have "(\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)) \<in> borel_measurable (?F k)"
        proof -
          have "\<forall>i\<le>k. f i \<in> borel_measurable (?F k)"
            using 0
            by simp
          then have "\<forall>i\<in>{0..k}. f i \<in> borel_measurable (?F k)"
            by simp
          then show ?thesis
            using borel_measurable_sum 
            by fastforce
        qed
        have "expectation (\<lambda>x. 2 * ((\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x)))
          = expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))"
          by (simp add: mult.assoc)
        then have "expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))
          = 2 * expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))"
          using Bochner_Integration.integral_mult_right [where ?c="2" and ?M="M" 
              and ?f="\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x)"]
            \<open>integrable M (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))\<close>
          by presburger
        then have "expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))
          = 2 * expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) 
            * real_cond_exp M (?F k) (\<lambda>x. (f (Suc k) x)) x)"
          using sigma_finite_subalgebra.real_cond_exp_intg(2) [where ?M="M" and ?F="?F k" 
              and ?f="\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)"
              and ?g="\<lambda>x. f (Suc k) x"] SFAF \<open>integrable M (\<lambda>x. (\<Sum>i = 0..k. f i x) * f (Suc k) x)\<close>
            \<open>(\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)) \<in> borel_measurable (?F k)\<close> fmes
          by presburger
        then have "expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))
          = 2 * expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) 
            * real_cond_exp M (?F k) (\<lambda>x. (f (Suc k) x)) x)"
          by presburger
        then have "AE x in M. real_cond_exp M (?F (k)) (\<lambda>x. (f (Suc k) x)) x = 0"
          using fexp
          by simp
        then have "AE x in M. real_cond_exp M (?F (k)) 
          (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x)) x
          = (\<Sum>i\<in>{0..k}. f i x) * real_cond_exp M (?F k) (\<lambda>x. (f (Suc k) x)) x"
          using sigma_finite_subalgebra.real_cond_exp_mult [where ?M="M" and ?F="?F k" 
              and ?f="\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)"
              and ?g="\<lambda>x. f (Suc k) x"] SFAF fmes 
            \<open>integrable M (\<lambda>x. (\<Sum>i = 0..k. f i x) * f (Suc k) x)\<close>
            \<open>(\<lambda>x. (\<Sum>i\<in>{0..k}. f i x)) \<in> borel_measurable (?F k)\<close>
          by presburger
        then have "AE x in M. real_cond_exp M (?F k) 
          (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x)) x = 0"
          using fexp 
          by force
        then have "expectation (real_cond_exp M (?F k) 
          (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))) = 0"
          using integral_eq_zero_AE 
          by blast
        then have "expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x)) = 0"
          using \<open>expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))
          = 2 * expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))\<close>
            sigma_finite_subalgebra.real_cond_exp_int SFAF
          by (smt (verit, del_insts) \<open>integrable M (\<lambda>x. (\<Sum>i = 0..k. f i x) * f (Suc k) x)\<close>)
        then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
          expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2) + (f (Suc k) x)^2)"
          using \<open>expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
          expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. (f i x)^2)) 
          + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))\<close>
          by simp
      then show ?thesis
        by simp
    qed
  qed}
  then have "\<forall>n. expectation (\<lambda>x. (\<Sum>i\<in>{0..n}. f i x)^2) 
    = expectation (\<lambda>x. (\<Sum>i\<in>{0..n}. (f i x)^2))"
    by blast
  have "\<And>i. i \<in> {0..m} \<Longrightarrow> integrable M (\<lambda>x. (f i x)^2)"
    using f2int 
    by blast
  then have "expectation (\<lambda>x. (\<Sum> i\<in>{0..m}. (f i x)^2)) 
    = (\<Sum> i\<in>{0..m}. expectation (\<lambda>x. (f i x)^2))"
    by (simp add: Bochner_Integration.integral_sum)
  have "prob (?T m) \<le> expectation (\<lambda>x. (\<Sum> i\<in>{0..m}. (f i x)^2)) / (\<epsilon>^2)"
    using \<open>prob (?T m) \<le> expectation (\<lambda>x. (?S m x)^2) / (\<epsilon>^2)\<close>
      \<open>\<And>n. expectation (\<lambda>x. (\<Sum>i = 0..n. f i x)\<^sup>2) = expectation (\<lambda>x. \<Sum>i = 0..n. (f i x)\<^sup>2)\<close> 
      \<open>\<And>n. prob {x \<in> space M. \<epsilon> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. f i x\<bar>)} 
        \<le> expectation (\<lambda>x. (\<Sum>i = 0..n. f i x)\<^sup>2) / \<epsilon>\<^sup>2\<close> 
    by presburger
  then show ?thesis
    using \<open>expectation (\<lambda>x. (\<Sum> i\<in>{0..m}. (f i x)^2)) = (\<Sum> i\<in>{0..m}. expectation (\<lambda>x. (f i x)^2))\<close>
    by metis
qed

end