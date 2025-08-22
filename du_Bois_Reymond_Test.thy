theory du_Bois_Reymond_Test
  imports "HOL-Analysis.Analysis"
    Divergence_Comparison_Test

begin

notation norm ("\<parallel>_\<parallel>")

lemma infinite_nat_split_infinite:
  fixes A :: "nat set" and n :: nat
  assumes "infinite A"
  shows "infinite {m\<in>A. m > n}"
proof -
  have "({m\<in>A. m\<ge>n}-{n}) = {m\<in>A. m > n}"
    by auto
  have "infinite {m\<in>A. m\<ge>n}"
    using assms dual_order.trans finite_nat_set_iff_bounded_le linorder_le_cases mem_Collect_eq
    by (smt (verit, del_insts))
  then have "infinite ({m\<in>A. m\<ge>n}-{n})"
    by simp
  then show ?thesis
    using \<open>({m\<in>A. m\<ge>n}-{n}) = {m\<in>A. m > n}\<close>
    by argo
qed

text\<open>First, we prove the standard du Bois-Reymond test for positive sequences\<close>
theorem duboisreymond_test_real_pos:
  fixes a :: "nat \<Rightarrow> real"
  assumes "\<forall>n. a n > 0"
  shows "summable a = (\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) 
    \<and> (\<forall>n. b n > 0) \<and> summable (\<lambda>n. a n * b n))"
proof -
  have "summable a \<Longrightarrow> (\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) 
    \<and> (\<forall>n. b n > 0) \<and> summable (\<lambda>n. a n * b n))"
  proof -
    assume "summable a"
    then obtain A where A_defn:"a sums A"
      by blast
    then have "A>0"
      using suminf_pos assms sums_iff
      by metis
    let ?r = "\<lambda>k. suminf (\<lambda>n. a (n+k))"
    have "?r \<longlonglongrightarrow> 0"
      using \<open>summable a\<close> suminf_exist_split2
      by blast
    have 0:"\<forall>n. ?r n = A - sum a {..<n}"
      using A_defn sums_split_initial_segment sums_unique
      by metis
    then have "incseq (\<lambda>n. sum a {..<n})"
      using assms incseq_sumI order_less_imp_le
      by metis
    then have "decseq ?r"
      using 0
      by (simp add: decseq_def incseq_def)
    have 00:"\<forall>n. ?r n \<ge> ?r (Suc n)"
      using \<open>decseq ?r\<close> decseq_SucD
      by blast
    have "\<forall>n. ?r n > 0"
      using assms A_defn suminf_pos summable_def sums_split_initial_segment
      by metis
    then have "\<forall>n. root 2 (?r n) > 0"
      by simp
    let ?c = "\<lambda>n. 1 / root 2 (?r n)"
    have "\<forall>n. ?c n > 0"
      using \<open>\<forall>n. ?r n > 0\<close>
      by auto
    have "\<forall>\<epsilon>. eventually (\<lambda>n. ?c n > \<epsilon>) sequentially"
    proof -
      have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<bar>?r n\<bar> < \<epsilon>"
        using LIMSEQ_D \<open>?r \<longlonglongrightarrow> 0\<close>
        by fastforce
      then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. ?r n < \<epsilon>"
        using \<open>\<forall>n. ?r n > 0\<close>
        by fastforce
      {fix \<epsilon> :: real
        assume "\<epsilon>>0"
        obtain \<epsilon>_2 where "\<epsilon>_2 = 1 / \<epsilon>^2"
          by blast
        then have "\<epsilon>_2 > 0"
          using \<open>\<epsilon>>0\<close>
          by force
        then have "\<exists>N. \<forall>n\<ge>N. ?r n < \<epsilon>_2"
          using \<open>\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<bar>?r n\<bar> < \<epsilon>\<close>
          by fastforce
        then have "\<exists>N. \<forall>n\<ge>N. root 2 (?r n) < root 2 (\<epsilon>_2)"
          using \<open>\<epsilon>_2 > 0\<close>
          by simp
        then have 2:"\<exists>N. \<forall>n\<ge>N. 1 / (root 2 (?r n)) > 1 / root 2 (\<epsilon>_2)"
          using \<open>\<forall>n. root 2 (?r n) > 0\<close> frac_less2 le_numeral_extra(4) zero_less_one
          by metis
        then have "\<exists>N. \<forall>n\<ge>N. 1 / (root 2 (?r n)) > \<epsilon>"
        proof -
          have "root 2 (\<epsilon>_2) = 1 / \<epsilon>"
            using \<open>\<epsilon>>0\<close> \<open>\<epsilon>_2 > 0\<close> \<open>\<epsilon>_2 = 1 / \<epsilon>\<^sup>2\<close> pos2 real_root_divide real_root_one real_sqrt_abs 
              sqrt_def
            by (smt (verit))
          then have "1 / root 2 (\<epsilon>_2) = \<epsilon>"
            by simp
          then show ?thesis
            using 2 
            by blast
        qed}
      then have "\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. 1 / root 2 (?r n) > \<epsilon>"
        using \<open>\<forall>n. 0 < root 2 (\<Sum>na. a (na + n))\<close> add.right_neutral add_0_left 
          add_mono_thms_linordered_field(4) linorder_not_le zero_less_divide_1_iff
        by metis
      then show ?thesis
        using eventually_sequentially  
        by presburger
    qed
    then have "summable (\<lambda>n. a n * ?c n)"
    proof -
      have "\<forall>n. (\<lambda>x. ?c n) integrable_on {?r (Suc n)..?r n}"
        by blast
      have "\<forall>n. ?r n - ?r (Suc n) = A - sum a {..<n} - (A - sum a {..<Suc n})"
        using \<open>\<forall>n. ?r n = A - sum a {..<n}\<close> 
        by presburger
      then have "\<forall>n. ?r n - ?r (Suc n) = a n"
        by simp
      then have "\<forall>n. a n * ?c n = (1 / root 2 (?r n)) * (?r n - ?r (Suc n))"
        by fastforce
      then have 4:"\<forall>r>0. ((\<lambda>x. 1/(root 2 x)) has_integral (2 * (root 2 r))) {0..r}"
      proof -
        {fix r :: real
          assume "r>0"
          have "\<forall>x>0. root 2 x = x powr (0.5)"
            using root_powr_inverse
            by simp
          then have "\<forall>x\<in>{0..r}. root 2 x = x powr (0.5)"
            by (simp add: powr_def)
          then have 3:"\<forall>x\<in>{0..r}. 1 / root 2 x = x powr (-0.5)"
            by (simp add: powr_minus_divide)
          then have "((\<lambda>x. x powr (-0.5)) has_integral r powr 0.5 / 0.5) {0..r}"
            using has_integral_powr_from_0 [where ?a="-0.5" and ?c="r"] \<open>r>0\<close>
            by argo
          then have "((\<lambda>x. x powr (-0.5)) has_integral 2 * (r powr 0.5)) {0..r}"
            by argo
          then have "((\<lambda>x. x powr (-0.5)) has_integral 2 * (root 2 r)) {0..r}"
            using root_powr_inverse \<open>r>0\<close>
            by auto
          then have "((\<lambda>x. 1/(root 2 x)) has_integral (2 * (root 2 r))) {0..r}"
            using 3 has_integral_eq
            by (metis (mono_tags, lifting))}
        then show ?thesis
          by blast
      qed
      then have "\<forall>x y. x>0\<and>y\<ge>x \<longrightarrow> integral {0..y} (\<lambda>x. 1/(root 2 x))
          = integral {0..x} (\<lambda>x. 1/(root 2 x)) + integral {x..y} (\<lambda>x. 1/(root 2 x))"
        using Henstock_Kurzweil_Integration.integral_combine integrable_on_def
        by (smt (verit, best))
      then have "\<forall>x y. x>0\<and>y\<ge>x \<longrightarrow> integral {x..y} (\<lambda>x. 1/(root 2 x))
          = integral {0..y} (\<lambda>x. 1/(root 2 x)) - integral {0..x} (\<lambda>x. 1/(root 2 x))"
        by simp
      then have "\<forall>x y. x>0\<and>y\<ge>x \<longrightarrow> integral {x..y} (\<lambda>x. 1/(root 2 x))
          = 2 * root 2 y - 2 * root 2 x"
        using 4 integral_unique
        by (smt (verit, del_insts))
      then have 45:"\<forall>n. integral {?r (Suc n)..?r n} (\<lambda>x. 1/(root 2 x)) 
          = 2 * root 2 (?r n) - 2 * root 2 (?r (Suc n))"
        using 00 \<open>\<forall>n. ?r n >0\<close>
        by metis
      then have "\<forall>n. (\<lambda>x. 1/(root 2 x)) integrable_on {?r (Suc n)..?r n}"
        using integrable_on_def
        by (smt (z3) \<open>\<forall>n. ?r n - ?r (Suc n) = a n\<close> assms eq_integralD pos2 real_root_eq_iff)
      have 5:"\<forall>n. \<forall>r\<in>{?r (Suc n)..?r n}. ?c n \<le> 1 / (root 2 r)"
        using \<open>\<forall>n. ?r n - ?r (Suc n) = A - sum a {..<n} - (A - sum a {..<Suc n})\<close> 
          \<open>\<forall>n. ?r n = A - sum a {..<n}\<close> \<open>\<forall>n. 0 < ?r n\<close> atLeastAtMost_iff frac_le pos2 
          real_root_gt_0_iff real_root_less_iff
        by (smt (z3))
      have "\<forall>n. integral {?r (Suc n)..?r n} (\<lambda>x. ?c n) = ?c n * (?r n - ?r (Suc n))"
        using 00 content_real
        by auto
      then have "\<forall>n. integral {?r (Suc n)..?r n} (\<lambda>x. ?c n) = ?c n * a n"
        using \<open>\<forall>n. ?r n - ?r (Suc n) = a n\<close> 
        by presburger
      then have "\<forall>n. ?c n * a n \<le> integral {?r (Suc n)..?r n} (\<lambda>x. 1/(root 2 x))"
        using 5 integral_le \<open>\<forall>n. (\<lambda>x. 1/(root 2 x)) integrable_on {?r (Suc n)..?r n}\<close>
          \<open>\<forall>n. (\<lambda>x. ?c n) integrable_on {?r (Suc n)..?r n}\<close> integral_Un
        by (smt (verit, ccfv_SIG))
      then have "\<forall>n. ?c n * a n \<le> 2 * root 2 (?r n) - 2 * root 2 (?r (Suc n))"
        using 45 
        by fastforce
      then have 6:"\<forall>n. \<bar>?c n * a n\<bar> \<le> 2 * root 2 (?r n) - 2 * root 2 (?r (Suc n))"
      proof -
        have "\<forall>n. a n > 0 \<and> ?c n > 0"
          using assms 
          by (simp add: \<open>\<forall>n. 0 < root 2 (?r n)\<close>)
        then have "\<forall>n. ?c n * a n > 0"
          by simp
        then show ?thesis
          using \<open>\<forall>n. ?c n * a n \<le> 2 * root 2 (?r n) - 2 * root 2 (?r (Suc n))\<close>
          by (smt (verit, best))
      qed
      have "(\<lambda>n. 2 * root 2 (?r n)) \<longlonglongrightarrow> 0"
      proof -
        {fix \<epsilon> :: real
          assume "\<epsilon>>0"
          then obtain \<epsilon>' where \<epsilon>'_def:"\<epsilon>' = (\<epsilon> / 2) powr 2"
            by blast
          then have "\<epsilon>'>0"
            using \<open>\<epsilon>>0\<close> \<epsilon>'_def
            by force
          then obtain N where "\<forall>n\<ge>N. \<bar>?r n\<bar> < \<epsilon>'"
            using \<open>?r \<longlonglongrightarrow> 0\<close> LIMSEQ_def real_norm_def norm_conv_dist
            by metis 
          then have "\<forall>n\<ge>N. ?r n < \<epsilon>'"
            by fastforce
          then have "\<forall>n\<ge>N. root 2 (?r n) < root 2 \<epsilon>'"
            by simp
          then have "\<forall>n\<ge>N. root 2 (?r n) < \<epsilon>' powr (1/2)"
            using root_powr_inverse \<open>\<epsilon>'>0\<close>
            by simp
          then have "\<forall>n\<ge>N. root 2 (?r n) < ((\<epsilon>/2) powr 2) powr (1/2)"
            using \<epsilon>'_def
            by simp
          then have "\<forall>n\<ge>N. root 2 (?r n) < (\<epsilon>/2)"
            using \<open>\<epsilon>>0\<close>
            by auto
          then have "\<forall>n\<ge>N. 2 * root 2 (?r n) < \<epsilon>"
            by fastforce
          then have "\<exists>N. \<forall>n\<ge>N. 2 * root 2 (?r n) < \<epsilon>"
            by blast}
        then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. 2 * root 2 (?r n) < \<epsilon>"
          by blast
        then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<bar>2 * root 2 (?r n)\<bar> < \<epsilon>"
          using real_norm_def \<open>\<forall>n. ?r n > 0\<close> abs_of_nonneg norm_mult_numeral1 pos2 real_root_pos_pos
          by metis
        then show ?thesis
          using LIMSEQ_def real_norm_def norm_conv_dist
          by force
      qed
      then have "summable (\<lambda>n. 2 * root 2 (?r n) - 2 * root 2 (?r (Suc n)))"
        using telescope_sums' summable_def 
        by blast
      then have "summable (\<lambda>n. ?c n * a n)"
        using 6 summable_comparison_test [where ?f="\<lambda>n. ?c n * a n" 
            and ?g="\<lambda>n. 2 * root 2 (?r n) - 2 * root 2 (?r (Suc n))"]
        by fastforce
      then show ?thesis 
        by simp
    qed
    then have "(\<forall>\<epsilon>. eventually (\<lambda>n. ?c n > \<epsilon>) sequentially) 
        \<and> (\<forall>n. ?c n > 0) \<and> summable (\<lambda>n. a n * ?c n)"
      using \<open>\<forall>\<epsilon>. eventually (\<lambda>n. ?c n > \<epsilon>) sequentially\<close> \<open>\<forall>n. ?c n > 0\<close>
      by blast
    then show "\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) 
        \<and> (\<forall>n. b n > 0) \<and> summable (\<lambda>n. a n * b n)"
      by fast
  qed
  have "(\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) \<and> (\<forall>n. b n > 0) 
    \<and> summable (\<lambda>n. a n * b n)) \<Longrightarrow> summable a"
  proof -
    assume ass:"\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) \<and> (\<forall>n. b n > 0) 
      \<and> summable (\<lambda>n. a n * b n)"
    have "summable a"
    proof (rule ccontr)
      assume "\<not>summable a"
      obtain b where b_defn:"(\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) \<and> (\<forall>n. b n > 0) 
          \<and> summable (\<lambda>n. a n * b n)"
        using ass 
        by blast
      then have "\<not>summable (\<lambda>n. a n * b n)"
      proof -
        have "eventually (\<lambda>n. b n > 1) sequentially"
          using b_defn 
          by blast
        then have "eventually (\<lambda>n. a n * b n > a n) sequentially"
          using assms 
          by force
        then obtain N where "\<forall>n\<ge>N. a n * b n > a n" 
          using eventually_sequentially 
          by auto
        then have "\<not>summable (\<lambda>n. (\<lambda>n. a n * b n) (n+N))"
        proof -
          have "\<not>summable (\<lambda>n. a (n+N))"
            using \<open>\<not>summable a\<close> 
            by simp
          then show ?thesis
            using divergence_comparison_test assms
            by (smt (verit) \<open>\<forall>n\<ge>N. a n < a n * b n\<close> le_add_same_cancel2 zero_le)
        qed
        then have "\<not>summable (\<lambda>n. (\<lambda>n. a n * b n) n)"
          using summable_def sums_iff_shift'
          by fast
        then show "\<not>summable (\<lambda>n. a n * b n)"
          by blast
      qed
      then show "False"
        using b_defn 
        by blast
    qed
    then show ?thesis
      by blast
  qed
  then show ?thesis
    using \<open>summable a \<Longrightarrow> (\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) \<and> (\<forall>n. b n > 0) 
      \<and> summable (\<lambda>n. a n * b n))\<close>
    by satx
qed

text\<open>Next results set up the proof for du Bois-Reymond with non-negative sequences, not just 
     positive sequences\<close>

text\<open>nonzeros_set: given a sequence of reals, return the set of all indices of the sequence which 
     are non-zero\<close>
definition nonzeros_set :: "(nat \<Rightarrow> real) \<Rightarrow> nat set" where
"nonzeros_set a = {n. a n \<noteq> 0}"

text \<open>nth_seq: given a set of naturals A; what is the nth number if we order the set?\<close>
fun nth_seq :: "nat \<Rightarrow> nat set \<Rightarrow> nat" where
"nth_seq 0 A = (if A={} then 0 else (LEAST n. n\<in>A))" |
"nth_seq (Suc m) A = (if {n\<in>A. n > nth_seq m A}={} then 0 else (LEAST n. n\<in>A \<and> n > nth_seq m A))"

text\<open>seq_nth: give a set of naturals A; what is the ranking of the highest element less than or 
     equal to n if we order the set?\<close>
definition seq_nth :: "nat \<Rightarrow> nat set \<Rightarrow> nat" where 
"seq_nth n A = card {n'\<in>A. n'<n}"

text\<open>dezero_seq: given a sequence of reals, return a sequence in the same order with no zero 
     elements\<close>
definition dezero_seq :: "(nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
"dezero_seq a n = a (nth_seq n (nonzeros_set a))"

text\<open>padout_for_zeros: given two real sequences, b and a, return a sequence c where c 0 = b 0;
     for c 1, check if a 1 is 0; if it is, repeat b 0, if not, use b 1;
     repeat\<close>
fun padout_for_zeros :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
"padout_for_zeros b a 0 = b 0" |
"padout_for_zeros b a (Suc m) = (if (Suc m) \<notin> nonzeros_set a then padout_for_zeros b a m
  else b (seq_nth (Suc m) (nonzeros_set a)))"

lemma seq_nth_works: "\<forall>n\<in>A. \<forall>m\<in>A. (seq_nth n A > seq_nth m A) = (n > m)"
proof -
  have 0:"\<And>n::nat. \<And>A::nat set. finite {n'\<in>A. n'<n}"
    by simp
  {fix n m :: nat
    assume "n\<in>A \<and> m\<in>A"
    then have 1:"seq_nth n A = card {n'\<in>A. n'<n} \<and> seq_nth m A = card {n'\<in>A. n'<m}"
      using seq_nth_def
      by presburger
    {
      assume "n>m"
      then have 2:"{n'\<in>A. n'<n} - {n'\<in>A. n'<m} = {n'\<in>A. n'<n \<and> n'\<ge>m}"
        by fastforce
      then have 3:"card {n'\<in>A. n'<n \<and> n'\<ge>m} > 0 \<and> {n'\<in>A. n'<m} \<subset> {n'\<in>A. n'<n}"
        using \<open>n\<in>A \<and> m\<in>A\<close> \<open>n>m\<close>
        by force
      then have "card {n'\<in>A. n'<n} - card {n'\<in>A. n'<m} > 0"
        using 0 2 3 card_Diff_subset subset_iff_psubset_eq
        by metis
      then have "seq_nth n A > seq_nth m A"
        using 1 
        by linarith}}
  then have 4:"\<And>n m. n\<in>A\<and>m\<in>A\<and>n>m \<Longrightarrow> seq_nth n A > seq_nth m A"
    by blast
  {fix n m :: nat
    assume "n\<in>A \<and> m\<in>A"
    then have 1:"seq_nth n A = card {n'\<in>A. n'<n} \<and> seq_nth m A = card {n'\<in>A. n'<m}"
      using seq_nth_def
      by presburger
    {
      assume "seq_nth n A > seq_nth m A"
      have "n > m"
      proof (rule ccontr)
        {assume "m \<ge> n"
          then have "m>n \<Longrightarrow> seq_nth m A > seq_nth n A"
            using 4 \<open>n\<in>A \<and> m\<in>A\<close>
            by blast
          then have "m=n \<Longrightarrow> seq_nth m A = seq_nth n A"
            by blast
          then have "seq_nth m A \<ge> seq_nth n A"
            using \<open>m\<ge>n\<close> \<open>m>n \<Longrightarrow> seq_nth m A > seq_nth n A\<close>
            by force
          then have False
            using \<open>seq_nth n A > seq_nth m A\<close>
            by simp}
        then show "\<not> m < n \<Longrightarrow> False"
          by simp
      qed}}
  then show ?thesis
    using 4 
    by blast
qed

lemma dezero_seq_works_infinite:
  fixes a :: "nat \<Rightarrow> real"
  assumes "infinite (nonzeros_set a)"
  shows "\<forall>n. dezero_seq a n \<noteq> 0"
proof -
  have 1:"\<forall>n\<in>nonzeros_set a. \<exists>n'\<in>nonzeros_set a. n' = (LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)"
    using assms infinite_nat_iff_unbounded LeastI
    by (metis (mono_tags, lifting))
  {fix n :: nat
    have "nth_seq n (nonzeros_set a) \<in> nonzeros_set a"
    proof (induction n)
      case 0 
      then show "nth_seq 0 (nonzeros_set a) \<in> nonzeros_set a"
        using nonzeros_set_def nth_seq.simps LeastI assms infinite_nat_iff_unbounded 
          mem_Collect_eq infinite_imp_nonempty
        by (smt (verit, del_insts))
    next
      case (Suc m)
      then have 2:"\<exists>n'\<in>nonzeros_set a. n' 
        = (LEAST n'. n'\<in>nonzeros_set a \<and> n'>nth_seq m (nonzeros_set a))"
        using 1 
        by simp
      then have "infinite {n'. n'\<in>nonzeros_set a \<and> n'>nth_seq m (nonzeros_set a)}"
        using Suc infinite_nat_split_infinite assms
        by blast
      then show "nth_seq (Suc m) (nonzeros_set a) \<in> nonzeros_set a"
        using nonzeros_set_def dezero_seq_def nth_seq.simps assms infinite_nat_iff_unbounded
          2 infinite_imp_nonempty
        by auto
    qed}
  then show ?thesis
    using dezero_seq_def nonzeros_set_def
    by simp
qed

lemma nth_seq_props:
  fixes A :: "nat set" and n :: nat
  assumes "infinite A"
  shows "\<And>n. nth_seq n A \<in> A" "\<And>n. \<forall>m. nth_seq (n+Suc m) A > nth_seq n A" 
    "incseq (\<lambda>n. nth_seq n A)" "inj (\<lambda>n. nth_seq n A)" 
    "\<And>n. card ((\<lambda>n. nth_seq n A) ` {0..n}) = Suc n"
    "card {j\<in>A. j < nth_seq n A} = n" "\<forall>a\<in>A. \<exists>n. nth_seq n A = a"
proof -
  show "\<And>n. nth_seq n A \<in> A"
  proof -
    {fix n :: nat
      have "nth_seq n A \<in> A"
      proof (induction n)
        case 0
        then show ?case
          using infinite_imp_nonempty Inf_nat_def Inf_nat_def1 assms
          by auto
      next
        case (Suc n)
        then have "infinite {m\<in>A. m > nth_seq n A}"
          using assms infinite_nat_split_infinite
          by blast
        then have "nth_seq (Suc n) A = (LEAST m. m\<in>{m\<in>A. m > nth_seq n A})"
          using assms infinite_imp_nonempty
          by auto
        then show ?case
          using infinite_imp_nonempty Inf_nat_def1 \<open>infinite {m\<in>A. m > nth_seq n A}\<close> LeastI_ex 
            mem_Collect_eq
          by (metis (mono_tags, lifting))
      qed}
    then show "\<And>n. nth_seq n A \<in> A"
      by blast
  qed
  {fix m n :: nat      
  have "nth_seq n A < nth_seq (n+Suc m) A"
  proof (induction m)
    case 0
    then have "infinite {j\<in>A. j > nth_seq n A}"
      using assms infinite_nat_split_infinite
      by blast
    then have "nth_seq (n+Suc 0) A = (LEAST j. j\<in>{j\<in>A. j > nth_seq n A})"
      using infinite_imp_nonempty
      by auto
    then show "nth_seq (n+Suc 0) A > nth_seq n A"
      using infinite_imp_nonempty Inf_nat_def1 \<open>infinite {j\<in>A. j > nth_seq n A}\<close> LeastI_ex 
        mem_Collect_eq
      by (metis (mono_tags, lifting))
  next
    case (Suc m)
    then have "infinite {j\<in>A. j > nth_seq (n+Suc m) A}"
      using assms infinite_nat_split_infinite
      by blast
    have "Suc (n+Suc m) = n + Suc (Suc m)"
      by auto
    then have "nth_seq (n + Suc (Suc m)) A = (LEAST j. j\<in>A \<and> j > nth_seq (n+Suc m) A)"
      using infinite_imp_nonempty \<open>infinite {j\<in>A. j > nth_seq (n+Suc m) A}\<close> nth_seq.simps(2)
      by metis
    then have "nth_seq (n+Suc (Suc m)) A > nth_seq (n+Suc m) A"
      using infinite_imp_nonempty Inf_nat_def1 \<open>infinite {j\<in>A. j > nth_seq (n+Suc m) A}\<close> LeastI_ex 
        mem_Collect_eq
      by (metis (mono_tags, lifting))
    then show ?case
      using Suc 
      by linarith
  qed}
  then show "\<And>n. \<forall>m. nth_seq (n+Suc m) A > nth_seq n A"
    by blast
  then show "incseq (\<lambda>n. nth_seq n A)"
    using incseq_def \<open>\<And>na m. nth_seq na A < nth_seq (na + Suc m) A\<close> add_Suc_right 
      less_mono_imp_le_mono less_natE
    by metis
  then show "inj (\<lambda>n. nth_seq n A)"
  proof -
    {fix m n :: nat
    assume "nth_seq m A = nth_seq n A"
    have "m = n"
    proof (rule ccontr)
      assume "m \<noteq> n"
      then have "m > n \<or> n > m"
        by fastforce
      then have "nth_seq m A > nth_seq n A \<or> nth_seq n A > nth_seq m A"
        using \<open>\<And>n m. nth_seq (n+Suc m) A > nth_seq n A\<close> add_Suc_right less_natE
        by metis
      then show False
        using \<open>nth_seq m A = nth_seq n A\<close>
        by auto
    qed}
    then show ?thesis
      using inj_on_def inj_def 
      by blast
  qed
  show "\<And>n. card ((\<lambda>n. nth_seq n A) ` {0..n}) = Suc n"
  proof -
    have "\<And>n. card {0..n} = Suc n"
      by auto
    then show "\<And>n. card ((\<lambda>n. nth_seq n A) ` {0..n}) = Suc n"
      using \<open>inj (\<lambda>n. nth_seq n A)\<close> card_image injD inj_on_def
      by metis
  qed
  show "\<forall>a\<in>A. \<exists>n. nth_seq n A = a"
  proof (rule ccontr)
    {assume "\<exists>a\<in>A. \<nexists>n. nth_seq n A = a"
      then obtain a where a_defn:"a = (LEAST a. a\<in>A \<and> (\<nexists>n. nth_seq n A = a))"
        by blast
      then have "a\<in>A \<and> (\<nexists>n. nth_seq n A = a) \<and> (\<nexists>a'. a'\<in>A \<and> (\<nexists>n. nth_seq n A = a') \<and> a' < a)"
        using \<open>\<exists>a\<in>A. \<nexists>n. nth_seq n A = a\<close> LeastI not_less_Least
        by (smt (verit, ccfv_threshold))
      then have "a \<noteq> (LEAST j. j\<in>A)"
        using infinite_imp_nonempty assms nth_seq.simps(1)
        by metis
      then have "{b\<in>A. b < a} \<noteq> {}"
        using assms Collect_empty_eq_bot LeastI antisym_conv3 bot_empty_eq emptyE not_less_Least
          \<open>a \<in> A \<and> (\<nexists>n. nth_seq n A = a) \<and> (\<nexists>a'. a' \<in> A \<and> (\<nexists>n. nth_seq n A = a') \<and> a' < a)\<close> 
        by metis
      then have "finite {b\<in>A. b < a}"
        by auto
      then obtain b where b_defn:"b = (GREATEST b. b \<in> {b\<in>A. b < a})"
        using infinite_nat_split_infinite infinite_imp_nonempty assms 
        by blast
      then have "b<a \<and> b \<in> A"
        using \<open>{b\<in>A. b < a} \<noteq> {}\<close> \<open>finite {b\<in>A. b < a}\<close> GreatestI_nat Collect_cong Collect_mem_eq 
          Set.empty_def all_not_in_conv dual_order.refl empty_Collect_eq empty_iff 
          finite_has_maximal linorder_le_cases mem_Collect_eq
        by (smt (verit, ccfv_threshold))
      then have "\<nexists>b'. b'\<in>{b''\<in>A.  b''<a} \<and> b'>b"
        using b_defn Greatest_le_nat assms finite_nat_set_iff_bounded_le less_not_refl 
          less_or_eq_imp_le order_antisym_conv \<open>finite {b\<in>A. b < a}\<close>
        by (metis (no_types, lifting))
      then have "\<nexists>b'. b'\<in>{b''\<in>A. b''<a \<and> b''>b}"
        by blast
      then have "a = (LEAST a. a\<in>{b''\<in>A. b''>b})"
        using LeastI Least_le \<open>b < a \<and> b \<in> A\<close> exists_least_iff mem_Collect_eq nat_neq_iff 
          not_less_Least 
          \<open>a \<in> A \<and> (\<nexists>n. nth_seq n A = a) \<and> (\<nexists>a'. a' \<in> A \<and> (\<nexists>n. nth_seq n A = a') \<and> a' < a)\<close>
        by (smt (verit, del_insts))
      then have "\<exists>n. b = nth_seq n A"
        using \<open>a \<in> A \<and> (\<nexists>n. nth_seq n A = a) \<and> (\<nexists>a'. a' \<in> A \<and> (\<nexists>n. nth_seq n A = a') \<and> a' < a)\<close>
          \<open>b<a \<and> b \<in> A\<close>
        by blast
      then obtain n where "b = nth_seq n A"
        by blast
      then have "nth_seq (Suc n) A = (LEAST a'. a'\<in>A \<and> b < a')"
        using assms infinite_nat_split_infinite infinite_imp_nonempty assms
        by auto
      then have "nth_seq (Suc n) A = a"
        using \<open>a = (LEAST a. a\<in>{b''\<in>A. b''>b})\<close>
        by auto
      then have False
        using \<open>a\<in>A \<and> (\<nexists>n. nth_seq n A = a) \<and> (\<nexists>a'. a'\<in>A \<and> (\<nexists>n. nth_seq n A = a') \<and> a' < a)\<close>
        by fast}
    then show "\<not> (\<forall>a\<in>A. \<exists>n. nth_seq n A = a) \<Longrightarrow> False"
      by blast
  qed
  show "card {j\<in>A. j < nth_seq n A} = n"
  proof (induction n)
    case 0
    have "nth_seq 0 A = (LEAST j. j\<in>A)"
      using infinite_imp_nonempty assms
      by auto
    then show ?case
      using not_less_Least 
      by force
  next
    case (Suc m)
    then have "nth_seq (Suc m) A = (LEAST j. j\<in>A \<and> nth_seq m A < j)"
      using infinite_imp_nonempty assms infinite_nat_split_infinite
      by auto
    then have "\<forall>j\<in>A. j < nth_seq (Suc m) A \<longrightarrow> (\<exists>n. nth_seq n A = j \<and> n < Suc m)"
      using \<open>\<forall>a\<in>A. \<exists>n. nth_seq n A = a\<close> \<open>\<forall>m. nth_seq (n+Suc m) A > nth_seq n A\<close> Suc_lessI 
        \<open>\<And>na m. nth_seq na A < nth_seq (na + Suc m) A\<close> add_Suc_right less_imp_Suc_add not_add_less1 
        not_less_eq
      by metis
    then have "\<nexists>j. j\<in>A \<and> j < nth_seq (Suc m) A \<and> j \<notin> (\<lambda>n. nth_seq n A) ` {0..m}"
      by fastforce
    then have 10:"\<forall>j\<in>{j\<in>A. j < nth_seq (Suc m) A}. j \<in> (\<lambda>n. nth_seq n A) ` {0..m}"
      by blast
    then have "\<forall>j\<in>(\<lambda>n. nth_seq n A) ` {0..m}. j\<in>{j\<in>A. j < nth_seq (Suc m) A}"
    proof -
      have 11:"\<And>j. j\<in>(\<lambda>n. nth_seq n A) ` {0..m} \<longrightarrow> j \<in> A"
        using \<open>\<And>n. nth_seq n A \<in> A\<close> assms
        by blast
      have "\<And>j. j\<in>(\<lambda>n. nth_seq n A) ` {0..m} \<longrightarrow> (\<exists>n\<in>{0..m}. j = nth_seq n A \<and> n < Suc m)"        
        by auto
      then have "\<And>j. j\<in>(\<lambda>n. nth_seq n A) ` {0..m} \<longrightarrow> j < nth_seq (Suc m) A"
        using \<open>\<And>n. \<forall>m. nth_seq (n+Suc m) A > nth_seq n A\<close> assms add_Suc_right less_imp_Suc_add
        by metis
      then show ?thesis
        using 11 by blast
    qed
    then have "{j\<in>A. j < nth_seq (Suc m) A} = (\<lambda>n. nth_seq n A) ` {0..m}"
      using 10
      by blast
    then have "card {j\<in>A. j < nth_seq (Suc m) A} = card ((\<lambda>n. nth_seq n A) ` {0..m})"
      by argo
    then show ?case
      using \<open>\<And>n. card ((\<lambda>n. nth_seq n A) ` {0..n}) = Suc n\<close>
      by presburger
  qed
qed

lemma seq_nth_inv: 
  assumes "infinite A"
  shows "seq_nth (nth_seq n A) A = n"
proof (induction n)
  case 0
  then have "nth_seq 0 A = (LEAST m. m\<in>A)"
    using infinite_imp_nonempty assms
    by auto
  then have "seq_nth 0 A = card {m\<in>A. m < 0}"
    using seq_nth_def 
    by blast
  then have "seq_nth (LEAST m. m\<in>A) A = 0"
    using not_less_Least seq_nth_def 
    by auto
  then show ?case
    using \<open>nth_seq 0 A = (LEAST m. m\<in>A)\<close>
    by presburger
next
  case (Suc m)
  then have 1:"nth_seq (Suc m) A = (LEAST j. j\<in>A \<and> nth_seq m A < j)"
    using infinite_imp_nonempty infinite_nat_split_infinite assms
    by auto
  then have "seq_nth (LEAST j. j\<in>A \<and> nth_seq m A < j) A 
      = card {j\<in>A. j < (LEAST k. k\<in>A \<and> nth_seq m A < k)}"
    using seq_nth_def 
    by blast
  then have "seq_nth (LEAST j. j\<in>A \<and> nth_seq m A < j) A = card {j\<in>A. j < nth_seq (Suc m) A}"
    using 1 
    by presburger
  then show ?case
    using nth_seq_props(6) assms 1 
    by metis
qed

lemma seq_nth_below_LEAST:
  fixes a :: "nat \<Rightarrow> real" and n :: nat
  assumes "n < (LEAST m. m\<in>nonzeros_set a)"
  shows "seq_nth n (nonzeros_set a) = 0"
proof -
  have "\<And>n'. n'<n \<longrightarrow> n'\<notin>nonzeros_set a"
    using assms not_less_Least order.strict_trans
    by metis
  then show ?thesis
    using seq_nth_def
    by auto
qed

lemma seq_nth_Suc:
  fixes A :: "nat set" and n :: nat
  assumes "infinite A"
  shows "seq_nth (Suc n) A = (if n \<in> A then Suc (seq_nth n A) else seq_nth n A)"
proof -
  have 1:"seq_nth n A = card {n'\<in>A. n' < n}"
    using seq_nth_def 
    by blast
  then have "n\<in>A \<Longrightarrow> {n'\<in>A. n' < Suc n} = {n'\<in>A. n' < n} \<union> {n}"
    by auto
  then have 2:"n\<in>A \<Longrightarrow> seq_nth (Suc n) A = Suc (seq_nth n A)"
    using 1 seq_nth_def 
    by simp
  then have "n\<notin>A \<Longrightarrow> {n'\<in>A. n' < Suc n} = {n'\<in>A. n' < n}"
    using less_Suc_eq 
    by auto
  then have "n\<notin>A \<Longrightarrow> seq_nth (Suc n) A = seq_nth n A"
    using 1 seq_nth_def 
    by simp
  then show ?thesis
    using 2 
    by argo
qed

lemma sum_dezero:
  fixes a :: "nat \<Rightarrow> real" and n :: nat
  assumes "infinite (nonzeros_set a)"
  shows "sum a {0..n} = (if n < (LEAST m. m\<in>nonzeros_set a) then 0 
    else sum (dezero_seq a) {0..(seq_nth (Suc n) (nonzeros_set a)) - 1})"
proof (induction n)
  case 0
  then show ?case 
  proof (cases "0<(LEAST m. m\<in>nonzeros_set a)")
    case True
    then show ?thesis 
      using nonzeros_set_def
      by fastforce
  next
    case False
    then have "0 = (LEAST m. m\<in>nonzeros_set a)"
      by simp
    then have "0\<in>nonzeros_set a"
      using LeastI assms enumerate_in_set
      by metis
    then have "{n'\<in>nonzeros_set a. n'<Suc 0} = {0}"
      by blast
    then have "(seq_nth (Suc 0) (nonzeros_set a)) - 1 = 0"
      using seq_nth_def 
      by simp
    then have "sum (dezero_seq a) {0..(seq_nth (Suc 0) (nonzeros_set a)) - 1} = (dezero_seq a) 0"
      by fastforce
    then have "sum (dezero_seq a) {0..(seq_nth (Suc 0) (nonzeros_set a)) - 1} = a 0"
      using \<open>0 = (LEAST m. m\<in>nonzeros_set a)\<close> dezero_seq_def nth_seq.simps infinite_imp_nonempty
        assms
      by metis
    then show ?thesis
      using False
      by simp
  qed
next
  case (Suc m)
  then show ?case
  proof (cases "Suc m<(LEAST m. m\<in>nonzeros_set a)")
    case True
    then have "\<forall>n\<in>{0..Suc m}. n \<notin> nonzeros_set a"
      using infinite_imp_nonempty assms Least_le
      by fastforce
    then have "\<forall>n\<in>{0..Suc m}. a n = 0"
      using nonzeros_set_def
      by blast
    then show ?thesis
      by (simp add: True)
  next
    case False
    then have 0:"sum a {0..m} =
         (if m < (LEAST m. m \<in> nonzeros_set a) then 0 else 
          sum (dezero_seq a) {0..(seq_nth (Suc m) (nonzeros_set a)) - 1})"
      using Suc
      by blast
    then show ?thesis
    proof (cases "m < (LEAST m. m\<in>nonzeros_set a)")
      case True
      then have "sum a {0..m} = 0"
        using 0 
        by presburger
      have "Suc m = (LEAST m. m\<in>nonzeros_set a)"
        using \<open>\<not>(Suc m < (LEAST m. m\<in>nonzeros_set a))\<close> \<open>m < (LEAST m. m\<in>nonzeros_set a)\<close> 
          Suc_lessI
        by metis
      then have "Suc m \<in>nonzeros_set a"
        using LeastI assms enumerate_in_set
        by metis
      then have "{n'\<in>nonzeros_set a. n' < Suc (Suc m)} = {Suc m}"
      proof -
        have "\<And>n'. n' < Suc m \<longrightarrow> n'\<notin>nonzeros_set a"
          using \<open>Suc m = (LEAST m. m\<in>nonzeros_set a)\<close> not_less_Least 
          by auto
        then have "\<And>n'. (n'\<in>nonzeros_set a \<and> n' < Suc (Suc m)) = (n' = Suc m)"
          using \<open>Suc m\<in>nonzeros_set a\<close> less_antisym 
          by blast
        then show ?thesis 
          by auto
      qed
      then have "(seq_nth (Suc (Suc m)) (nonzeros_set a)) - 1 = 0"
        using seq_nth_def 
        by simp
      then have "sum (dezero_seq a) {0..(seq_nth (Suc (Suc m)) (nonzeros_set a)) - 1} 
        = (dezero_seq a) 0"
        by fastforce
      then have "sum (dezero_seq a) {0..(seq_nth (Suc (Suc m)) (nonzeros_set a)) - 1} = a (Suc m)"
        using \<open>Suc m = (LEAST m. m\<in>nonzeros_set a)\<close> dezero_seq_def nth_seq.simps(1) 
          infinite_imp_nonempty assms 
        by metis
      then show ?thesis
        using \<open>sum a {0..m} = 0\<close> \<open>\<not>Suc m<(LEAST m. m\<in>nonzeros_set a)\<close>
        by auto
    next
      case False
      then have "sum a {0..m} = sum (dezero_seq a) {0..seq_nth (Suc m) (nonzeros_set a) - 1}"
        using Suc 
        by metis
      then show ?thesis
      proof (cases "a (Suc m) = 0")
        case True
        then have "sum a {0..m} = sum a {0..Suc m}"
          by simp
        have "Suc m \<notin> nonzeros_set a"
          using nonzeros_set_def True
          by blast
        then have "seq_nth (Suc (Suc m)) (nonzeros_set a) = seq_nth (Suc m) (nonzeros_set a)"
          using seq_nth_Suc assms \<open>\<not> m < (LEAST m. m\<in>nonzeros_set a)\<close>
          by simp
        then have "sum a {0..m} 
            = sum (dezero_seq a) {0..seq_nth (Suc (Suc m)) (nonzeros_set a) - 1}"
          using \<open>sum a {0..m} = sum (dezero_seq a) {0..seq_nth (Suc m) (nonzeros_set a) - 1}\<close>
          by presburger
        then show ?thesis
          using \<open>sum a {0..m} = sum a {0..Suc m}\<close> \<open>\<not>Suc m<(LEAST m. m\<in>nonzeros_set a)\<close>
          by presburger
      next
        case False
        then have "sum a {0..Suc m} = sum a {0..m} + a (Suc m)"
          by auto
        have "seq_nth (Suc m) (nonzeros_set a) > 0"
        proof -
          have "\<exists>n'\<le>m. n' \<in>nonzeros_set a"
            using \<open>\<not>m<(LEAST m. m \<in>nonzeros_set a)\<close> assms LeastI_ex 
              linorder_le_less_linear mem_Collect_eq nonzeros_set_def not_finite_existsD
            by (metis (no_types, lifting))
          then have "\<exists>n'<Suc m. n' \<in>nonzeros_set a"
            using le_imp_less_Suc 
            by blast
          then have "{n'\<in>nonzeros_set a. n'<Suc m} \<noteq> {}"
            by blast
          then show ?thesis
            using seq_nth_def 
            by fastforce
        qed
        have "Suc m \<in> nonzeros_set a"
          using nonzeros_set_def False
          by blast
        then have "(seq_nth (Suc (Suc m)) (nonzeros_set a) - 1) 
            = Suc ((seq_nth (Suc m) (nonzeros_set a)) - 1)"
          using seq_nth_Suc assms \<open>\<not> m < (LEAST m. m\<in>nonzeros_set a)\<close> 
            \<open>seq_nth (Suc m) (nonzeros_set a) > 0\<close>
          by simp
        then have 1:"sum a {0..Suc m} = sum (dezero_seq a) {0..seq_nth (Suc m) (nonzeros_set a) - 1}
            + a (Suc m)"
          using \<open>sum a {0..m} = sum (dezero_seq a) {0..seq_nth (Suc m) (nonzeros_set a) - 1}\<close>
            \<open>sum a {0..Suc m} = sum a {0..m} + a (Suc m)\<close>
          by presburger
        then have "dezero_seq a (Suc ((seq_nth (Suc m) (nonzeros_set a)) - 1))
            = dezero_seq a (seq_nth (Suc m) (nonzeros_set a))"
          using \<open>seq_nth (Suc m) (nonzeros_set a) > 0\<close>
          by simp
        then have "dezero_seq a (Suc ((seq_nth (Suc m) (nonzeros_set a)) - 1))
            = a (Suc m)"
          using assms seq_nth_inv dezero_seq_def \<open>Suc m \<in> nonzeros_set a\<close> nth_seq_props(7)
          by metis
        then have "sum a {0..Suc m} = sum (dezero_seq a) {0..seq_nth (Suc m) (nonzeros_set a) - 1}
            + (dezero_seq a) (Suc ((seq_nth (Suc m) (nonzeros_set a)) - 1))"
          using 1 
          by presburger
        then have "sum a {0..Suc m} 
          = sum (dezero_seq a) {0..(Suc ((seq_nth (Suc m) (nonzeros_set a)) - 1))}"
          by fastforce
        then show ?thesis
          using \<open>(seq_nth (Suc (Suc m)) (nonzeros_set a) - 1) 
            = Suc ((seq_nth (Suc m) (nonzeros_set a)) - 1)\<close>
           \<open>Suc m \<in> nonzeros_set a\<close> not_less_Least
          by metis
      qed
    qed
  qed
qed

lemma sum_nonzeros:
  fixes a :: "nat \<Rightarrow> real" and n :: nat
  assumes "infinite (nonzeros_set a)"
  shows "sum a {0..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} = sum a {0..n} 
    + a (LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)"
proof - 
  have 0:"\<forall>n''. n'' > n \<and> n'' < (LEAST n'. n'\<in>nonzeros_set a \<and> n'>n) \<longrightarrow> n'' \<notin> nonzeros_set a"
    using not_less_Least 
    by auto
  have 1:"(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n) > n"
    using assms LeastI_ex infinite_nat_iff_unbounded
    by (metis (no_types, lifting))
  then have 2:"sum a {Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)}
    = sum a {Suc n..<(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} 
      + a (LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)"
    by (meson not_less_eq sum.head_if)
  then have "\<And>m. m\<in>{Suc n..<(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} \<longrightarrow> m > n 
    \<and> m < (LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)"
    using 1 
    by simp
  then have "\<And>m. m\<in>{Suc n..<(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} \<longrightarrow> a m = 0"
    using 0 nonzeros_set_def 
    by blast
  then have 3:"sum a {Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)}
    = a (LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)"
    using 2 
    by auto
  have "finite' {0..n} \<and> finite' {Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)}
    \<and> {0..n}\<inter>{Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} = {}
    \<and> {0..n}\<union>{Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} 
      = {0..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)}"
    using 1
    by auto
  then have "sum a {0..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)} = sum a {0..n} 
    + sum a {Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)}"
    using sum_Un [where ?f="a" and ?A="{0..n}" and 
        ?B="{Suc n..(LEAST n'. n'\<in>nonzeros_set a \<and> n'>n)}"]
    by simp
  then show ?thesis 
    using 3 
    by presburger
qed

lemma dezero_seq_val:
  fixes a :: "nat \<Rightarrow> real" and n :: nat
  assumes "n \<in> (nonzeros_set a)" "infinite (nonzeros_set a)"
  shows "a n = (dezero_seq a) ((seq_nth (Suc n) (nonzeros_set a)) - 1)"
proof -
  have "seq_nth (Suc n) (nonzeros_set a) - 1 = seq_nth n (nonzeros_set a)"
    using seq_nth_Suc assms
    by simp
  then show ?thesis
    using assms dezero_seq_def nth_seq_props(7) seq_nth_inv
    by metis
qed

lemma sums_dezero:
  fixes a :: "nat \<Rightarrow> real" and x :: real
  assumes "infinite (nonzeros_set a)"
  shows "a sums x = (dezero_seq a) sums x"
proof -
  have "a sums x \<Longrightarrow> (dezero_seq a) sums x"
  proof -
    assume "a sums x"
    then have 1:"(\<lambda>n. sum a {0..n}) \<longlonglongrightarrow> x"
      using sums_def'
      by fast
    {fix r :: real
      assume "r>0"
      then obtain N where N_defn:"\<forall>n\<ge>N. \<parallel>sum a {0..n} - x\<parallel> < r"
        using 1 LIMSEQ_iff
        by fast
      then obtain N0 where N0_defn:"N0\<ge>N \<and> N0\<in>nonzeros_set a"
        using assms infinite_nat_iff_unbounded_le
        by metis
      then have "N0 \<ge> (LEAST m. m \<in>nonzeros_set a)"
        by (simp add: Least_le)
      then have 2:"\<parallel>sum (dezero_seq a) {0..(seq_nth (Suc N0) (nonzeros_set a)) - 1} - x\<parallel> < r"
        using sum_dezero assms N_defn N0_defn
        by auto
      then have "\<parallel>sum (dezero_seq a) {0..seq_nth N0 (nonzeros_set a)} - x\<parallel> < r"
        using seq_nth_Suc assms N0_defn
        by auto
      {fix m :: nat
        have "\<exists>n'\<in>nonzeros_set a. n'\<ge>N 
          \<and> nth_seq (Suc m + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) = n'
          \<and> n' = (LEAST k. k\<in>nonzeros_set a 
          \<and> k > nth_seq (m + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a))"
        proof (induction m)
          case 0
          then have "Suc 0 + seq_nth (Suc N0) (nonzeros_set a) - 1 
            = Suc (seq_nth N0 (nonzeros_set a))"
            using N0_defn seq_nth_Suc assms
            by simp
          then have "nth_seq (Suc 0 + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) =
              (LEAST k. k\<in>nonzeros_set a 
            \<and> k > nth_seq (0+seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a))"
            using nth_seq.simps(2) N0_defn infinite_nat_split_infinite infinite_imp_nonempty assms
            by auto
          then show ?case
            using N0_defn assms le_trans lessI nat_less_le nth_seq_props(1) seq_nth_inv  
              \<open>Suc 0 + seq_nth (Suc N0) (nonzeros_set a) - 1 = Suc (seq_nth N0 (nonzeros_set a))\<close>
              seq_nth_works
            by (smt (verit, best))
        next
          case (Suc k)
          then obtain n' where n'_defn:"n'\<in>nonzeros_set a \<and> n'\<ge>N 
            \<and> nth_seq (Suc k + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) = n'
            \<and> n' = (LEAST j. j\<in>nonzeros_set a 
            \<and> j > nth_seq (k + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a))"
            by blast
          then have "(Suc k + seq_nth (Suc N0) (nonzeros_set a) - 1) = seq_nth n' (nonzeros_set a)"
            using seq_nth_inv assms
            by metis
          then have "(Suc (Suc k + seq_nth (Suc N0) (nonzeros_set a) - 1)) 
            = seq_nth (Suc n') (nonzeros_set a)"
            using n'_defn assms seq_nth_Suc
            by metis
          then have "(Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) 
            = seq_nth (Suc n') (nonzeros_set a)"
            using seq_nth_Suc
            by simp
          then have "(Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) 
            = Suc (seq_nth n' (nonzeros_set a))"
            using seq_nth_Suc n'_defn assms 
            by metis
          then have "nth_seq (Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a)
                = (LEAST n. n\<in>nonzeros_set a 
              \<and> nth_seq (seq_nth n' (nonzeros_set a)) (nonzeros_set a) < n)"
            using assms infinite_nat_split_infinite infinite_imp_nonempty
            by auto
          then have "nth_seq (Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a)
              = (LEAST n. n\<in>nonzeros_set a \<and> n' < n)"
            using seq_nth_inv nth_seq_props(7) assms n'_defn
            by metis
          then have 2:"nth_seq (Suc (Suc k) 
                + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a)
              = (LEAST n. n\<in>{n\<in>nonzeros_set a. n' < n})"
            by simp
          then have "(LEAST n. n\<in>{n\<in>nonzeros_set a. n' < n}) > n' 
              \<and> (LEAST n. n\<in>{n\<in>nonzeros_set a. n' < n}) \<in> nonzeros_set a"
            using \<open>Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1 
              = Suc (seq_nth n' (nonzeros_set a))\<close> 
              assms linorder_neqE_nat n'_defn n_not_Suc_n not_add_less2 nth_seq_props(1) 
              plus_1_eq_Suc seq_nth_inv seq_nth_works
            by metis
          then have "nth_seq (Suc (Suc k) 
                + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) \<in> nonzeros_set a
              \<and> nth_seq (Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) \<ge> N
              \<and> nth_seq (Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) = 
                nth_seq (Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a)
              \<and> nth_seq (Suc (Suc k) + seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a) =
                (LEAST n. n\<in>{n\<in>nonzeros_set a. n' < n})"
            using n'_defn 2
            by auto
          then show ?case
            using n'_defn 
            by auto
        qed}
      then have 25:"\<And>m. \<exists>n'\<in>nonzeros_set a. N \<le> n' \<and>
        nth_seq (m + seq_nth (Suc N0) (nonzeros_set a)) (nonzeros_set a) = n' \<and>
        n' = (LEAST k. k \<in> nonzeros_set a 
          \<and> nth_seq ((m + seq_nth (Suc N0) (nonzeros_set a)) - 1) (nonzeros_set a) < k)"
        by fastforce
      then have 26:"\<And>n. (n\<ge>seq_nth (Suc N0) (nonzeros_set a) 
          = (n > seq_nth (Suc N0) (nonzeros_set a) - 1))"
        using seq_nth_Suc N0_defn assms
        by auto
      then have "\<And>n. n\<ge>seq_nth (Suc N0) (nonzeros_set a) 
          \<longrightarrow> (\<exists>m. n = m + seq_nth (Suc N0) (nonzeros_set a))"
        using seq_nth_Suc N0_defn assms
        by presburger
      then have 3:"\<forall>n>seq_nth (Suc N0) (nonzeros_set a) - 1. \<exists>n'\<in>nonzeros_set a. n'\<ge>N 
        \<and> nth_seq n (nonzeros_set a) = n' 
        \<and> n'=(LEAST m. m\<in>nonzeros_set a \<and> m > nth_seq (n-1) (nonzeros_set a))"
        using 25 26 N0_defn add.commute add_Suc_right assms diff_Suc_1 nat_le_iff_add seq_nth_Suc
        by blast
      {fix m :: nat
        have "\<exists>n'\<in>nonzeros_set a. n'\<ge>N 
          \<and> sum (dezero_seq a) {0..Suc m + (seq_nth (Suc N0) (nonzeros_set a) - 1)} = sum a {0..n'}
          \<and> nth_seq (Suc m + (seq_nth (Suc N0) (nonzeros_set a) - 1)) (nonzeros_set a) = n'"
        proof (induction m)
          case 0
          have "Suc m + (seq_nth (Suc N0) (nonzeros_set a) - 1) 
            > seq_nth (Suc N0) (nonzeros_set a) - 1"
            by force
          then have "\<exists>n'\<in>nonzeros_set a. n'\<ge>N
          \<and> nth_seq (Suc 0 + (seq_nth (Suc N0) (nonzeros_set a) - 1)) (nonzeros_set a) = n'
          \<and> n' = (LEAST k. k\<in>nonzeros_set a 
          \<and> k > nth_seq (seq_nth (Suc N0) (nonzeros_set a) - 1) (nonzeros_set a))"
            using 3 
            by auto
          then show ?case
            using sum_nonzeros Nat.add_diff_assoc One_nat_def Suc_diff_1 add_is_0 assms le_add1 
              n_not_Suc_n plus_1_eq_Suc seq_nth_Suc seq_nth_below_LEAST seq_nth_inv sum_dezero 
              zero_less_Suc
            by (smt (z3))
        next
          case (Suc k)
          then obtain n''' where n'''_defn: "n'''\<ge>N
            \<and> sum (dezero_seq a) {0..Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1)} 
              = sum a {0..n'''}
            \<and> nth_seq (Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1)) (nonzeros_set a) = n'''"
            by blast
          have "Suc (Suc k) + (seq_nth (Suc N0) (nonzeros_set a) - 1) 
              > seq_nth (Suc N0) (nonzeros_set a) - 1
            \<and> Suc (Suc k) + (seq_nth (Suc N0) (nonzeros_set a) - 1) - 1 
              = Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1)"
            by force
          then obtain n'' where n''_defn: "n''\<in>nonzeros_set a \<and> n''\<ge>N
            \<and> nth_seq (Suc (Suc k) + (seq_nth (Suc N0) (nonzeros_set a) - 1)) (nonzeros_set a) = n''
            \<and> n'' = (LEAST m. m\<in>nonzeros_set a \<and> m > n''')"
            using 3 n'''_defn
            by (metis (full_types))
          then have "sum (dezero_seq a) {0..Suc (Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1))}
            = sum (dezero_seq a) {0..Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1)}
              + (dezero_seq a) (Suc (Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1)))"
            by simp
          then have "sum (dezero_seq a) {0..Suc (Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1))}
            = sum a {0..n'''} + a n''"
            using n''_defn n'''_defn add.commute add_Suc_right dezero_seq_def
            by metis
          then have "sum (dezero_seq a) {0..Suc (Suc k + (seq_nth (Suc N0) (nonzeros_set a) - 1))}
            = sum a {0..n''}"
            using sum_nonzeros [where ?a="a" and ?n="n'''"]
              n''_defn n'''_defn assms 
            by presburger
          then show ?case
            using n''_defn 
            by auto
        qed}
      then have "\<forall>n>seq_nth (Suc N0) (nonzeros_set a) - 1. \<exists>n'\<in>nonzeros_set a. N \<le> n' \<and>
        sum (dezero_seq a) {0..n} = sum a {0..n'} \<and>
        nth_seq n (nonzeros_set a) = n'"
        using Suc_diff_Suc add.commute diff_add_inverse less_imp_add_positive
        by (smt (verit))
      then have "\<forall>n\<ge>seq_nth (Suc N0) (nonzeros_set a) - 1. \<parallel>sum (dezero_seq a) {0..n} - x\<parallel> < r"
        using 2 N_defn le_neq_implies_less
        by metis
      then have "\<exists>N0. \<forall>n\<ge>N0. \<parallel>sum (dezero_seq a) {0..n} - x\<parallel> < r"
        by blast}
    then show "(dezero_seq a) sums x"
      using sums_def' LIMSEQ_iff
      by blast
  qed
  have "(dezero_seq a) sums x \<Longrightarrow> a sums x"
  proof -
    assume "(dezero_seq a) sums x"
    then have 11:"\<forall>r>0. \<exists>N. \<forall>n\<ge>N. \<parallel>sum (dezero_seq a) {0..n} - x\<parallel> < r"
      using sums_def' LIMSEQ_iff
      by fast
    {fix r :: real
      assume "r>0"
      then obtain N where N_defn:"\<forall>n\<ge>N. \<parallel>sum (dezero_seq a) {0..n} - x\<parallel> < r"
        using 11 sum_dezero
        by blast
      then obtain N0 where N0_defn:"N0 = nth_seq N (nonzeros_set a) \<and> N0\<in>nonzeros_set a 
        \<and> N0 \<ge> (LEAST m. m\<in>nonzeros_set a)"
        using nth_seq_props(1) assms Least_le
        by fast
      then have "seq_nth (Suc N0) (nonzeros_set a) - 1 = seq_nth N0 (nonzeros_set a)"
        using seq_nth_Suc assms
        by auto
      then have "sum a {0..N0} = sum (dezero_seq a) {0..N}"
        using sum_dezero nth_seq_props(7) seq_nth_inv assms N0_defn
        by auto
      {fix m :: nat
        have "\<exists>n'\<ge>N. sum a {0..m+N0} = sum (dezero_seq a) {0..n'}
          \<and> seq_nth (Suc m+N0) (nonzeros_set a) - 1 = n'"
        proof (induction m)
          case 0
          then show ?case
            using \<open>sum a {0..N0} = sum (dezero_seq a) {0..N}\<close> N0_defn seq_nth_inv  assms
              \<open>seq_nth (Suc N0) (nonzeros_set a) - 1 = seq_nth N0 (nonzeros_set a)\<close> 
            by auto
        next
          case (Suc k)
          then obtain n' where n'_defn:"n'\<ge>N \<and> sum a {0..k+N0} = sum (dezero_seq a) {0..n'}
            \<and> seq_nth (Suc k+N0) (nonzeros_set a) - 1 = n'"
            by blast
          then show ?case
          proof (cases "Suc k + N0 \<in> nonzeros_set a")
            case True
            then have "Suc k + N0 \<ge> (LEAST m. m\<in>nonzeros_set a)"
              using N0_defn 
              by auto
            then have "seq_nth (Suc (Suc k + N0)) (nonzeros_set a) - 1 =
              (Suc (seq_nth (Suc k + N0) (nonzeros_set a))) - 1"
              using seq_nth_Suc assms True
              by simp
            then have "sum a {0..Suc k+N0} 
              = sum (dezero_seq a) {0..seq_nth (Suc (Suc k + N0)) (nonzeros_set a) - 1}"
              using sum_dezero assms \<open>Suc k + N0 \<ge> (LEAST m. m\<in>nonzeros_set a)\<close>
              by presburger
            then have "sum a {0..Suc k+N0} = sum (dezero_seq a) {0..Suc n'}"
              using \<open>seq_nth (Suc (Suc k + N0)) (nonzeros_set a) - 1 =
                (Suc (seq_nth (Suc k + N0) (nonzeros_set a))) - 1\<close> n'_defn
                N0_defn Nat.add_diff_assoc True add_cancel_right_left assms diff_Suc_1 diff_is_0_eq' 
                nat_le_linear not_less_eq_eq nth_seq_props(7) plus_1_eq_Suc seq_nth_inv
              by (metis (no_types, lifting))
            then show ?thesis
              using n'_defn Nat.add_diff_assoc add.assoc diff_is_0_eq' nat_le_linear not_less_eq_eq 
                \<open>seq_nth (Suc (Suc k + N0)) (nonzeros_set a) - 1 
                  = Suc (seq_nth (Suc k + N0) (nonzeros_set a)) - 1\<close> plus_1_eq_Suc
                \<open>sum a {0..Suc k + N0} = sum (dezero_seq a) 
                  {0..seq_nth (Suc (Suc k + N0)) (nonzeros_set a) - 1}\<close>
              by metis
          next
            case False
            then have "a (Suc k + N0) = 0"
              using nonzeros_set_def 
              by blast
            then have "sum a {0..Suc k + N0} = sum a {0..k+N0}"
              by simp
            then show ?thesis
              using n'_defn seq_nth_Suc False assms
              by simp
          qed
        qed}
      then have "\<forall>n\<ge>N0. \<exists>n'\<ge>N. sum a {0..n} = sum (dezero_seq a) {0..n'}
          \<and> seq_nth (Suc n) (nonzeros_set a) - 1 = n'"
        using add_Suc ordered_cancel_comm_monoid_diff_class.diff_add
        by metis
      then have "\<forall>n\<ge>N0. \<parallel>sum a {0..n} - x\<parallel> < r"
        using N_defn 
        by presburger
      then have "\<exists>N0. \<forall>n\<ge>N0. \<parallel>sum a {0..n} - x\<parallel> < r"
        by blast}
    then show "a sums x"
      using LIMSEQ_iff sums_def'
      by blast
  qed
  then show ?thesis
    using \<open>a sums x \<Longrightarrow> (dezero_seq a) sums x\<close>
    by blast
qed

lemma summable_dezero:
  fixes a :: "nat \<Rightarrow> real" and x :: real
  assumes "infinite (nonzeros_set a)"
  shows "summable a = summable (dezero_seq a)"
  using sums_dezero summable_def assms by auto

lemma padout_for_zeros_works_1:
  fixes a b :: "nat \<Rightarrow> real" and n :: nat
  assumes "n\<in>nonzeros_set a"
  shows "padout_for_zeros b a n = b (seq_nth n (nonzeros_set a))"
proof (cases "n=0")
  case True
  then have "seq_nth n (nonzeros_set a) = 0"
    using seq_nth_def 
    by simp
  then have "b (seq_nth n (nonzeros_set a)) = b 0"
    by presburger
  then show ?thesis
    using True
    by simp
next
  case False
  then show ?thesis
    using assms padout_for_zeros.elims
    by metis
qed

lemma padout_for_zeros_works_2:
  fixes a b :: "nat \<Rightarrow> real" and n :: nat
  assumes "n\<in>nonzeros_set a"
  shows "\<forall>m. padout_for_zeros b a (m+n) \<in> b ` {seq_nth n (nonzeros_set a)..}"
proof -
  {fix m :: nat
    have "padout_for_zeros b a (m+n) \<in> b ` {seq_nth n (nonzeros_set a)..}"
    proof (induction m)
      case 0
      then show ?case
        using padout_for_zeros_works_1 assms
        by auto
    next
      case (Suc m)
      then show ?case
      proof (cases "(Suc m+n) \<in> nonzeros_set a")
        case True
        then have 1:"padout_for_zeros b a (Suc m + n) = b (seq_nth (Suc m + n) (nonzeros_set a))"
          using padout_for_zeros_works_1 assms
          by blast
        then have "(seq_nth (Suc m + n) (nonzeros_set a)) \<in> {seq_nth n (nonzeros_set a)..}"
          using seq_nth_works assms True
          by fastforce
        then show ?thesis
          using 1 
          by blast
      next
        case False
        then have 2:"padout_for_zeros b a (Suc m + n) = padout_for_zeros b a (m + n)"
          by simp
        then show ?thesis
          using Suc
          by presburger
      qed
    qed}
  then show ?thesis
    by blast
qed

text \<open>du Bois-Reymond test for non-negative sequences\<close>
theorem duboisreymond_test_real_nn:
  fixes a :: "nat \<Rightarrow> real"
  assumes "\<forall>n. a n \<ge> 0" 
  shows "summable a = (\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) 
    \<and> (\<forall>n. b n > 0) \<and> summable (\<lambda>n. a n * b n))"
proof (cases "infinite (nonzeros_set a)")
case True
  let ?a' = "dezero_seq a"
  {assume "summable a"
    then have "summable ?a'"
      using True summable_dezero
      by blast
    have "\<forall>n. ?a' n > 0"
      using dezero_seq_works_infinite assms dezero_seq_def linorder_le_less_linear 
        order_antisym_conv True
      by metis
    then obtain b' where b'_defn:"(\<forall>\<epsilon>. eventually (\<lambda>n. b' n > \<epsilon>) sequentially) \<and> (\<forall>n. b' n > 0) 
        \<and> summable (\<lambda>n. ?a' n * b' n)"
      using duboisreymond_test_real_pos \<open>summable ?a'\<close>
      by presburger
    then obtain b where b_defn:"b = padout_for_zeros b' a"
      using padout_for_zeros.simps
      by blast
    have "\<forall>n. b n > 0"
    proof -
      {fix n :: nat
        have "(padout_for_zeros b' a) n > 0"
        proof (induction n)
          case 0 
          then show ?case 
            using b'_defn 
            by auto
        next
          case (Suc m)
          then show ?case
            using b'_defn
            by simp
        qed}
      then show ?thesis
        using b_defn
        by blast
    qed
    have 1:"nonzeros_set a = nonzeros_set (\<lambda>n. a n * b n)"
    proof -
      have "\<forall>n. (a n * b n = 0) = (a n = 0)"
        using mult_eq_0_iff order_less_irrefl \<open>\<forall>n. b n > 0\<close>
        by metis
      then show ?thesis
        using nonzeros_set_def
        by presburger
    qed
    then have "(\<lambda>n. ?a' n * b' n) = dezero_seq (\<lambda>n. a n * b n)"
    proof -
      have "dezero_seq (\<lambda>n. a n * b n) 
          = (\<lambda>n. (\<lambda>n. a n * (padout_for_zeros b' a) n) (nth_seq n (nonzeros_set a)))"
        using dezero_seq_def b_defn 1
        by presburger
      then have 2:"dezero_seq (\<lambda>n. a n * b n) 
          = (\<lambda>n. a (nth_seq n (nonzeros_set a)) 
            * (padout_for_zeros b' a) (nth_seq n (nonzeros_set a)))"
        by blast
      then have 3:"(\<lambda>n. ?a' n * b' n) = (\<lambda>n. a (nth_seq n (nonzeros_set a)) * b' n)"
        using dezero_seq_def 
        by presburger
      then have "\<forall>n. b' n = (padout_for_zeros b' a) (nth_seq n (nonzeros_set a))"
        using seq_nth_inv True nth_seq_props(1) padout_for_zeros_works_1
        by presburger
      then show ?thesis 
        using 2 3 
        by auto
    qed
    then have "summable (\<lambda>n. a n * b n)"
      using summable_dezero True b'_defn 1
      by fastforce
    then have "(\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially)"
    proof -
      {fix \<epsilon> :: real
        obtain N where N_defn:"\<forall>n\<ge>N. b' n > \<epsilon>"
          using eventually_sequentially b'_defn
          by presburger
        then obtain N0 where N0_defn:"N0 \<in> nonzeros_set a \<and> N0 \<ge> nth_seq N (nonzeros_set a)"
          using True infinite_nat_iff_unbounded_le
          by metis
        then have "seq_nth N0 (nonzeros_set a) \<ge> N"
          using N_defn seq_nth_inv True antisym_conv2 less_or_eq_imp_le nth_seq_props(1) 
            seq_nth_works
          by metis
        then have "b N0 > \<epsilon>"
          using b_defn padout_for_zeros_works_1 N_defn N0_defn padout_for_zeros_works_2
          by presburger
        then have "\<forall>m. b (N0+m) \<in> b' ` {seq_nth N0 (nonzeros_set a)..}"
          using b_defn padout_for_zeros_works_2 N0_defn add.commute
          by metis
        then have "\<forall>n\<ge>N0. b n \<in> b' ` {seq_nth N0 (nonzeros_set a)..}"
          using N_defn le_Suc_ex
          by blast
        then have "\<forall>n\<ge>N0. b n > \<epsilon>"
          using N_defn \<open>seq_nth N0 (nonzeros_set a) \<ge> N\<close>
          by auto
        then have "\<exists>N. \<forall>n\<ge>N. b n > \<epsilon>"
          by blast}
      then show ?thesis
        using eventually_sequentially
        by blast
    qed
    then have "(\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) 
        \<and> (\<forall>n. b n > 0) \<and> summable (\<lambda>n. a n * b n))"
      using \<open>\<forall>n. b n > 0\<close> \<open>summable (\<lambda>n. a n * b n)\<close>
      by blast}
  then have oneway:"summable a \<Longrightarrow> (\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) \<and> (\<forall>n. b n > 0) 
      \<and> summable (\<lambda>n. a n * b n))"
    by blast
  {assume ass:"(\<exists>b. (\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) \<and> (\<forall>n. b n > 0) 
      \<and> summable (\<lambda>n. a n * b n))"
    have "summable a"
    proof (rule ccontr)
      assume "\<not>summable a"
      obtain b where b_defn:"(\<forall>\<epsilon>. eventually (\<lambda>n. b n > \<epsilon>) sequentially) 
        \<and> (\<forall>n. b n > 0) \<and> summable (\<lambda>n. a n * b n)"
        using ass 
        by blast
      then have "\<not>summable (\<lambda>n. a n * b n)"
      proof -
        have "eventually (\<lambda>n. b n > 1) sequentially"
          using b_defn 
          by blast
        then have "eventually (\<lambda>n. a n * b n \<ge> a n) sequentially"
          using assms eventually_elim2 mult_le_cancel_left1
          by (smt (verit, ccfv_threshold))
        then obtain N where "\<forall>n\<ge>N. a n * b n \<ge> a n" 
          using eventually_sequentially 
          by auto
        then have "\<not>summable (\<lambda>n. (\<lambda>n. a n * b n) (n+N))"
        proof -
          have "\<not>summable (\<lambda>n. a (n+N))"
            using \<open>\<not>summable a\<close> 
            by simp
          then show ?thesis
            using divergence_comparison_test assms
            by (smt (verit) \<open>\<forall>n\<ge>N. a n \<le> a n * b n\<close> le_add_same_cancel2 zero_le)
        qed
        then have "\<not>summable (\<lambda>n. (\<lambda>n. a n * b n) n)"
          using summable_def sums_iff_shift'
          by fast
        then show "\<not>summable (\<lambda>n. a n * b n)"
          by blast
      qed
      then show "False"
        using b_defn 
        by blast
    qed
    then have "summable a"
      by blast}
  then show ?thesis
    using oneway
    by argo
next
  case False
  then have "summable a"
    using nonzeros_set_def summable_finite by auto
  let ?b = "\<lambda>n::nat. real (n+1)"
  have "summable (\<lambda>n. a n * ?b n)"
    using nonzeros_set_def summable_finite False  mem_Collect_eq mult_0_right mult_cancel_left 
      of_nat_0 of_nat_mult
    by (metis (mono_tags, lifting))
  have "\<forall>n. ?b n > 0"
    by force
  then have "(\<forall>\<epsilon>. eventually (\<lambda>n. ?b n > \<epsilon>) sequentially)"
  proof -
    {fix \<epsilon> :: real
      obtain N :: nat where "N > \<epsilon>"
        using reals_Archimedean2 
        by blast
      then have "\<forall>n\<ge>N. ?b n > \<epsilon>"
        by linarith
      then have "\<exists>N. \<forall>n\<ge>N. ?b n > \<epsilon>" 
        by blast}
    then show ?thesis 
      using eventually_sequentially
      by blast
  qed
  then show ?thesis
    using \<open>\<forall>n. ?b n > 0\<close> \<open>summable a\<close> \<open>summable (\<lambda>n. a n * ?b n)\<close>
      \<open>\<forall>\<epsilon>. eventually (\<lambda>n. ?b n > \<epsilon>) sequentially\<close>
    by auto
qed

end