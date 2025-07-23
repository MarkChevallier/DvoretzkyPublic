(* Author: Mark Chevallier *)

theory Dvoretzky
  imports "HOL-Probability.Stopping_Time" "Real_Power.RealPower"
    "HOL-Probability.Probability"
    "List-Index.List_Index"

begin

instance real :: linordered_idom ..

notation norm ("\<parallel>_\<parallel>")

lemma real_norm_mult:
  fixes a b :: real
  assumes "a > 0"
  shows "norm (a * b) = a * (norm b)"
proof -
  have "norm (a * b) = \<bar>a * b\<bar>" by simp
  then have "norm (a * b) = a * \<bar>b\<bar>" 
    using assms
    by (simp add: abs_mult)
  then show ?thesis by (simp add: abs_mult)
qed

lemma abs_le_1_red:
  fixes a b :: real
  assumes "norm a \<le> 1"
  shows "norm (a * b) \<le> norm b"
proof -
  show ?thesis
    using assms dual_order.antisym le_cases mult_cancel_right1 mult_le_cancel_right1 norm_mult 
      zero_less_norm_iff
    by (metis (mono_tags) )
qed

lemma lim_conv:
  fixes f::"nat \<Rightarrow> real"
  assumes "lim f = L" and "convergent f"
  shows "f \<longlonglongrightarrow> L"
proof -
  have "lim f = (THE x. f \<longlonglongrightarrow> x)"
    by (simp add: lim_def)
  also have "\<dots> = L"
    using assms using calculation by auto
  then show "f \<longlonglongrightarrow> L"
    using assms by (simp add: convergent_LIMSEQ_iff)
qed

lemma LIMSEQ_max:
  fixes a b c :: "nat \<Rightarrow> real" and x :: real
  assumes "a \<longlonglongrightarrow> x" "b \<longlonglongrightarrow> x" "c = (\<lambda>n. max (a n) (b n))"
  shows "c \<longlonglongrightarrow> x"
proof -
  have 1:"\<And>n. c n = a n \<or> c n = b n"
    using assms(3) 
    by fastforce
  have "\<forall>\<epsilon>>0. eventually (\<lambda>n. norm (a n - x) < \<epsilon>) sequentially 
      \<and> eventually (\<lambda>n. norm (b n - x) < \<epsilon>) sequentially"
    using \<open>a \<longlonglongrightarrow> x\<close> \<open>b \<longlonglongrightarrow> x\<close>
    by (meson LIMSEQ_D eventually_sequentiallyI)
  then have "\<forall>\<epsilon>>0. eventually (\<lambda>n. norm (a n - x) < \<epsilon> 
      \<and> norm (b n - x) < \<epsilon> \<and> (c n = a n \<or> c n = b n)) sequentially"
    using eventually_conj 1
    by auto
  then have "\<forall>\<epsilon>>0. eventually (\<lambda>n. norm (c n - x) < \<epsilon>) sequentially"
    using assms(3) eventually_at_top_dense
    by (smt (verit, best))
  then show ?thesis
    using eventually_sequentially LIMSEQ_iff 
    by force
qed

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

subsection \<open>Divergence comparison test\<close>

lemma divergence_comparison_test:
  fixes a b :: "nat \<Rightarrow> real"
  assumes "\<forall>n. a n \<ge> 0" "\<not>summable a" "\<forall>n. b n \<ge> a n"
  shows "\<not>summable b"
proof -
  have "\<not>(\<forall>\<epsilon>>0. \<exists>N. \<forall>m\<ge>N. \<forall>n. \<bar>sum a {m..<n}\<bar> < \<epsilon>)"
    using summable_Cauchy assms(2) real_norm_def
    by metis
  then have "\<not>(\<forall>\<epsilon>>0. \<exists>N. \<forall>m\<ge>N. \<forall>n. sum a {m..<n} < \<epsilon>)"
    using assms(1) abs_of_nonneg sum_nonneg
    by metis
  then have "\<exists>\<epsilon>>0. \<forall>N. \<exists>m\<ge>N. \<exists>n. sum a {m..<n} \<ge> \<epsilon>"
    using linorder_le_less_linear
    by metis
  then obtain \<epsilon> where \<epsilon>_def:"\<epsilon>>0 \<and> (\<forall>N. \<exists>m\<ge>N. \<exists>n. sum a {m..<n} \<ge> \<epsilon>)"
    by blast
  {fix N :: nat
    obtain m where m_defn:"m\<ge>N \<and> (\<exists>n. sum a {m..<n} \<ge> \<epsilon>)"
      using \<epsilon>_def 
      by blast
    then obtain n where "sum a {m..<n} \<ge> \<epsilon>"
      by blast
    then have "sum b {m..<n} \<ge> \<epsilon>"
      using assms(3) sum.cong sum.infinite sum_strict_mono_ex1
      by (smt (verit))
    then have "\<exists>n. sum b {m..<n} \<ge> \<epsilon>"
      by blast
    then have "\<exists>m\<ge>N. \<exists>n. sum b {m..<n} \<ge> \<epsilon>"
      using m_defn 
      by blast}
  then have "\<forall>N. \<exists>m\<ge>N. \<exists>n. sum b {m..<n} \<ge> \<epsilon>"
    by blast
  then have "\<exists>\<epsilon>>0. \<forall>N. \<exists>m\<ge>N. \<exists>n. sum b {m..<n} \<ge> \<epsilon>"
    using \<epsilon>_def
    by blast
  then have "\<exists>\<epsilon>>0. \<forall>N. \<exists>m\<ge>N. \<exists>n. \<bar>sum b {m..<n}\<bar> \<ge> \<epsilon>"
    by (metis abs_le_D1 nle_le)
  then show ?thesis
    using summable_Cauchy real_norm_def
    by (smt (verit, del_insts))
qed

subsection \<open>du Bois-Reymond Test\<close>

lemma duboisreymond_test_real_pos:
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
lemma duboisreymond_test_real_nn:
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

subsection\<open>Preliminary lemmas for Dvoretzky\<close>
lemma Max_add_le_split:
  fixes f g :: "'a \<Rightarrow> real" and A :: "'a set"
  assumes "finite A" "A\<noteq>{}"
  shows "Max (\<Union>a\<in>A. {f a + g a}) \<le> Max (\<Union>a\<in>A. {f a}) + Max (\<Union>a\<in>A. {g a})"
proof -
  have 1:"finite (\<Union>a\<in>A. {f a + g a}) \<and> finite (\<Union>a\<in>A. {f a}) \<and> finite (\<Union>a\<in>A. {g a})
        \<and> (\<Union>a\<in>A. {f a + g a}) \<noteq> {} \<and> (\<Union>a\<in>A. {f a}) \<noteq> {} \<and> (\<Union>a\<in>A. {g a}) \<noteq> {}"
    using assms 
    by blast
  then show ?thesis
  proof -
    obtain a where a_defn:"a\<in>A \<and> f a + g a = Max (\<Union>a\<in>A. {f a + g a})"
      using 1 Max_in
      by (smt (z3) UN_iff empty_iff insert_iff)
    then have "f a \<le> Max (\<Union>a\<in>A. {f a}) \<and> g a \<le> Max (\<Union>a\<in>A. {g a})"
      using 1 Max_ge 
      by blast
    then show ?thesis using a_defn 
      by linarith
  qed
qed

lemma sum_summable_one_conv_imp_other_conv:
  fixes a b c :: "nat \<Rightarrow> 'b::real_normed_vector"
  assumes "summable a" "summable c" "c = (\<lambda>n. a n + b n)"
  shows "summable b"
proof -
  have 1:"\<And>n. b n = c n - a n"
    using assms(3)
    by simp
  have "summable (\<lambda>n. c n - a n)"
    using assms(1) assms(2) summable_diff
    by auto
  then show ?thesis 
    using 1 by presburger
qed

lemma summable_sum_bounded:
  fixes a :: "nat \<Rightarrow> 'b::banach"
  assumes "summable a"
  shows "\<exists>L. \<forall>n. \<parallel>sum a {0..n}\<parallel> \<le> L"
proof -
  have "convergent (\<lambda>n. sum a {..<n})"
    using assms summable_iff_convergent 
    by auto
  {fix P :: "nat set \<Rightarrow> bool" and N :: nat
    assume "\<forall>n. P {N..<n}"
    then have "\<forall>n. P {N..n}"
      using atLeastLessThanSuc_atLeastAtMost
      by metis}
  then have 1:"\<And>P::nat set \<Rightarrow> bool. \<And>N. (\<forall>n. P {N..<n}) \<longrightarrow> (\<forall>n. P {N..N+n})"
    by auto
  have 2:"\<forall>e>0. \<exists>N. \<forall>m\<ge>N. \<forall>n. \<parallel>sum a {m..<n}\<parallel> < e"
    using summable_Cauchy assms 
    by blast
  {fix e :: real
    assume "e>0"
    then obtain N where "\<forall>m\<ge>N. \<forall>n. \<parallel>sum a {m..<n}\<parallel> < e" 
      using 2 by blast
    then have "\<forall>n. \<parallel>sum a {N..<n}\<parallel> < e"
      by simp
    then have "\<forall>n. \<parallel>sum a {N..N+n}\<parallel> < e"
      using 1 [where ?N="N" and ?P="\<lambda>A. \<parallel>sum a A\<parallel> < e"] 
      by argo
    then have "\<forall>n. \<parallel>sum a {0..<N} + sum a {N..N+n}\<parallel> < (\<parallel>sum a {0..<N}\<parallel>) + e"
      by (simp add: norm_triangle_lt)
    then have "\<forall>n. \<parallel>sum a {0..N+n}\<parallel> < (\<parallel>sum a {0..<N}\<parallel>) + e"
      using le_add2 le_add_same_cancel1
      by (simp add: sum.atLeastLessThan_concat sum.last_plus add.left_commute)
    then have 3:"\<forall>n. \<parallel>sum a {0..N+n}\<parallel> \<le> sum (\<lambda>n. \<parallel>a n\<parallel>) {0..<N} + e"
      using real_norm_def sum_norm_le
      by (smt (verit, best))
    then have 4:"\<forall>n<N. \<parallel>sum a {0..n}\<parallel> \<le> sum (\<lambda>n. \<parallel>a n\<parallel>) {0..n} + e"
      using \<open>e>0\<close> real_norm_def sum_norm_le 
      by (smt (verit, best))
    have "\<forall>n<N. {0..<N} = {0..n}\<union>{Suc n..<N}"
      by fastforce
    then have "\<forall>n<N. sum (\<lambda>n. \<parallel>a n\<parallel>) {0..<N} = sum (\<lambda>n. \<parallel>a n\<parallel>) {0..n} + sum (\<lambda>n. \<parallel>a n\<parallel>) {Suc n..<N}"
      using bot_nat_0.extremum less_nat_zero_code less_or_eq_imp_le sum.atLeastLessThan_concat 
        sum.atLeast_Suc_lessThan sum.head_if
      by (smt (verit, best))
    then have "\<forall>n<N. sum (\<lambda>n. \<parallel>a n\<parallel>) {0..n} \<le> sum (\<lambda>n. \<parallel>a n\<parallel>) {0..<N}"
      using le_add_same_cancel1
      by (simp add: sum_nonneg)
    then have "\<forall>n<N. \<parallel>sum a {0..n}\<parallel> \<le> sum (\<lambda>n. \<parallel>a n\<parallel>) {0..<N} + e"
      using 4 
      by fastforce
    then have "\<forall>n. \<parallel>sum a {0..n}\<parallel> \<le> sum (\<lambda>n. \<parallel>a n\<parallel>) {0..<N} + e"
      using 3 le_Suc_ex less_eq_Suc_le not_less_eq_eq
      by metis
    then have "\<exists>M. \<forall>n. \<parallel>sum a {0..n}\<parallel> \<le> M"
      by blast}
  then show ?thesis
    using gt_ex
    by metis
qed

lemma summable_sum_bounded_from_N:
  fixes a :: "nat \<Rightarrow> 'b::banach" and N :: nat
  assumes "summable a"
  shows "\<exists>L. \<forall>n. \<parallel>sum a {N..N+n}\<parallel> \<le> L"
proof -
  have 1:"\<And>a. \<parallel>-a\<parallel> = \<parallel>a\<parallel>"
    by simp
  obtain L where L_defn:"\<forall>n. \<parallel>sum a {0..n}\<parallel> \<le> L"
    using summable_sum_bounded assms
    by fast
  then have 2:"L\<ge>0"
    using dual_order.trans norm_ge_zero 
    by blast
  {fix n :: nat
  have "{0..N+n} = {0..<N}\<union>{N..N+n} \<and> finite {0..<N} \<and> finite {N..N+n} \<and> {0..<N}\<inter>{N..N+n} = {}"
    by fastforce
  then have "\<parallel>sum a {N..N+n}\<parallel> = \<parallel>sum a {0..N+n} - sum a {0..<N}\<parallel>"
    by (simp add: sum.union_disjoint)
  then have "\<parallel>sum a {N..N+n}\<parallel> \<le> (\<parallel>sum a {0..N+n}\<parallel>) + (\<parallel>-(sum a {0..<N})\<parallel>)"
    using norm_triangle_ineq diff_conv_add_uminus
    by metis
  then have "\<parallel>sum a {N..N+n}\<parallel> \<le> (\<parallel>sum a {0..N+n}\<parallel>) + (\<parallel>sum a {0..<N}\<parallel>)"
    using 1 
    by metis
  then have 3:"\<parallel>sum a {N..N+n}\<parallel> \<le> L + (\<parallel>sum a {0..<N}\<parallel>)"
    using order.trans L_defn
    by (smt (verit, del_insts))
  then have "\<parallel>sum a {N..N+n}\<parallel> \<le> L + L"
  proof (cases "N=0")
    case True
    then have "\<parallel>sum a {0..<N}\<parallel> = 0"
      by auto
    then show ?thesis
      using 2 3
      by linarith
  next
    case False
    then obtain m where "m = N-1 \<and> N = (Suc m)"
      by fastforce
    then have "\<parallel>sum a {0..<N}\<parallel> = \<parallel>sum a {0..<Suc m}\<parallel>"
      by metis
    then have "\<parallel>sum a {0..<N}\<parallel> = \<parallel>sum a {0..m}\<parallel>"
      using atLeastLessThanSuc_atLeastAtMost 
      by presburger
    then show ?thesis
      using L_defn 3
      by (smt (verit, del_insts))
  qed}
  then show ?thesis 
    by blast
qed
   
lemma telescoping_sum:
  fixes a :: "nat \<Rightarrow> 'q::real_normed_vector" and m n :: nat
  shows "sum (\<lambda>m. a m - a (Suc m)) {m..m+n} = a m - a (Suc (m+n))"
proof (induction n)
  case 0
  then have "sum (\<lambda>n. (a n - a (Suc n))) {m..m} = (\<lambda>n. a n - a (Suc n)) m"
    by simp
  then show ?case
    by auto
next
  case (Suc n)
  have "sum (\<lambda>n. (a n - a (Suc n))) {m..m+Suc n} = sum (\<lambda>n. (a n - a (Suc n))) {m..m+n}
       + sum (\<lambda>n. (a n - a (Suc n))) {Suc (m+n)}"
    by auto
  then have "sum (\<lambda>n. (a n - a (Suc n))) {m..m+Suc n} = a m - a (Suc (m+n))
       + sum (\<lambda>n. (a n - a (Suc n))) {Suc (m+n)}"
    using Suc.IH 
    by presburger
  then have "sum (\<lambda>n. (a n - a (Suc n))) {m..m+Suc n} = a m - a (Suc (m+n))
       + a (Suc (m+n)) - a (Suc (Suc (m+n)))"
    by auto
  then show ?case
    by auto
qed

lemma prod_div_seq:
  fixes g :: "nat \<Rightarrow> 'b::linordered_field" and n m :: nat
  assumes "\<And>n. g n > 0"
  shows "(\<Prod>i\<in>{0..m+n}. g i) / (\<Prod>i\<in>{0..m}. g i) = (\<Prod>i\<in>{m+1..(n+m)}. g i)"
proof (induction m)
  case 0
  have "(\<Prod>i\<in>{0..n+0}. g i) = (\<Prod>i\<in>{0..n}. g i)" 
    by simp
  have "(\<Prod>i\<in>{0..0}. g i) = g 0" 
    by simp
  have "g 0 > 0" 
    using assms 
    by blast
  have "(\<Prod>i\<in>{0..n}. g i) / (g 0) = (\<Prod>i\<in>{1..n}. g i)"
  proof (induction n)
    case 0
    have "(\<Prod>i\<in>{0..0}. g i) = g 0" 
      by simp
    then have 1:"(\<Prod>i\<in>{0..0}. g i) / (g 0) = 1"
      using \<open>g 0>0\<close> by force
    have "(\<Prod>i\<in>{1..0}. g i) = 1" 
      by auto
    then show ?case  
      using 1 
      by presburger
  next
    case (Suc n)
    have "prod g {0..Suc n} = (prod g {0..n}) * g (Suc n)"
      by fastforce
    then show ?case
      using \<open>g 0>0\<close> \<open>prod g {0..n} / g 0 = prod g {1..n}\<close>
        not_add_less1 plus_1_eq_Suc prod.cl_ivl_Suc times_divide_eq_left
      by metis
  qed
  then show ?case 
    using \<open>(\<Prod>i\<in>{0..n+0}. g i) = (\<Prod>i\<in>{0..n}. g i)\<close>
    by (simp add: assms(1))
next
  case (Suc m)
  assume indhyp:"(\<Prod>i\<in>{0..m+n}. g i) / (\<Prod>i\<in>{0..m}. g i) = prod g {m+1..n+m}"
  have f_pos:"\<And>n. (\<Prod>i\<in>{0..n}. g i) > 0" 
    using assms prod_pos
    by metis
  have prodg:"prod g {Suc m..n+Suc m} = g (Suc m) * (prod g {Suc m+1..n+Suc m})"
    by (simp add: prod.atLeast_Suc_atMost)
  then have "(\<Prod>i\<in>{0..m+n}. g i) = (\<Prod>i\<in>{0..m}. g i) * prod g {m+1..n+m}"
    using indhyp mult.commute mult_eq_0_iff nonzero_mult_div_cancel_right not_real_square_gt_zero 
      times_divide_eq_left f_pos bot_nat_0.extremum prod.ub_add_nat
    by (smt (verit, best))
  then have "(\<Prod>i\<in>{0..n+Suc m}. g i) = (\<Prod>i\<in>{0..m}. g i) * prod g {m+1..n+m} * g (n+Suc m)"
    by (simp add: add.commute)
  then have "(\<Prod>i\<in>{0..n+Suc m}. g i) = (\<Prod>i\<in>{0..m}. g i) * g (Suc m) * prod g {Suc m+1..n+Suc m}"
    using f_pos indhyp prodg 
    by force
  then have "(\<Prod>i\<in>{0..n+Suc m}. g i) = (\<Prod>i\<in>{0..Suc m}. g i) * prod g {Suc m+1..n+Suc m}"
    using assms 
    by force
  then show ?case 
    using f_pos divide_divide_eq_left eq_divide_eq_1 not_real_square_gt_zero
      add.commute nonzero_mult_div_cancel_left not_square_less_zero
    by metis 
qed

lemma mult_le_abs:
  fixes a b c :: "'b::linordered_idom"
  assumes "0 \<le> b" "b \<le> c"
  shows "\<bar>a * b\<bar> \<le> \<bar>a * c\<bar>"
  using assms abs_eq_iff' abs_mult_pos dual_order.trans mult.commute mult_right_mono
  by (smt (verit))

lemma different_sgn_abs_add:
  fixes a b :: "'b::linordered_idom"
  assumes "sgn b \<noteq> sgn a"
  shows "\<bar>a + b\<bar> = \<bar>\<bar>a\<bar> - \<bar>b\<bar>\<bar>"
proof -
  have 1:"a + b = sgn a * \<bar>a\<bar> + sgn b * \<bar>b\<bar>"
    using sgn_mult_abs
    by (simp add: sgn_mult_abs)
  then show ?thesis
  proof (cases "sgn a = 0 \<or> sgn b = 0")
    case True
    then show ?thesis
      using abs_abs abs_eq_0_iff abs_minus diff_conv_add_uminus sgn_eq_0_iff 
        verit_minus_simplify(3) add_cancel_right_left add_cancel_right_right sgn_eq_0_iff
      by metis
  next
    case False
    then have "sgn a = -1 * sgn b"
      using assms mult_minus1 sgn_not_eq_imp
      by metis
    then have "a + b = sgn a * (\<bar>a\<bar> - \<bar>b\<bar>)"
      using assms 1
      by algebra
    then show ?thesis
      by (auto simp add: abs_mult)
  qed
qed

lemma summation_by_parts_g0:
  fixes f g F :: "nat \<Rightarrow> 'b::linordered_idom" and m n :: nat
  assumes "m>0" and F_defn:"F = (\<lambda>k. sum f {..k})"
  shows "sum (\<lambda>k. f k * g k) {m..m+Suc n} 
    = F (m+Suc n) * g (m+Suc n) - F (m-1) * g m + (sum (\<lambda>k. F k * (g k - g (Suc k))) {m..m+n})"
proof -
  have 1:"\<forall>k>0. (\<lambda>k. (F k - F (k-1)) * g k) = (\<lambda>k. F k * g k - F (k-1) * g k)"
    using left_diff_distrib
    by blast
  have "\<And>G. sum G {m..m+Suc n} = sum (\<lambda>n. G (Suc n)) {m-1..m+n}"
    using Suc_diff_1 add_Suc_right assms(1) sum.shift_bounds_cl_Suc_ivl
    by metis
  then have 2:"sum (\<lambda>k. F (k-1) * g k) {m..m+Suc n} 
    = sum (\<lambda>n. (\<lambda>k. F (k-1) * g k) (Suc n)) {m-1..m+n}"
    by blast
  have "(\<lambda>n. (\<lambda>k. F (k-1) * g k) (Suc n)) = (\<lambda>k. F k * g (Suc k))"
    by simp
  then have 3:"sum (\<lambda>k. F (k-1) * g k) {m..m+Suc n} = sum (\<lambda>k. F k * g (Suc k)) {m-1..m+n}"
    using 2
    by presburger
  have "\<forall>k. F (Suc k) - F k =  f (Suc k)"
    using F_defn
    by simp
  then have "\<forall>k>0. f k = F k - F (k-1)"
    using Suc_pred'
    by metis
  then have "sum (\<lambda>k. f k * g k) {m..m+Suc n} = sum (\<lambda>k. (F k - F (k-1)) * g k) {m..m+Suc n}"
    using \<open>m>0\<close>
    by simp
  then have "sum (\<lambda>k. f k * g k) {m..m+Suc n} = sum (\<lambda>k. F k * g k - F (k-1) * g k) {m..m+Suc n}"
    using 1 \<open>m>0\<close>
    by (smt (verit))
  then have "sum (\<lambda>k. f k * g k) {m..m+Suc n} 
      = sum (\<lambda>k. F k * g k) {m..m+Suc n} - sum (\<lambda>k. F (k-1) * g k) {m..m+Suc n}"
    by (simp add: sum_subtractf)
  then have 4:"sum (\<lambda>k. f k * g k) {m..m+Suc n} 
      = sum (\<lambda>k. F k * g k) {m..m+Suc n} - sum (\<lambda>k. F k * g (Suc k)) {m-1..m+n}"
    using 3
    by presburger
  have "sum (\<lambda>k. f k * g k) {m..m+Suc n} = F (m+Suc n) * g (m+Suc n) + sum (\<lambda>k. F k * g k) {m..m+n} 
      - (sum (\<lambda>k. F k * g (Suc k)) {m..m+n} + F (m-1) * g m)"
  proof -
    have "{m..m+Suc n} = {m..m+n}\<union>{m+Suc n} \<and> {m-1..m+n} = {m-1}\<union>{m..m+n}"
      by fastforce
    then have "sum (\<lambda>k. f k * g k) {m..m+Suc n} 
      = sum (\<lambda>k. F k * g k) ({m..m+n}\<union>{m+Suc n}) - sum (\<lambda>k. F k * g (Suc k)) ({m-1}\<union>{m..m+n})"
      using 4 
      by presburger
    then show ?thesis
      using \<open>m>0\<close> 
      by simp
  qed
  then have 5:"sum (\<lambda>k. f k * g k) {m..m+Suc n} = (F (m+Suc n) * g (m+Suc n)) - (F (m-1) * g m) 
      + sum (\<lambda>k. F k * g k - (F k * g (Suc k))) {m..m+n}"
    by (simp add: sum_subtractf)
  then show ?thesis
    by (simp add: 5 right_diff_distrib)
qed

lemma summation_by_parts_0:
  fixes f g F :: "nat \<Rightarrow> 'b::linordered_idom" and n :: nat
  assumes F_defn:"F = (\<lambda>k. sum f {..k})"
  shows "sum (\<lambda>k. f k * g k) {0..Suc n} 
    = F (Suc n) * g (Suc n) 
      + (\<Sum>k = 0..n. F k * (g k - g (Suc k)))"
proof (cases "n>0")
  case False
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = sum (\<lambda>k. f k * g k) {0..1}"
    by auto
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} 
    = sum (\<lambda>k. f k * g k) {1..1} + sum (\<lambda>k. f k * g k) {0..0}"
    by simp
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = f 1 * g 1 + f 0 * g 0"
    by simp
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = f 1 * g 1 + f 0 * g 0 + f 0 * g 1 - f 0 * g 1"
    by linarith
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = (f 0 + f 1) * g 1 + f 0 * (g 0 - g 1)"
    by algebra
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = F 1 * g 1 + F 0 * (g 0 - g 1)"
    using F_defn
    by auto
  then show ?thesis
    using False 
    by simp
next
  case True
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = f 0 * g 0 + sum (\<lambda>k. f k * g k) {1..1+Suc (n-1)}"
    using One_nat_def Suc_pred plus_1_eq_Suc sum.atLeast0_atMost_Suc sum.shift_bounds_cl_Suc_ivl 
      sum_Suc_reindex  atMost_atLeast0 sum.atMost_Suc_shift
    by (smt (verit))
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = f 0 * g 0 
      + F (1 + Suc (n-1)) * g (1 + Suc (n-1)) - F (1-1) * g 1 
      + (\<Sum>k = 1..1 + (n-1). F k * (g k - g (Suc k)))"
    using F_defn summation_by_parts_g0 [where ?m="1" and ?F="F" and ?f="f" and ?g="g" and ?n="n-1"]
    by linarith
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = f 0 * g 0 
      + F (1 + Suc (n-1)) * g (1 + Suc (n-1)) - F 0 * g 1 
      + (\<Sum>k = 1..1 + (n-1). F k * (g k - g (Suc k)))"
    by auto
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = F 0 * g 0 
      + F (1 + Suc (n-1)) * g (1 + Suc (n-1)) - F 0 * g 1 
      + (\<Sum>k = 1..1 + (n-1). F k * (g k - g (Suc k)))"
    using F_defn
    by fastforce
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = F (1 + Suc (n-1)) * g (1 + Suc (n-1)) 
      + F 0 * (g 0 - g 1) + (\<Sum>k = 1..1 + (n-1). F k * (g k - g (Suc k)))"
    by (simp add: right_diff_distrib')
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = F (1 + Suc (n-1)) * g (1 + Suc (n-1)) 
      + (\<Sum>k = 0..0. F k * (g k - g (Suc k))) + (\<Sum>k = 1..1 + (n-1). F k * (g k - g (Suc k)))"
    by auto
  then have "sum (\<lambda>k. f k * g k) {0..Suc n} = F (1 + Suc (n-1)) * g (1 + Suc (n-1)) 
      + (\<Sum>k = 0..1 + (n-1). F k * (g k - g (Suc k)))"
    using One_nat_def add_Suc_shift atMost_atLeast0 sum_up_index_split 
      atMost_atLeast0 sum.atMost_Suc_shift
    by (smt (z3) add.assoc)
  then show "sum (\<lambda>k. f k * g k) {0..Suc n} = F (Suc n) * g (Suc n) 
      + (\<Sum>k = 0..n. F k * (g k - g (Suc k)))"
    using True
    by fastforce
qed

subsection\<open>Summation by parts\<close>
lemma summation_by_parts:
  fixes f g F :: "nat \<Rightarrow> 'b::linordered_idom" and m n :: nat
  assumes F_defn:"F = (\<lambda>k. sum f {..k})"
  shows "sum (\<lambda>k. f k * g k) {m..m+Suc n} 
    = F (m+Suc n) * g (m+Suc n) - (if m=0 then 0 else 1) * (F (m-1) * g m) 
      + (sum (\<lambda>k. F k * (g k - g (Suc k))) {m..m+n})"
proof (cases "m>0")
  case False
  then show ?thesis using summation_by_parts_0 F_defn by fastforce
next
  case True
  then show ?thesis 
    using summation_by_parts_g0 [where ?m="m" and ?f="f" and ?F="F"] F_defn
    by fastforce
qed

lemma summation_by_parts_real:
  fixes f g F :: "nat \<Rightarrow> real" and m n :: nat
  assumes F_defn:"F = (\<lambda>k. sum f {..k})"
  shows "sum (\<lambda>k. f k * g k) {m..m+Suc n} 
    = F (m+Suc n) * g (m+Suc n) - sgn m * (F (m-1) * g m) 
      + (sum (\<lambda>k. F k * (g k - g (Suc k))) {m..m+n})"
proof -
  have "sum (\<lambda>k. f k * g k) {m..m+Suc n} 
    = F (m+Suc n) * g (m+Suc n) - (if m = 0 then 0 else 1) * (F (m-1) * g m) 
      + (sum (\<lambda>k. F k * (g k - g (Suc k))) {m..m+n})"
    using summation_by_parts F_defn by blast
  then show ?thesis by simp
qed

subsection\<open>Dirichlet test\<close>
lemma dirichlet_test:
  fixes a b :: "nat \<Rightarrow> real"
  assumes a_mono_d:"antimono a" and a_lim:"a \<longlonglongrightarrow> 0"
    and b_sum_bounded:"\<exists>M. \<forall>n. \<bar>sum b {0..n}\<bar> \<le> M"
  shows "summable (\<lambda>n. a n * b n)"
proof -
  obtain M where M_defn:"\<forall>n. \<bar>sum b {0..n}\<bar> \<le> M"
    using b_sum_bounded 
    by blast
  have 0:"\<And>n. M * a 1 - M * a (2+n) = M * (a 1 - a (2+n))"
    by algebra
  have 00:"\<And>n. M * sum (\<lambda>m. (a m - a (Suc m))) {1..1+n} = sum (\<lambda>m. M * (a m - a (Suc m))) {1..1+n}"
    using sum_distrib_left 
    by blast
  have "\<And>n. a n \<ge> 0"
    using a_mono_d a_lim
    by (simp add: decseq_ge)
  then have "\<And>n. a n - a (Suc n) \<ge> 0"
    using a_mono_d decseq_Suc_iff 
    by auto
  then have "\<And>n m. n \<ge> m \<Longrightarrow> a m - a n \<ge> 0"
    using a_mono_d
    by (simp add: decseqD)
  let ?S = "\<lambda>n. b n * a n"
  let ?B = "\<lambda>n. sum b {0..n}"
  have 1:"\<And>n. sum ?S {0..Suc n} 
    = (?B (Suc n) * a (Suc n)) + sum (\<lambda>m. ?B m * (a m - a (Suc m))) {0..n}"
    using summation_by_parts [where ?m="0" and ?f="b" and ?g="a" and ?F="?B"]
    by (simp add: atMost_atLeast0)
  have 2:"\<And>n. ?B (Suc n) * a (Suc n) \<le> M * a (Suc n)
    \<and> ?B (Suc n) * a (Suc n) \<ge> -M * a (Suc n)"
    using b_sum_bounded \<open>\<And>n. a n \<ge> 0\<close> abs_le_D1 mult.commute 
      ordered_comm_semiring_class.comm_mult_left_mono M_defn
      abs_le_iff minus_le_iff
    by metis
  have "(\<lambda>n. a (Suc n)) \<longlonglongrightarrow> 0"
    using a_lim filterlim_Suc filterlim_compose plus_1_eq_Suc
    by metis
  then have "(\<lambda>n. M * a (Suc n)) \<longlonglongrightarrow> 0 \<and> (\<lambda>n. -M * a (Suc n)) \<longlonglongrightarrow> 0"
    using tendsto_mult_right_zero
    by blast
  then have 3:"(\<lambda>n. ?B (Suc n) * a (Suc n)) \<longlonglongrightarrow> 0"
    using 2 tendsto_sandwich [where ?f="(\<lambda>n. -M * a (Suc n))" and ?h="(\<lambda>n. M * a (Suc n))"]
    by simp
  have 4:"\<And>n. \<parallel>?B n * (a n - a (Suc n))\<parallel> \<le> M * (a n - a (Suc n))"
    using \<open>\<And>n. 0 \<le> a n - a (Suc n)\<close> abs_mult abs_of_nonneg b_sum_bounded mult.commute 
      ordered_comm_semiring_class.comm_mult_left_mono real_norm_def M_defn
    by metis
  then have "summable (\<lambda>m. M * (a m - a (Suc m)))"
    using a_lim telescope_summable' by auto
  then have "summable (\<lambda>m. ?B m * (a m - a (Suc m)))"
    using 4 summable_comparison_test
    by (metis (mono_tags, lifting))
  then have "\<exists>L. (\<lambda>m. ?B m * (a m - a (Suc m))) sums L"
    by blast
  then obtain L where L_defn:"(\<lambda>m. ?B m * (a m - a (Suc m))) sums L"
    by blast
  then have "(\<lambda>n. sum (\<lambda>m. ?B m * (a m - a (Suc m))) {0..n}) \<longlonglongrightarrow> L"
    using sums_def' 
    by blast
  then have "(\<lambda>n. (?B (Suc n) * a (Suc n)) + sum (\<lambda>m. ?B m * (a m - a (Suc m))) {0..n}) \<longlonglongrightarrow> 0 + L"
    using 3 tendsto_add 
    by blast
  then have "(\<lambda>n. sum ?S {0..Suc n}) \<longlonglongrightarrow> L"
    using 1 
    by fastforce
  then have "(\<lambda>n. sum ?S {0..n}) \<longlonglongrightarrow> L"
    using LIMSEQ_imp_Suc
    by fast
  then have "?S sums L"
    using sums_def' 
    by blast
  then show ?thesis
    using mult.commute summable_def sums_cong
    by (metis (no_types, lifting))
qed

subsection\<open>Preliminary lemmas for Dvoretzky\<close>

lemma convergent_prod_b:
  fixes b :: "nat \<Rightarrow> real"
  assumes "summable b" "\<forall>n. b n \<ge> 0"
  shows "convergent_prod (\<lambda>n. 1 + b n)"
proof -
  let ?B = "\<lambda>n. (\<Prod>i\<in>{0..n}. 1 + b i)"
  have "\<And>n. 1 \<le> 1 + b n"
    using assms(2)
    by fastforce
  have "(\<lambda>n. b n) \<longlonglongrightarrow> 0"
    using \<open>summable b\<close> summable_LIMSEQ_zero
    by blast
  then have "(\<lambda>n. 1 + b n) \<longlonglongrightarrow> 1"
    using add.right_neutral tendsto_add_const_iff
    by metis
  have Bnbnd:"\<forall>n. ?B n \<le> exp (sum (\<lambda>m. b m) {0..n})"
    using prod_le_exp_sum assms
    by metis
  then have "\<exists>B1. (\<lambda>n. b n) sums B1"
    using \<open>summable b\<close>
    by auto
  then have "\<exists>B1. (\<lambda>n. (sum (\<lambda>m. b m) {0..n})) \<longlonglongrightarrow> B1"
    by (simp add: sums_def')
  then have exptt:"\<exists>B1. (\<lambda>n. exp (sum (\<lambda>m. b m) {0..n})) \<longlonglongrightarrow> B1"
    using tendsto_exp 
    by blast
  then have "\<forall>n.  (sum (\<lambda>m. b m) {..Suc n}) \<ge> (sum (\<lambda>m. b m) {..n})"
    using assms(2) 
    by simp
  then have "incseq (\<lambda>n. (sum (\<lambda>m. b m) {0..n}))"
    by (simp add: incseq_Suc_iff)
  then have "incseq (\<lambda>n. exp (sum (\<lambda>m. b m) {0..n}))"
    using exp_le_cancel_iff incseq_def
    by metis
  then have "\<exists>B1. \<forall>n. exp (sum (\<lambda>m. b m) {0..n}) \<le> B1"
    using exptt incseq_le 
    by blast
  then have "\<exists>B1. \<forall>n. ?B n \<le> B1"
    using Bnbnd 
    by (smt (verit))
  then show ?thesis
    using bounded_imp_convergent_prod \<open>\<And>n. 1 \<le> 1 + b n\<close> atMost_atLeast0 
    by presburger
qed

lemma B_props_1:
  fixes b B :: "nat \<Rightarrow> real"
  assumes "\<forall>n. b n \<ge> 0" "summable b" "B = (\<lambda>n. (\<Prod>i\<in>{0..n}. 1 + b i))"
  shows "\<And>n. B n > 0" "\<And>n. B n \<ge> 1" "incseq B" "decseq (\<lambda>n. 1/(B n))"
    "\<And>n m. B (m+n)/B m = (\<Prod>i\<in>{m+1..n+m}. (1 + (b i)))" "convergent B"
    "\<exists>L\<ge>1. B \<longlonglongrightarrow> L" "\<exists>L>0. L\<le>1 \<and> (\<lambda>n. 1 / (B n)) \<longlonglongrightarrow> L"
proof -
  have seq:"\<And>n::nat. {..n} = {0..n}"
      by auto
  {fix n :: nat
    have "B n \<ge> 1"
    proof (induction n)
      case 0 
      then show ?case using assms(1,3) by auto
    next
      case (Suc n)
      then show ?case using assms(1,3) prod_ge_1
        by (smt (verit, best))
    qed}
  then show "\<And>n. B n \<ge> 1" by blast
  then show "\<And>n. B n > 0"
    by (smt (verit, best))
  {fix n :: nat
    have "\<And>m. B m \<le> B (m+n)"
    proof (induction n)
      case 0
      then show ?case by simp
    next
      case (Suc n)
      have "\<And>m. B (m+Suc n) = B (m+n) * (1 + b (m+Suc n))" using assms(3) by auto
      then have "\<And>m. B (m+Suc n) \<ge> B (m+n)" using \<open>\<And>n. B n > 0\<close>
        by (simp add: assms(1))
      then show ?case using Suc.IH order.trans 
        by blast
    qed}
  then show "incseq B" 
    unfolding incseq_def
    using le_Suc_ex by blast
  then show "decseq (\<lambda>n. 1/(B n))"
    using \<open>\<And>n. B n \<ge> 1\<close> decseq_def frac_le incseq_def order_refl zero_le_one
    by (smt (verit, del_insts))
  then show "\<And>n m. B (m+n)/B m = (\<Prod>i\<in>{m+1..n+m}. (1 + (b i)))" 
    using add_pos_nonneg assms(1,3) prod_div_seq zero_less_one
    by metis
  have "convergent_prod (\<lambda>n. 1 + b n)"
    using convergent_prod_b assms 
    by blast
  then have conv1:"convergent (\<lambda>n. prod (\<lambda>m. 1 + b m) {..n::nat}) 
    \<and> ((\<lambda>n. \<Prod>i\<le>n. (\<lambda>m. 1 + b m) i) \<longlonglongrightarrow> 0  \<longleftrightarrow>  (\<exists>i. (\<lambda>m. 1 + b m) i = 0))"
    using convergent_prod_imp_convergent 
    by auto
  then have conv11:"\<not>((\<lambda>n. \<Prod>i\<le>n. (\<lambda>m. 1 + b m) i) \<longlonglongrightarrow> 0)"
  proof -
    have "\<not>(\<exists>i. (\<lambda>m. 1 + b m) i = 0)"
      using assms(1)
      by (smt (verit, ccfv_SIG))
    then show ?thesis
      using conv1
      by blast
  qed
  then show "convergent B" 
    using conv1 assms(3) seq
    by simp
  then show "\<exists>L\<ge>1. B \<longlonglongrightarrow> L" 
    using assms Lim_bounded2 \<open>\<And>n. 1 \<le> B n\<close> convergentD
    by metis
  then show "\<exists>L>0. L\<le>1 \<and> (\<lambda>n. 1 / (B n)) \<longlonglongrightarrow> L"
    using tendsto_inverse_real add_less_same_cancel1 add_mono_thms_linordered_field(3) 
      divide_le_eq_1_neg divide_le_eq_1_pos linorder_neqE_linordered_idom not_one_le_zero 
      zero_le_one zero_less_divide_1_iff
    by metis
qed

lemma B_props:
  fixes b :: "nat \<Rightarrow> real"
  defines "B \<equiv> (\<lambda>n. (\<Prod>i\<in>{0..n}. 1 + b i))"
  assumes "\<forall>n. b n \<ge> 0" "summable b" 
  shows "\<And>n. B n > 0" 
    and "\<And>n. B n \<ge> 1" 
    and "incseq B" 
    and "decseq (\<lambda>n. 1/(B n))"
    and "\<And>n m. B (m+n)/B m = (\<Prod>i\<in>{m+1..n+m}. (1 + (b i)))" 
    and "convergent B"
    and "\<exists>L\<ge>1. B \<longlonglongrightarrow> L" 
    and "\<exists>L>0. L\<le>1 \<and> (\<lambda>n. 1 / (B n)) \<longlonglongrightarrow> L"
proof -
  show "\<And>n. B n > 0" using B_props_1 assms by blast
  show "\<And>n. B n \<ge> 1" using B_props_1 assms by blast
  show "incseq B" using B_props_1 assms by blast
  show "decseq (\<lambda>n. 1/(B n))" using B_props_1 assms by meson
  show "\<And>n m. B (m+n)/B m = (\<Prod>i\<in>{m+1..n+m}. (1 + (b i)))" using B_props_1(5) assms by blast
  show "convergent B" using B_props_1 assms by meson
  show "\<exists>L\<ge>1. B \<longlonglongrightarrow> L" using B_props_1 assms by metis
  show "\<exists>L>0. L\<le>1 \<and> (\<lambda>n. 1 / (B n)) \<longlonglongrightarrow> L" using B_props_1 assms by metis
qed

lemma prep_for_prep_Dvoretzky_A:
  fixes a b c \<delta> \<xi> B :: "nat \<Rightarrow> real"
  assumes "\<forall>n. a n \<ge> 0" "\<forall>n. b n \<ge> 0" "\<forall>n. c n \<ge> 0" "\<forall>n. \<xi> n \<ge> 0"
        "a \<longlonglongrightarrow> 0" "summable b" "\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. c i) > \<epsilon>" "summable \<delta>"
        "\<exists>N. \<forall>n>N. \<xi> (Suc n) \<le> max (a n) (((1 + (b n)) * (\<xi> n)) + (\<delta> n) - (c n))"
        "B = (\<lambda>n. (\<Prod>i\<in>{0..n}. 1 + b i))"
  shows "\<exists>M. \<forall>N\<ge>M. \<forall>n\<ge>N. \<xi> (Suc n) \<le> max (((B n / B (N-1)) * \<xi> N) 
      + (B n * (\<Sum>j=N..n. (\<delta> j - c j) / B j)))
    (Max (\<Union>k\<in>{N..n}. {((B n / B k) * a k) + (B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / B j))}))"
proof -
  obtain N0 where N0:"\<forall>n>N0. \<xi> (Suc n) \<le> max (a n) (((1 + (b n)) * (\<xi> n)) + (\<delta> n) - (c n))"
    using assms(9) 
    by blast
  {fix N1 :: nat
    assume N1:"N1>N0"  
    then have N12:"\<forall>n\<ge>N1. \<xi> (Suc n) \<le> max (a n) (((1 + (b n)) * (\<xi> n)) + (\<delta> n) - (c n))"
      using N0 
      by auto
    then have N1_defn:"\<xi> (Suc N1) \<le> max (a N1) (((1 + (b N1)) * (\<xi> N1)) + (\<delta> N1) - (c N1))"
      by blast
    have "N1>0" using N1 by simp
    have 000:"(\<Sum>j=N1+1..N1. (\<delta> j - c j) / B j) = 0"
      by simp
    have 002:"\<And>n. B n > 0"
      using assms(2,6,10) B_props(1) 
      by blast
    {fix n :: nat
      have "\<xi> (Suc (N1+n)) \<le> max (((B (N1+n) / B (N1-1)) * \<xi> (N1)) + 
        (B (N1+n) * (\<Sum>j=N1..(N1+n). (\<delta> j - c j) / B j)))
        (Max (\<Union>k\<in>{N1..(N1+n)}. {((B (N1+n) / B k) * a k) 
        + (B (N1+n) * (\<Sum>j=k+1..(N1+n). (\<delta> j - c j) / B j))}))"
    proof (induction n)
      case 0
      then have 00:"\<xi> (Suc (N1)) \<le> max (a (N1)) (((1 + (b (N1))) * (\<xi> (N1))) + (\<delta> (N1)) - (c (N1)))"
        using assms N1_defn
        by force
      have "B (N1) / B (N1-1) = (\<Prod>i\<in>{N1..N1}. (1 + (b i)))"
        using assms(2,6,9,10) B_props(5) [where ?b="b" and ?m="N1-1" and ?n="1"] \<open>N1>0\<close>
        by fastforce
      then have "B (N1) / B (N1-1) = (1 + (b N1))"
        by auto
      then have 01:"\<xi> (Suc (N1)) 
        \<le> max (a (N1)) (((B (N1) / B (N1-1)) * (\<xi> (N1))) + (\<delta> (N1)) - (c (N1)))"
        using 00 
        by presburger
      have "(\<Sum>j=N1..N1. (\<delta> j - c j) / B j) = (\<delta> N1 - c N1) / B N1"
        by force
      then have "B N1 * (\<Sum>j=N1..N1. (\<delta> j - c j) / B j) = (\<delta> N1 - c N1)"
        using assms(2,6,10) B_props(1) divide_cancel_right nonzero_mult_div_cancel_left 
           \<open>B N1 / B (N1 - 1) = 1 + b N1\<close> divide_eq_0_iff
        by (smt (verit, best))
      then have 02:"\<xi> (Suc (N1)) 
        \<le> max (a (N1)) (((B (N1) / B (N1-1)) * (\<xi>(N1))) + (B N1 * (\<Sum>j=N1..N1. (\<delta> j - c j) / B j)))"
        using 01 
        by linarith
      have "(\<Union>k\<in>{N1..N1}. {((B N1 / B k) * a k) + (B N1 * (\<Sum>j=k+1..N1. (\<delta> j - c j) / B j))})
        = {((B N1 / B N1) * a N1) + (B N1 * (\<Sum>j=N1+1..N1. (\<delta> j - c j) / B j))}"
        by auto
      then have "(\<Union>k\<in>{N1..N1}. {((B N1 / B k) * a k) + (B N1 * (\<Sum>j=k+1..N1. (\<delta> j - c j) / B j))})
        = {a N1 + (B N1 * (\<Sum>j=N1+1..N1. (\<delta> j - c j) / B j))}"
        using assms(2,6,10) B_props(1) divide_cancel_left eq_divide_eq_1 
          nonzero_divide_mult_cancel_left \<open>B N1 / B (N1 - 1) = 1 + b N1\<close> divide_eq_0_iff
        by (smt (verit, best))
      then have "(\<Union>k\<in>{N1..N1}. {((B N1 / B k) * a k) + (B N1 * (\<Sum>j=k+1..N1. (\<delta> j - c j) / B j))})
        = {a N1}"
        using 000
        by auto
      then have "Max (\<Union>k\<in>{N1..N1}. {((B N1 / B k) * a k) 
          + (B N1 * (\<Sum>j=k+1..N1. (\<delta> j - c j) / B j))}) = a N1" 
        by simp
      then have "\<xi> (Suc (N1)) \<le> max (((B N1 / B (N1-1)) * \<xi> N1) 
        + (B N1 * (\<Sum>j=N1..N1. (\<delta> j - c j) / B j)))
        (Max (\<Union>k\<in>{N1..N1}. {((B N1 / B k) * a k) + (B N1 * (\<Sum>j=k+1..N1. (\<delta> j - c j) / B j))}))"
        using 02 
        by linarith
      then show ?case 
        using Nat.add_0_right by presburger
    next
      case (Suc m)
      then have IH:"\<xi> (Suc (N1 + m)) \<le> max (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
          B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j))
          (Max (\<Union>k\<in>{N1..N1 + m}. {B (N1 + m) / B k * a k + B (N1 + m) 
            * (\<Sum>j = k + 1..N1 + m. (\<delta> j - c j) / B j)}))"
        by presburger
      then have IH2:"\<xi> (Suc (N1 + m)) \<le> (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
          B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j))
          \<or> \<xi> (Suc (N1 + m)) \<le> (Max (\<Union>k\<in>{N1..N1 + m}. {B (N1 + m) / B k * a k + B (N1 + m) 
            * (\<Sum>j = k + 1..N1 + m. (\<delta> j - c j) / B j)}))"
        by force
      have "\<xi> (Suc (N1 + Suc m)) \<le> max (a (N1 + Suc m)) (((1 + (b (N1 + Suc m))) 
          * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))"
        using assms(9) N12
        by simp
      then have 10:"\<xi> (Suc (N1 + Suc m)) \<le> (a (N1 + Suc m)) 
        \<or> \<xi> (Suc (N1 + Suc m)) \<le> (((1 + (b (N1 + Suc m))) 
          * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))"
        by linarith
      {assume ass1:"\<xi> (Suc (N1 + Suc m)) 
        \<le> (((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))"
          {assume ass11:"\<xi> (Suc (N1 + m)) \<le> (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
              B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j))"
            then have "\<xi> (N1 + Suc m) \<le> (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
              B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j))" 
              by auto
            then have "(((1 + (b (N1 + Suc m))) 
                * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (((1 + (b (N1 + Suc m))) * 
                (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
                  B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j))) 
                + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))" 
              using assms(2) ordered_comm_semiring_class.comm_mult_left_mono
              by (smt (verit, ccfv_SIG))
            then have "(((1 + (b (N1 + Suc m))) 
                * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (((1 + b (Suc (N1 + m))) * 
                (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
                  B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j))) 
                + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))" 
              by simp
            then have "(((1 + (b (N1 + Suc m))) 
                * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> ((1 + b (Suc (N1 + m))) * B (N1 + m) / B (N1 - 1) * \<xi> N1) +
                  ((1 + b (Suc (N1 + m))) * B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j)) 
                + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))" 
              by (simp add: algebra_simps)
            then have "(((1 + (b (N1 + Suc m))) 
                * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) +
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j)) 
                + (\<delta> (Suc (N1 + m))) - (c (Suc (N1 + m)))" 
              using assms(10)
              by (simp add: algebra_simps)
            then have "(((1 + (b (N1 + Suc m))) 
                * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  ((\<Sum>j = N1..N1 + m. B (Suc (N1 + m)) * (\<delta> j - c j) / B j)) 
                + (\<delta> (Suc (N1 + m))) - (c (Suc (N1 + m)))"
              using sum_distrib_left [where ?f="(\<lambda>j.(\<delta> j - c j)/B j)"]
              by simp
            then have "(((1 + (b (N1 + Suc m))) 
                * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  ((\<Sum>j = N1..N1 + m. B (Suc (N1 + m)) * (\<delta> j - c j) / B j))
              + B (Suc (N1 + m)) * (\<delta> (Suc (N1 + m)) - (c (Suc (N1 + m)))) / B (Suc (N1 + m))"
              using 002 nonzero_mult_div_cancel_left
              by (smt (verit, ccfv_threshold))
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  ((\<Sum>j = N1..Suc (N1 + m). B (Suc (N1 + m)) * (\<delta> j - c j) / B j))"
              by fastforce
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) 
              \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j))"
              using sum_distrib_left [where ?f="(\<lambda>j.(\<delta> j - c j)/B j)" and ?A="{N1..Suc (N1 + m)}"]
              by auto
            then have "\<xi> (Suc (N1 + Suc m)) \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j))"
              using ass1 
              by argo}
          then have con11:"\<xi> (Suc (N1 + m)) \<le> (B (N1 + m) / B (N1 - 1) * \<xi> N1 +
              B (N1 + m) * (\<Sum>j = N1..N1 + m. (\<delta> j - c j) / B j)) \<Longrightarrow>
              \<xi> (Suc (N1 + Suc m)) \<le> (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j))"
            by blast
          {assume ass12:"\<xi> (Suc (N1 + m)) \<le> (Max (\<Union>k\<in>{N1..N1 + m}. 
            {B (N1 + m) / B k * a k + B (N1 + m) 
                * (\<Sum>j = k + 1..N1 + m. (\<delta> j - c j) / B j)}))"
            have "finite' (\<Union>k\<in>{N1..N1 + m}. {B (N1 + m) / B k * a k + B (N1 + m) 
                * (\<Sum>j = k + 1..N1 + m. (\<delta> j - c j) / B j)})"
              by auto
            then have "(Max (\<Union>k\<in>{N1..N1 + m}. {B (N1 + m) / B k * a k + B (N1 + m) 
                * (\<Sum>j = k + 1..N1 + m. (\<delta> j - c j) / B j)})) 
                \<in> (\<Union>k\<in>{N1..N1 + m}. {B (N1 + m) / B k * a k + B (N1 + m) 
                * (\<Sum>j = k + 1..N1 + m. (\<delta> j - c j) / B j)})"
              using Max_in
              by fast
            then have "\<exists>n'. n' \<in> {N1..N1+m} \<and> \<xi> (Suc (N1 + m)) 
              \<le> B (N1 + m) / B n' * a n' + B (N1 + m) 
                * (\<Sum>j = n' + 1..N1 + m. (\<delta> j - c j) / B j)"
              using ass12 
              by force
            then obtain n' where n'_defn:"n' \<in> {N1..N1+m} 
              \<and> \<xi> (Suc (N1 + m)) \<le> B (N1 + m) / B n' * a n' + B (N1 + m) 
                * (\<Sum>j = n' + 1..N1 + m. (\<delta> j - c j) / B j)" 
              by blast
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                    + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))
                  \<le> (((1 + (b (N1 + Suc m))) * (B (N1 + m) / B n' * a n' + B (N1 + m) 
                    * (\<Sum>j = n' + 1..N1 + m. (\<delta> j - c j) / B j))) + (\<delta> (N1 + Suc m)) 
                      - (c (N1 + Suc m)))"
              using mult_left_less_imp_less add_Suc_right assms(2)
              by (smt (verit, best))
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) 
                    - (c (N1 + Suc m)))
                  \<le> (((1 + (b (Suc (N1 + m)))) * (B (N1 + m) / B n' * a n' + B (N1 + m) 
                    * (\<Sum>j = n' + 1..N1 + m. (\<delta> j - c j) / B j))) + (\<delta> (Suc (N1 + m))) 
                      - (c (Suc (N1 + m))))"
              by force
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) 
                    - (c (N1 + Suc m)))
                  \<le> ((((1 + (b (Suc (N1 + m)))) * B (N1 + m) / B n' * a n' 
                    + (1 + (b (Suc (N1 + m)))) * B (N1 + m) 
                    * (\<Sum>j = n' + 1..N1 + m. (\<delta> j - c j) / B j))) + (\<delta> (Suc (N1 + m))) 
                      - (c (Suc (N1 + m))))"
              by argo
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                    + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))
                  \<le> (((B (Suc (N1 + m)) / B n' * a n' + B (Suc (N1 + m)) 
                    * (\<Sum>j = n' + 1..N1 + m. (\<delta> j - c j) / B j))) + (\<delta> (Suc (N1 + m))) 
                      - (c (Suc (N1 + m))))"
              using assms(2,6,10)
              by (simp add: algebra_simps)
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))
                  \<le> (((B (Suc (N1 + m)) / B n' * a n'  
                    + (\<Sum>j = n' + 1..N1 + m. B (Suc (N1 + m)) * (\<delta> j - c j) / B j))) 
                    + (\<delta> (Suc (N1 + m))) - (c (Suc (N1 + m))))"
              using sum_distrib_left [where ?f="(\<lambda>j.(\<delta> j - c j)/B j)"]
              by auto
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                    + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))
                  \<le> B (Suc (N1 + m)) / B n' * a n'  
                    + (\<Sum>j = n' + 1..N1 + m. B (Suc (N1 + m)) * (\<delta> j - c j) / B j) 
                    + B (Suc (N1 + m)) * (\<delta> (Suc (N1 + m)) - (c (Suc (N1 + m)))) / B (Suc (N1 + m))"
              using 002 nonzero_mult_div_cancel_left
              by (smt (verit, ccfv_threshold))
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                    + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))
                  \<le> B (Suc (N1 + m)) / B n' * a n'  
                    + (\<Sum>j = n' + 1..Suc (N1 + m). B (Suc (N1 + m)) * (\<delta> j - c j) / B j)"
              using n'_defn
              by simp
            then have "(((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) 
                    + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m)))
                  \<le> B (Suc (N1 + m)) / B n' * a n'  
                    + B (Suc (N1 + m)) * (\<Sum>j = n' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)"
              using sum_distrib_left [where ?f="(\<lambda>j.(\<delta> j - c j)/B j)" and ?A="{n'+1..Suc (N1 + m)}"]
              by auto
            then have 009:"n'\<in>{N1..Suc (N1 + m)} \<and> \<xi> (Suc (N1 + Suc m))
                  \<le> B (Suc (N1 + m)) / B n' * a n'  
                + B (Suc (N1 + m)) * (\<Sum>j = n' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)"
              using ass1 n'_defn
              by simp
            have "B (Suc (N1 + m)) / B n' * a n'  
                + B (Suc (N1 + m)) * (\<Sum>j = n' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)
              \<in> (\<Union>k\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B k * a k + 
              B (Suc (N1 + m)) * (\<Sum>j = k + 1..Suc (N1 + m). (\<delta> j - c j) / B j)})"
              using 009 
              by blast
            then have "B (Suc (N1 + m)) / B n' * a n'  
                + B (Suc (N1 + m)) * (\<Sum>j = n' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)
                \<le> Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)})"
              using 009 
              by simp
            then have "\<xi> (Suc (N1 + Suc m))
                  \<le> Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)})"
              using 009 
              by linarith}
          then have "\<xi> (Suc (N1 + Suc m)) 
            \<le> (Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)}))
                \<or> \<xi> (Suc (N1 + Suc m)) \<le> 
                (B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j))"
            using IH2 con11 
            by blast
          then have "\<xi> (Suc (N1 + Suc m)) \<le> max ((B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j)))
                (Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)}))"
            by linarith}
        then have con1:"\<xi> (Suc (N1 + Suc m)) 
          \<le> (((1 + (b (N1 + Suc m))) * (\<xi> (N1 + Suc m))) + (\<delta> (N1 + Suc m)) - (c (N1 + Suc m))) \<Longrightarrow>
                \<xi> (Suc (N1 + Suc m)) \<le> max ((B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j)))
                (Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)}))"
          by blast
        {assume ass2:"\<xi> (Suc (N1 + Suc m)) \<le> a (N1 + Suc m)"
          have Bn0:"\<And>n. B n \<noteq> 0" using assms(2,6,10) B_props(2) not_one_le_zero
            by metis
          have "B (Suc (N1 + m)) / B (N1 + Suc m) * a (N1 + Suc m)  
                + B (Suc (N1 + m)) * (\<Sum>j = (N1 + Suc m) + 1..Suc (N1 + m). (\<delta> j - c j) / B j)
                = B (Suc (N1 + m)) / B (Suc (N1 + m)) * a (N1 + Suc m)  
                + B (Suc (N1 + m)) * (\<Sum>j = Suc (N1 + m) + 1..Suc (N1 + m). (\<delta> j - c j) / B j)"
            by auto
          then have "B (Suc (N1 + m)) / B (N1 + Suc m) * a (N1 + Suc m)  
                + (\<Sum>j = (N1 + Suc m) + 1..Suc (N1 + m). B (Suc (N1 + m)) * (\<delta> j - c j) / B j)
                = a (N1 + Suc m)  
                + B (Suc (N1 + m)) * (\<Sum>j = Suc (N1 + m) + 1..Suc (N1 + m). (\<delta> j - c j) / B j)"
            using Bn0 div_self [where ?a="B (N1+Suc m)"] mult.left_neutral [where ?a="a (N1+Suc m)"]
            by force
          then have 201:"B (Suc (N1 + m)) / B (N1 + Suc m) * a (N1 + Suc m)  
                + B (Suc (N1 + m)) * (\<Sum>j = (N1 + Suc m) + 1..Suc (N1 + m). (\<delta> j - c j) / B j)
                = a (N1 + Suc m)"
            by auto
          have "finite' (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
            by fastforce
          have "(N1 + Suc m)\<in>{N1..Suc (N1 + m)}" 
            by fastforce
          then have "(\<lambda>k. ((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))) (N1 + Suc m)
              \<in> (\<lambda>k. ((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))) ` {N1..Suc (N1 + m)}"
            by blast
          then have "((B (Suc (N1+m)) / B (N1 + Suc m)) * a (N1 + Suc m)) 
              + (B (Suc (N1+m)) * (\<Sum>j=(N1 + Suc m)+1..Suc (N1+m). (\<delta> j - c j) / B j)) 
              \<in> (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
            by blast
          then have "((B (Suc (N1+m)) / B (N1 + Suc m)) * a (N1 + Suc m)) 
              + (B (Suc (N1+m)) * (\<Sum>j=(N1 + Suc m)+1..Suc (N1+m). (\<delta> j - c j) / B j))
              \<le> Max (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
            using \<open>finite' (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})\<close> Max_ge
            by blast
          then have "a (N1+Suc m)
              \<le> Max (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
            using 201 
            by linarith
          then have "\<xi> (Suc (N1+Suc m)) 
            \<le> Max (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
            using ass2 
            by linarith}
        then have "\<xi> (Suc (N1+Suc m)) \<le> max ((B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j)))
                (Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)}))  
            \<or> \<xi> (Suc (N1+Suc m)) \<le> Max (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
          using con1 10 
          by blast
        then have "\<xi> (Suc (N1+Suc m)) \<le> ((B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j)))
            \<or> \<xi> (Suc (N1+Suc m)) \<le> Max (\<Union>k\<in>{N1..Suc (N1 + m)}. {((B (Suc (N1+m)) / B k) * a k) 
              + (B (Suc (N1+m)) * (\<Sum>j=k+1..Suc (N1+m). (\<delta> j - c j) / B j))})"
          by linarith
        then have "\<xi> (Suc (N1+Suc m)) \<le> max ((B (Suc (N1 + m)) / B (N1 - 1) * \<xi> N1) + 
                  (B (Suc (N1 + m)) * (\<Sum>j = N1..Suc (N1 + m). (\<delta> j - c j) / B j)))
                (Max(\<Union>n''\<in>{N1..Suc (N1 + m)}. {B (Suc (N1 + m)) / B n'' * a n''  
                + B (Suc (N1 + m)) * (\<Sum>j = n'' + 1..Suc (N1 + m). (\<delta> j - c j) / B j)}))"
          by linarith
        then show ?case 
          by simp
      qed}
    then have gy:"\<forall>n. \<xi> (Suc (N1 + n))
    \<le> max (B (N1 + n) / B (N1 - 1) * \<xi> N1 + B (N1 + n) * (\<Sum>j = N1..N1 + n. (\<delta> j - c j) / B j))
        (Max (\<Union>k\<in>{N1..N1 + n}.
                 {B (N1 + n) / B k * a k + B (N1 + n) * (\<Sum>j = k + 1..N1 + n. (\<delta> j - c j) / B j)}))"
      by blast
    then have "\<forall>n. N1+n \<ge> N1" by presburger
    then have "\<forall>n\<ge>N1. \<xi> (Suc n) 
      \<le> max (((B n / B (N1-1)) * \<xi> N1) + (B n * (\<Sum>j=N1..n. (\<delta> j - c j) / B j)))
        (Max (\<Union>k\<in>{N1..n}. {((B n / B k) * a k) + (B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / B j))}))" 
      using gy less_eqE
      by blast}
  then have "\<forall>N1>N0. \<forall>n\<ge>N1. \<xi> (Suc n) \<le> max (((B n / B (N1-1)) * \<xi> N1) 
        + (B n * (\<Sum>j=N1..n. (\<delta> j - c j) / B j)))
      (Max (\<Union>k\<in>{N1..n}. {((B n / B k) * a k) + (B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / B j))}))"
    by blast
  then have "\<forall>N1\<ge>Suc N0. \<forall>n\<ge>N1. \<xi> (Suc n) \<le> max (((B n / B (N1-1)) * \<xi> N1) 
        + (B n * (\<Sum>j=N1..n. (\<delta> j - c j) / B j)))
      (Max (\<Union>k\<in>{N1..n}. {((B n / B k) * a k) + (B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / B j))}))"
    using Suc_le_lessD 
    by blast
  then show ?thesis 
    by blast
qed

lemma prep_for_Dvoretzky:
  fixes a b c \<delta> \<xi> :: "nat \<Rightarrow> real"
  assumes "\<forall>n. a n \<ge> 0" "\<forall>n. b n \<ge> 0" "\<forall>n. c n \<ge> 0" "\<forall>n. \<xi> n \<ge> 0"
        "a \<longlonglongrightarrow> 0" "summable b" "\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. c i) > \<epsilon>" "summable \<delta>"
        "\<exists>N. \<forall>n>N. \<xi> (Suc n) \<le> max (a n) (((1 + (b n)) * (\<xi> n)) + (\<delta> n) - (c n))"
  shows "\<xi> \<longlonglongrightarrow> 0"
proof -
  let ?B = "\<lambda>n. (\<Prod>i\<in>{0..n}. 1 + b i)"
  obtain N0 where N1_defn:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. \<xi> (Suc n) 
      \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
        (Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))}))"
    using prep_for_prep_Dvoretzky_A assms 
    by presburger
  obtain L where L_defn:"L>0 \<and> L\<le>1 \<and> (\<lambda>n. 1 / (?B n)) \<longlonglongrightarrow> L" 
    using assms(2,6) B_props(8)
    by blast
  obtain B where B_defn:"B\<ge>1 \<and> ?B \<longlonglongrightarrow> B"
    using assms(2,6) B_props(7)
    by blast
  then have Bn_B:"\<And>n. ?B n \<le> B"
    using assms(2,6) B_props(2,3) incseq_le
    by blast
  have "\<forall>N1\<ge>N0. \<exists>LB>0. (\<lambda>n. ?B n / ?B (N1-1)) \<longlonglongrightarrow> LB"
  proof -
    {fix N1 :: nat
    assume "N1\<ge>N0"
    then have "1 / ?B (N1-1) > 0"
      using assms(2,6) B_props(2) divide_pos_pos prod_pos
      by (smt (verit, ccfv_threshold))
    then obtain L2 where "L2 \<ge> 1 \<and> ?B \<longlonglongrightarrow> L2"
      using assms(2,6) B_props(7) 
      by presburger
    then have "(\<lambda>n. ?B n / ?B (N1-1)) \<longlonglongrightarrow> L2 * (1 / ?B (N1-1))"
      using tendsto_mult_right [where ?f="?B" and ?l="L2" and ?F="sequentially" 
          and ?c="1/ ?B (N1-1)"]
      by auto
    then have "\<exists>LB>0. (\<lambda>n. ?B n / ?B (N1-1)) \<longlonglongrightarrow> LB"
      using \<open>1 / ?B (N1-1) > 0\<close> \<open>L2 \<ge> 1 \<and> ?B \<longlonglongrightarrow> L2\<close> mult_pos_pos 
      by (smt (verit, del_insts))}
    then show ?thesis 
      by blast
  qed
  then obtain LBf where LBf_defn:"\<forall>N1\<ge>N0. LBf N1 > 0 \<and> (\<lambda>n. ?B n / ?B (N1-1)) \<longlonglongrightarrow> LBf N1"
    by metis
  then have DI1:"(\<lambda>n. (1 / (?B n)) - L) \<longlonglongrightarrow> 0"
    using tendsto_diff [where ?f="\<lambda>n. 1 / (?B n)" and ?g="\<lambda>n. L" and ?F="at_top" 
        and ?a="L" and ?b="L"] L_defn
    by simp
  have DI2:"decseq (\<lambda>n. (1 / (?B n)) - L)"
  proof -
    have "\<And>m n. m \<le> n \<Longrightarrow> (\<lambda>n. 1 / (?B n)) m \<ge> (\<lambda>n. 1 / (?B n)) n"
      using assms(2,6) B_props(4) decseq_def 
      by metis
    then have "\<And>m n. m \<le> n \<Longrightarrow> (\<lambda>n. (1 / (?B n)) - L) m \<ge> (\<lambda>n. (1 / (?B n)) - L) n"
      by simp
    then show ?thesis 
      using decseq_def 
      by blast
  qed
  have "\<exists>M. \<forall>n. \<bar>sum \<delta> {0..n}\<bar> \<le> M" 
    using assms(8) summable_sum_bounded real_norm_def
    by metis
  then have SB1:"summable (\<lambda>n. ((1 / (?B n) - L)) * \<delta> n)"
    using DI1 DI2 dirichlet_test [where ?a="\<lambda>n. (1 / (?B n)) - L" and ?b="\<delta>"]
    by blast
  then have "\<And>n. ((\<delta> n) / (?B n)) - L * \<delta> n = ((1 / (?B n) - L)) * \<delta> n"
    by argo
  then have SB2:"summable (\<lambda>n. ((\<delta> n) / (?B n)) - L * \<delta> n)"
    using SB1 
    by presburger
  then have "summable (\<lambda>n. -L * \<delta> n)"
    using \<open>summable \<delta>\<close> summable_cmult_iff 
    by blast
  then have "summable (\<lambda>n. (\<delta> n) / (?B n))"
    using SB2 sum_summable_one_conv_imp_other_conv [where ?a="\<lambda>n. -L * \<delta> n" 
        and ?b="\<lambda>n. (\<delta> n) / (?B n)" and ?c="\<lambda>n. ((\<delta> n) / (?B n)) - L * \<delta> n"]
    by fastforce
  then have CB:"\<forall>N1\<ge>N0. summable (\<lambda>n. (\<lambda>n. (\<delta> n) / (?B n)) (n+N1))"
    using summable_ignore_initial_segment
    by blast
  have DC:"\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. sum (\<lambda>i. (c i) / (?B i)) {0..n} > \<epsilon>"
  proof -
    have DC1:"\<And>i. c i * (1/(?B i)) = c i / ?B i" by argo
    {fix \<epsilon>1 :: real
      obtain \<epsilon> where "\<epsilon>>0 \<and> \<epsilon>>\<epsilon>1"
        using dual_order.strict_trans gt_ex linorder_neqE_linordered_idom
        by metis
      then obtain \<alpha> where "\<alpha> = \<epsilon> / L"
        using L_defn mult_pos_pos
        by blast
      then have "\<alpha>>0"
        using \<open>\<epsilon>>0\<and> \<epsilon>>\<epsilon>1\<close> L_defn 
        by simp
      then obtain N where "\<forall>n\<ge>N. (\<Sum>i\<le>n. c i) > \<alpha>"
        using assms(7) by blast
      then have "\<forall>n. (1/(?B n)) \<ge> L"
        using assms(2,6) B_props(4) L_defn decseq_ge 
        by blast
      then have "\<forall>n. c n * (1/(?B n)) \<ge> c n * L"
        using L_defn assms(3) ordered_comm_semiring_class.comm_mult_left_mono 
        by blast
      then have "\<forall>n. (\<Sum>i\<le>n. c i * (1/(?B i))) \<ge> (\<Sum>i\<le>n. c i) * L"
        using L_defn assms(3) mult_left_less_imp_less sum_mono 
          vector_space_over_itself.scale_sum_left \<open>\<forall>n. L \<le> 1 / (\<Prod>i = 0..n. 1 + b i)\<close>
        by (smt (verit, best))
      then have "\<forall>n\<ge>N. (\<Sum>i\<le>n. c i * (1/(?B i))) > \<alpha> * L"
        using \<open>\<forall>n\<ge>N. (\<Sum>i\<le>n. c i) > \<alpha>\<close> \<open>\<alpha>>0\<close> \<open>0 < \<epsilon>\<and> \<epsilon>>\<epsilon>1\<close> \<open>\<alpha> = \<epsilon> / L\<close> 
          divide_eq_eq divide_pos_neg pos_divide_less_eq
        by (smt (verit, best))
      then have "\<forall>n\<ge>N. (\<Sum>i\<le>n. c i * (1/(?B i))) > \<epsilon>"
        using \<open>\<alpha>=\<epsilon>/L\<close> \<open>0 < \<alpha>\<close> divide_eq_eq less_divide_eq_1 not_one_less_zero
        by (metis (full_types))
      then have "\<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. c i * (1/(?B i))) > \<epsilon>"
        by blast
      then have "\<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. c i * (1/(?B i))) > \<epsilon>1"
        using \<open>0 < \<epsilon>\<and> \<epsilon>>\<epsilon>1\<close>
        by fastforce}
    then have "\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. c i /(?B i)) > \<epsilon>"
      by auto
    then show ?thesis
      using atMost_atLeast0
      by force
  qed
  {fix N1 :: nat
    fix \<epsilon> :: real
    assume "N1\<ge>N0"
    then obtain N2 where 
      "\<forall>n\<ge>N2. sum (\<lambda>i. c i /(?B i)) {0..n} > \<epsilon> + (sum (\<lambda>i. c i /(?B i)) {0..<N1})"
      using DC 
      by blast
    then have "\<forall>n\<ge>N2. sum (\<lambda>i. c i /(?B i)) {N1..N1+n} + (sum (\<lambda>i. c i /(?B i)) {0..<N1}) 
      > \<epsilon> + (sum (\<lambda>i. c i /(?B i)) {0..<N1})"
      using le_add1 le_add2 le_add_same_cancel2 le_trans sum.atLeastLessThan_concat sum.last_plus 
      by (smt (z3))
    then have "\<forall>n\<ge>N2. sum (\<lambda>i. c i /(?B i)) {N1..N1+n} > \<epsilon>"
      by simp
    then have "\<exists>N. \<forall>n\<ge>N. sum (\<lambda>i. c i /(?B i)) {N1..N1+n} > \<epsilon>" 
      by blast}
  then have DC2: "\<forall>N1\<ge>N0. \<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. sum (\<lambda>i. c i /(?B i)) {N1..N1+n} > \<epsilon>"
    by blast
  {fix n N1 :: nat
    assume "N1\<ge>N0"
  have "sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n} = sum (\<lambda>n. (\<lambda>n. \<delta> n / ?B n) (n+N1)) {0..n}"
  proof (induction n)
    case 0
    then show ?case by simp
  next
    case (Suc m)
    then have "sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+Suc m} 
      = sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+m} + (\<delta> (N1+Suc m) / ?B (N1+Suc m))"
      by auto
    then show ?case 
      using Suc.IH
      by (simp add: \<open>(\<Sum>n = N1..N1 + Suc m. \<delta> n / (\<Prod>i = 0..n. 1 + b i)) 
        = (\<Sum>n = N1..N1 + m. \<delta> n / (\<Prod>i = 0..n. 1 + b i)) + \<delta> (N1 + Suc m) 
          / (\<Prod>i = 0..N1 + Suc m. 1 + b i)\<close> 
          \<open>(\<Sum>n = N1..N1 + m. \<delta> n / (\<Prod>i = 0..n. 1 + b i)) 
            = (\<Sum>n = 0..m. \<delta> (n + N1) / (\<Prod>i = 0..n + N1. 1 + b i))\<close> add.commute 
          sum.atLeast0_atMost_Suc)
  qed}
  then have TS:"\<forall>N1\<ge>N0. (\<lambda>n. sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n}) 
  = (\<lambda>n. sum (\<lambda>n. (\<lambda>n. \<delta> n / ?B n) (n+N1)) {0..n})"
    by blast
  then have "\<forall>N1\<ge>N0. \<exists>LCB. (\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n})) \<longlonglongrightarrow> LCB"
    using CB summable_def sums_def' TS
    by fastforce
  then obtain LCBf where LCBf_defn:"\<forall>N1\<ge>N0. (\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n})) \<longlonglongrightarrow> LCBf N1"
    by metis
  then have "\<forall>N1\<ge>N0. \<exists>N. \<forall>n\<ge>N. \<bar>(\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n})) n - LCBf N1\<bar> < 1"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      then have "\<exists>N. \<forall>n\<ge>N. \<bar>(\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n})) n - LCBf N1\<bar> < 1"
        using LIMSEQ_def [where ?X="\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n})" and ?L="LCBf N1"]
          dist_real_def zero_less_one LCBf_defn
        by fastforce}
    then show ?thesis 
      by blast
  qed
  then have "\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. \<bar>(sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n}) - LCBf N1\<bar> < 1) sequentially"
    using eventually_sequentiallyI
    by meson
  then have LCBNEG1:"\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n}) < LCBf N1 + 1) sequentially"
    using eventually_mono
    by (smt (verit, best))
  have "\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. sum (\<lambda>i. c i / ?B i) {N1..N1+n} > \<xi> N1 * LBf N1 + LCBf N1 + 2) sequentially"
    using DC2 eventually_sequentiallyI atMost_atLeast0
    by (metis (mono_tags, lifting))
  then have "\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n}) < LCBf N1 + 1 
      \<and> sum (\<lambda>i. c i / ?B i) {N1..N1+n} > \<xi> N1 * LBf N1 + LCBf N1 + 2) sequentially"
    using eventually_conj LCBNEG1
    by blast
  then have chk:"\<forall>N1\<ge>N0. eventually (\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n) {N1..N1+n}) 
      - sum (\<lambda>i. c i / ?B i) {N1..N1+n} < -(\<xi> N1 * LBf N1 +1)) sequentially"
    using eventually_mono
    by fastforce
  then have DC3:"\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. (sum (\<lambda>n. \<delta> n / ?B n - c n / ?B n) {N1..N1+n}) < -(\<xi> N1 * LBf N1 +1)) sequentially"
    by (simp add: chk sum_subtractf)
  then have DC4:"\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..N1+n}) < -(\<xi> N1 * LBf N1 +1)) sequentially"
  proof -
    have "\<And>n. \<delta> n / ?B n - c n / ?B n = (\<delta> n - c n) / ?B n"
      by argo
    then show ?thesis
      using DC3 
      by presburger
  qed
  then have DC51:"\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. ?B (N1+n) * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..N1+n}) < -(\<xi> N1 * LBf N1 +1)) sequentially"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      then have "LBf N1 >0"
        using LBf_defn 
        by blast
      then have "\<xi> N1 * LBf N1 +1 > 0" 
        using assms(4) 
        by (simp add: add.commute add_pos_nonneg)
      then have "\<And>n. ?B n \<ge> 1"
        using assms(2,6) B_props(2) 
        by blast
      then have "\<And>X n. X < -(\<xi> N1 * LBf N1 +1) \<Longrightarrow> ?B (N1+n) * X < -(\<xi> N1 * LBf N1 +1)"
        using \<open>\<xi> N1 * LBf N1 + 1 > 0\<close>
        by (smt (verit, best) mult_le_cancel_right2)}
    then show ?thesis
      using eventually_mono
      by (smt (verit, best) DC4)
  qed
  then have "\<forall>N1\<ge>N0. \<exists>N. \<forall>n\<ge>N. ?B n * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < -(\<xi> N1 * LBf N1 + 1)"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      then obtain N00 where "\<forall>n\<ge>N00. 
        ?B (N1+n) * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..N1+n}) < -(\<xi> N1 * LBf N1 +1)"
        using DC51 eventually_sequentially 
        by meson
      then have "\<forall>n\<ge>N00+N1. ?B n * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < -(\<xi> N1 * LBf N1 +1)"
        using add.commute add.left_commute le_iff_add
        by (smt (verit, del_insts))
      then have "\<exists>N. \<forall>n\<ge>N. ?B n * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < -(\<xi> N1 * LBf N1 + 1)"
        by blast}
    then show ?thesis 
      by blast
  qed
  then have DC5:"\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. ?B n * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < -(\<xi> N1 * LBf N1 +1)) sequentially"
    using eventually_sequentially 
    by blast
  have DC51:"\<forall>N1\<ge>N0. (\<lambda>n. (?B n / ?B (N1-1)) * \<xi> N1) \<longlonglongrightarrow> LBf N1 * \<xi> N1"
    using LBf_defn tendsto_mult_right 
    by blast
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. \<bar> (?B n / ?B (N1-1)) * \<xi> N1 - LBf N1 * \<xi> N1\<bar> < 1) sequentially"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      then have "eventually (\<lambda>n. \<bar> (?B n / ?B (N1-1)) * \<xi> N1 - LBf N1 * \<xi> N1\<bar> < 1) sequentially"
        using LBf_defn LIMSEQ_def [where ?X="\<lambda>n. ?B n / ?B (N1-1) * \<xi> N1" and ?L="LBf N1 * \<xi> N1"]
          dist_real_def zero_less_one eventually_sequentially DC51
        by fastforce}
    then show ?thesis 
      by blast
  qed
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. (?B n / ?B (N1-1) * \<xi> N1) < LBf N1 * \<xi> N1 + 1) sequentially"
    using eventually_mono
    by (smt (verit, best))
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. (?B n / ?B (N1-1) * \<xi> N1) < LBf N1 * \<xi> N1 + 1 \<and> ?B n 
    * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < -(\<xi> N1 * LBf N1 +1)) sequentially"
    using DC5 eventually_conj 
    by fast
  then have DC6:"\<forall>N1\<ge>N0. eventually 
    (\<lambda>n. (?B n / ?B (N1-1) * \<xi> N1) + ?B n *(sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < 0) sequentially"
    using eventually_mono mult.commute
    by (smt (verit, best))
  have S11:"\<And>n k. ?B n / ?B k \<le> B"
    using assms(2,6) B_props(1,2) Bn_B
    by (smt (verit, ccfv_threshold) div_by_1 frac_le prod_ge_1)
  then have S1:"\<And>n k. ?B n / ?B k * a k \<le> B * a k"
    using assms(1) mult_right_mono 
    by blast
  have S2:"\<And>n k. ?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j) \<le> B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>"
  proof -
    fix n k :: nat
    have "\<And>j. (\<delta> j - c j) / ?B j \<le> \<delta> j / ?B j"
      using assms(2-3,6) B_props(1) divide_right_mono prod_pos
      by (smt (verit, ccfv_SIG))
    then have S21:"(\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j) \<le> \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>"
      by (smt (z3) sum_mono)
    then show "?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j) \<le> B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>"
    proof (cases "(\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j) \<ge> 0")
      case True
      then show ?thesis 
        using assms(2,6) Bn_B S21 S11 abs_of_pos add_strict_increasing divide_self_if 
          less_add_same_cancel1 mult_mono zero_le_divide_abs_iff zero_le_one zero_less_one
        by (smt (z3))
    next
      case False
      then show ?thesis
        using assms(2,6) Bn_B S21 mult_eq_0_iff mult_pos_neg mult_pos_pos prod_pos
        by (smt (verit))
    qed
  qed
  then have S3:"\<And>n k. ?B n / ?B k * a k + ?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j) \<le> B * a k
      + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>"
    using S1
    by (smt (verit, del_insts))
  then have S31:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. 
      finite' (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
      \<and> finite' (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})" 
    by auto
  then have S4:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. 
      Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
      \<le> Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0" 
      {fix n :: nat
        assume "n\<ge>N1"
        then have S311:"finite' (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + 
              (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
            \<and> finite' (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})" 
          by auto
        then have S32:"\<forall>k\<in>{N1..n}. ?B n / ?B k * a k 
            + ?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j) \<le> B * a k
          + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>"
          using S3 
          by blast
        then have "Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) 
            + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
          \<le> Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
        proof -
          have S33:"(\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) 
              + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))}) \<noteq> {}
            \<and> (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<noteq> {}"
            using \<open>n\<ge>N1\<close>
            by auto
          then obtain k where k_defn:"k \<in> {N1..n} 
            \<and> Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
              = ((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))"
            using S311 Max_in 
            by blast
          have S34:"((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j)) 
            \<le> B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>"
            using S3 
            by blast
          then have "B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar> 
            \<in> (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
            using k_defn 
            by blast
          then have "B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar> 
            \<le> Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
            using S311
            by simp
          then have "((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j)) 
            \<le> Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
            using S34 
            by linarith
          then show ?thesis
            using k_defn 
            by presburger
        qed}
      then have "\<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) 
            + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
          \<le> Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
          by blast}
      then show ?thesis
        by blast
  qed
  then have S41:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) 
        + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
      \<le> Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
    by argo
  have "\<forall>N1\<ge>N0. \<forall>n\<ge>N1. finite' {N1..n}"
    by auto
  then have "\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {B * a k + B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<le> 
    Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
    using Max_add_le_split
    by fast
  then have "\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) 
      + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
      \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
    using S41 order.trans 
    by blast
  then have S5:"\<forall>N1\<ge>N0. eventually (\<lambda>n. Max (\<Union>k\<in>{N1..n}. 
      {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
      \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) sequentially"
    using eventually_sequentially
    by blast
  have S50:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. finite' (\<Union>k\<in>{N1..n}. {B * a k}) 
    \<and> finite' (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
    by auto
  then have S51:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {B * a k}) \<in> (\<Union>k\<in>{N1..n}. {B * a k})"
    using Max_in 
    by (smt (verit, best))
  then have S511:"\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) 
      \<in> (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
    using Max_in S50
    by (smt (verit, best))
  have S52:"\<forall>k n. B * a k \<ge> 0 \<and> B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar> \<ge> 0"
    using assms(2,6) B_props(1) B_defn assms(1)
    by auto
  then have "\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {B * a k}) \<ge> 0 
    \<and> Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      {fix n :: nat
        assume "n\<ge>N1"
        then obtain g where g_defn:"B * a g = Max (\<Union>k\<in>{N1..n}. {B * a k})"
          using S51 UN_iff \<open>N0 \<le> N1\<close> empty_iff insert_iff
          by (smt (verit, ccfv_threshold))
        have "Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) 
          \<in> (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
          using \<open>N0 \<le> N1\<close> \<open>n\<ge>N1\<close> S511
          by blast
        then have "\<exists>h. h \<in> (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) 
            \<and> h = Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
          by blast
        then obtain h where h_defn:"B * \<bar>\<Sum>j=h+1..n. \<delta> j / ?B j\<bar> 
          = Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
          by blast
        then have "B * a g \<ge> 0 \<and> B * \<bar>\<Sum>j=h+1..n. \<delta> j / ?B j\<bar> \<ge> 0" 
          using S52 
          by blast
        then have "Max (\<Union>k\<in>{N1..n}. {B * a k}) \<ge> 0 
          \<and> Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0"
          using g_defn h_defn
          by linarith}
      then have "\<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {B * a k}) \<ge> 0 
          \<and> Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0"
        using \<open>N1\<ge>N0\<close> 
        by blast}
    then show ?thesis
      by blast
  qed
  then have "\<forall>N1\<ge>N0. \<forall>n\<ge>N1. Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. 
      {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0"
    by auto
  then have S52:"\<forall>N1\<ge>N0. eventually (\<lambda>n. Max (\<Union>k\<in>{N1..n}. {B * a k}) 
    + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0) sequentially"
    using eventually_sequentially 
    by blast
  have N1_eventually:"\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) 
    \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))}))) 
      sequentially"
    using eventually_sequentially N1_defn
    by blast
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) 
    + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))}))
    \<and> Max (\<Union>k\<in>{N1..n}. {((?B n / ?B k) * a k) + (?B n * (\<Sum>j=k+1..n. (\<delta> j - c j) / ?B j))})
      \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) 
      sequentially"
    using S5 eventually_conj
    by blast
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) 
      \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}))) sequentially"
    using order.trans eventually_mono
    by (smt (z3))
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) 
      \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}))) sequentially"
    using order.trans eventually_mono
    by (smt (z3))
  then have S53:"\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) 
      \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) 
    \<and> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0) 
  sequentially"
    using eventually_conj S52
    by blast
  have "\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) 
      \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) 
    \<and> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0
    \<and> (?B n / ?B (N1-1) * \<xi> N1) + ?B n * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < 0) sequentially"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      then have S54:"eventually (\<lambda>n. (?B n / ?B (N1-1) * \<xi> N1) + ?B n 
        * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < 0) sequentially"
        using DC6 
        by blast
      have "eventually (\<lambda>n. \<xi> (Suc n) \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) 
          + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) 
    \<and> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0) 
    sequentially"
        using S53 \<open>N1\<ge>N0\<close>
        by blast
      then have "eventually (\<lambda>n. \<xi> (Suc n) 
      \<le> max (((?B n / ?B (N1-1)) * \<xi> N1) + (?B n * (\<Sum>j=N1..n. (\<delta> j - c j) / ?B j)))
    (Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) 
    \<and> Max (\<Union>k\<in>{N1..n}. {B * a k}) + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) \<ge> 0
    \<and> (?B n / ?B (N1-1) * \<xi> N1) + ?B n * (sum (\<lambda>n. (\<delta> n - c n) / ?B n) {N1..n}) < 0) sequentially"
        using S54 eventually_conj
        by fastforce}
    then show ?thesis by blast
  qed
  then have "\<forall>N1\<ge>N0. eventually (\<lambda>n. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) 
    + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) sequentially"
    using eventually_mono
    by (smt (verit, ccfv_threshold))
  then have DC7:"\<forall>N1\<ge>N0. \<exists>N2. \<forall>n\<ge>N2. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) 
    + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
    using eventually_sequentially 
    by simp
  then have DC8:"\<forall>N1\<ge>N0. \<exists>N2\<ge>N1. \<forall>n\<ge>N2. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) 
    + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
  proof -
    {fix N1 :: nat
      assume "N1\<ge>N0"
      then obtain N2 where N2_defn:"\<forall>n\<ge>N2. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) 
          + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
        using DC7 
        by blast
      then obtain N3 where "N3=max N2 N1"
        by blast
      then have N3_defn:"N3\<ge>N1 \<and> N3\<ge>N2" by simp
      then have "\<forall>n\<ge>N3. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) 
          + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
        using N2_defn 
        by auto
      then have "\<exists>N\<ge>N1. \<forall>n\<ge>N. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{N1..n}. {B * a k}) 
    + Max (\<Union>k\<in>{N1..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
        using N3_defn 
        by blast}
    then show ?thesis 
      by blast
  qed
  have "(\<lambda>k. B * a k) \<longlonglongrightarrow> 0"
    using assms(5)
    by (simp add: tendsto_mult_right_zero)
  then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<bar>B * a n\<bar> < \<epsilon>"
    using LIMSEQ_def
    by force
  then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. B * a n < \<epsilon> \<and> B * a n \<ge> 0"
    using B_defn assms(1) 
    by auto
  have DC71:"\<forall>\<epsilon>>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max(\<Union>k\<in>{m..n}. {B * a k})\<bar> < \<epsilon>"
  proof -
    {fix \<epsilon> :: real
      assume "\<epsilon>>0"
      then obtain N where N_defn:"\<forall>n\<ge>N. B * a n < \<epsilon> \<and> B * a n \<ge> 0"
        using \<open>\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. B * a n < \<epsilon> \<and> B * a n \<ge> 0\<close> 
        by blast
      {fix m n :: nat
        assume "m\<ge>N" "n\<ge>m"
        then have "finite' (\<Union>k\<in>{m..n}. {B * a k})"
          by auto
        then have "Max(\<Union>k\<in>{m..n}. {B * a k}) \<in> (\<Union>k\<in>{m..n}. {B * a k})"
          using Max_in 
          by fast
        then obtain f where f_defn:"f \<in> {m..n} \<and> B * a f = Max(\<Union>k\<in>{m..n}. {B * a k})"
          by force
        then have "f \<ge> N"
          using \<open>n\<ge>m\<close> \<open>m\<ge>N\<close>
          by auto
        then have "B * a f < \<epsilon> \<and> B * a f \<ge> 0"
          using N_defn
          by auto
        then have "\<bar>Max(\<Union>k\<in>{m..n}. {B * a k})\<bar> < \<epsilon>"
          using f_defn 
          by linarith}
      then have "\<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max(\<Union>k\<in>{m..n}. {B * a k})\<bar> < \<epsilon>"
        by blast
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max(\<Union>k\<in>{m..n}. {B * a k})\<bar> < \<epsilon>"
        by blast}
    then show ?thesis 
      by blast
  qed
  have DC72:"\<forall>\<epsilon>>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>"
  proof -
    have nnseq:"\<And>m n. B * \<bar>\<Sum>j=m..n. \<delta> j / ?B j\<bar> \<ge> 0"
      using B_defn 
      by auto
    {fix \<epsilon> :: real
      assume "\<epsilon>>0"
      then have "\<epsilon>/B>0"
        using B_defn 
        by auto
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n. \<bar>\<Sum>j=m..<n. \<delta> j / ?B j\<bar> < \<epsilon>/B"
        using summable_Cauchy \<open>summable (\<lambda>j. \<delta> j / ?B j)\<close> real_norm_def
        by metis
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n>0. \<bar>\<Sum>j=m..<n. \<delta> j / ?B j\<bar> < \<epsilon>/B"
        by blast
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n>0. \<bar>\<Sum>j=m..n-1. \<delta> j / ?B j\<bar> < \<epsilon>/B"
        using Suc_pred' atLeastLessThanSuc_atLeastAtMost
        by metis
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n. \<bar>\<Sum>j=m..n. \<delta> j / ?B j\<bar> < \<epsilon>/B"
        using add.commute diff_add_inverse diff_is_0_eq' less_add_one less_imp_diff_less
        by metis
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n. B * \<bar>\<Sum>j=m..n. \<delta> j / ?B j\<bar> < \<epsilon>"
        using B_defn less_divide_eq mult.commute
        by (smt (z3))
      then obtain N where N_defn:"\<forall>m\<ge>N. \<forall>n. B * \<bar>\<Sum>j=m..n. \<delta> j / ?B j\<bar> < \<epsilon>"
        by blast
      then have finset:"\<forall>m\<ge>N. \<forall>n\<ge>m. finite' {m..n} 
        \<and> finite' (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..m. \<delta> j / ?B j\<bar>})"
        by auto
      {fix m n :: nat
        assume "m\<ge>N" "n\<ge>m"
        then have "finite' {m..n} \<and> finite' (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..m. \<delta> j / ?B j\<bar>})"
          by auto
        then have "Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) 
            \<in> (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
          using Max_in [where ?A="\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}"] 
          by blast
        then obtain k where k_defn:"k\<in>{m..n} \<and> k+1 \<ge> N \<and>
            B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar> = Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})"
          using \<open>m\<ge>N\<close>
          by fastforce
        then have "\<bar>Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>"
          using N_defn nnseq
          by (smt (verit, ccfv_SIG))}
      then have "\<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>"
        by auto
      then have "\<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>"
        by blast}
    then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>m. \<bar>Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>"
      by blast
    then show ?thesis 
      by fast
  qed
  {fix \<epsilon> :: real
    assume "\<epsilon>>0"
    then have "\<epsilon>/2 > 0" 
      by simp
    then obtain Nf where Nf_defn:"\<forall>m\<ge>Nf. \<forall>n\<ge>m. \<bar>Max(\<Union>k\<in>{m..n}. {B * a k})\<bar> < \<epsilon>/2"
      using DC71 
      by blast
    then obtain Ng where Ng_defn:
      "\<forall>m\<ge>Ng. \<forall>n\<ge>m. \<bar>Max (\<Union>k\<in>{m..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>/2"
      using DC72 \<open>\<epsilon>/2 > 0\<close>
      by presburger
    then obtain Ntrue where "Ntrue = Max {Nf, Ng, N0}"
      by blast
    then have Ntrue_defn:"Ntrue \<ge> Nf \<and> Ntrue \<ge> Ng \<and> Ntrue \<ge> N0"
      by auto
    then have "\<forall>n\<ge>Ntrue. \<bar>Max(\<Union>k\<in>{Ntrue..n}. {B * a k})\<bar> < \<epsilon>/2 
        \<and> \<bar>Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>/2
        \<and> (\<exists>N2\<ge>Ntrue. \<forall>n\<ge>N2. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{Ntrue..n}. {B * a k}) 
    + Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}))"
      using Nf_defn Ng_defn DC8 
      by presburger
    then have "(eventually (\<lambda>n. \<bar>Max(\<Union>k\<in>{Ntrue..n}. {B * a k})\<bar> < \<epsilon>/2) sequentially)
        \<and> (eventually (\<lambda>n. \<bar>Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>/2) 
           sequentially)
        \<and> (eventually (\<lambda>n. \<xi> (Suc n) \<le> Max (\<Union>k\<in>{Ntrue..n}. {B * a k}) 
    + Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) sequentially)"
      using eventually_sequentially 
      by fast
    then have "(eventually (\<lambda>n. \<bar>Max(\<Union>k\<in>{Ntrue..n}. {B * a k})\<bar> < \<epsilon>/2
        \<and> \<bar>Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})\<bar> < \<epsilon>/2
        \<and> \<xi> (Suc n) \<le> Max (\<Union>k\<in>{Ntrue..n}. {B * a k}) 
          + Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) sequentially)"
      using eventually_conj 
      by blast
    then have "(eventually (\<lambda>n. Max(\<Union>k\<in>{Ntrue..n}. {B * a k}) < \<epsilon>/2
        \<and> Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>}) < \<epsilon>/2
        \<and> \<xi> (Suc n) \<le> Max (\<Union>k\<in>{Ntrue..n}. {B * a k}) 
          + Max (\<Union>k\<in>{Ntrue..n}. {B * \<bar>\<Sum>j=k+1..n. \<delta> j / ?B j\<bar>})) sequentially)"
      using eventually_mono
      by (smt (verit, del_insts))
    then have "(eventually (\<lambda>n. \<xi> (Suc n) < \<epsilon>) sequentially)"
      using eventually_mono 
      by fastforce}
  then have "\<forall>\<epsilon>>0. eventually (\<lambda>n. \<xi> (Suc n) < \<epsilon>) sequentially" 
    by blast
  then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<xi> (Suc n) < \<epsilon>"
    using eventually_sequentially 
    by auto
  then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<bar>\<xi> (Suc n)\<bar> < \<epsilon>"
    using assms(4) 
    by simp
  then have "\<forall>\<epsilon>>0. \<exists>N. \<forall>n\<ge>N. \<bar>\<xi> n\<bar> < \<epsilon>"
    using Suc_lessE le_neq_implies_less less_or_eq_imp_le 
    by metis
  then show ?thesis
    using LIMSEQ_def real_norm_def
    by force
qed

fun (in prob_space) rv_seq :: "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'a \<Rightarrow> real list" where
"rv_seq 0 X x = [X 0 x]" |
"rv_seq (Suc n) X x = X (Suc n) x # (rv_seq n X x)"

lemma (in prob_space) rv_seq_length:"length (rv_seq n X x) = Suc n"
proof (induction n)
  case 0
  then show ?case by fastforce
next
  case (Suc m)
  then show ?case using sigma_sets_def by fastforce
qed

subsection\<open>sigma algebras and filtrations extensions\<close>
text\<open>smallest sigma algebra generated by a sequence of random variables up to n\<close>
definition sigma_sequence  :: "nat \<Rightarrow> 'a set \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'b) \<Rightarrow> 'b measure \<Rightarrow> 'a set set" where
"sigma_sequence n X f M = sigma_sets X (\<Union>i\<in>{0..n}. sigma_sets X {(f i) -` A \<inter> X | A. A \<in> sets M})"

lemma inPow:"{f -` A \<inter> X | A. A \<in> sets M} \<subseteq> Pow X"
  by blast

lemma sigma_variable_subalgebra:
  fixes X :: "'a measure" 
    and f :: "'a \<Rightarrow> 'b" 
    and M :: "'b measure"
  assumes "f \<in> measurable X M"
  shows "sigma_sets (space X) {f -` A \<inter> (space X) | A. A\<in>sets M} \<subseteq> sets X"
    "sigma_sets (space X) {f -` A \<inter> (space X) | A. A \<in> sets M} \<subseteq> Pow (space X)"
proof -
  show "sigma_sets (space X) {f -` A \<inter> (space X) | A. A\<in>sets M} \<subseteq> sets X"
    using assms measurable_sets mem_Collect_eq sets.sigma_sets_subset subsetI
    by (smt (verit, best))
  then show "sigma_sets (space X) {f -` A \<inter> (space X) | A. A \<in> sets M} \<subseteq> Pow (space X)"
    using sets.space_closed subset_trans
    by fast
qed

lemma sigma_sequence_0:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
  assumes "f 0 \<in> measurable X M"
  shows "sigma_sequence 0 (space X) f M 
    = sigma_sets (space X) {f 0 -` A \<inter> (space X) | A. A \<in> sets M}"
proof -
  have "sigma_sequence 0 (space X) f M = sigma_sets (space X) (\<Union>i\<in>{0..0}. 
      sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M})"
    using sigma_sequence_def 
    by metis
  then have "sigma_sequence 0 (space X) f M = sigma_sets (space X) 
    (sigma_sets (space X) {(f 0) -` A \<inter> (space X) | A. A \<in> sets M})"
    by auto
  then show ?thesis
    using sigma_sets_sigma_sets_eq inPow [where ?X="space X" and ?f="f 0" and ?M="M"]
    by blast
qed

lemma sigma_sequence_subsets:
  fixes X :: "'a set" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
    and n :: nat
  shows "sigma_sequence n X f M \<subseteq> sigma_sequence (Suc n) X f M"
proof -
  have "(\<Union>i\<in>{0..n}. sigma_sets X {(f i) -` A \<inter> X | A. A \<in> sets M}) 
    \<subseteq> (\<Union>i\<in>{0..Suc n}. sigma_sets X {(f i) -` A \<inter> X | A. A \<in> sets M})"
    by force
  then show ?thesis
    by (simp add: sigma_sequence_def sigma_sets_subseteq)
qed

lemma sigma_sequence_subalgebra:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
    and n :: nat
  assumes "\<forall>n. f n \<in> measurable X M"
  shows "sigma_sequence n (space X) f M \<subseteq> sets X"
proof - 
  have "(\<Union>i\<in>{0..n}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M}) \<subseteq> sets X"
  proof (induction n)
    case 0
    then have "(\<Union>i\<in>{0..0}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M}) 
        = sigma_sets (space X) {(f 0) -` A \<inter> (space X) | A. A \<in> sets M}"
      by auto
    then show ?case
      using assms sigma_variable_subalgebra(1) 
      by blast
  next
    case (Suc m)
    then have "(\<Union>i\<in>{0..Suc m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M}) = 
        (\<Union>i\<in>{0..m}\<union>{Suc m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M})"
      using atLeast0_atMost_Suc 
      by force
    then have 0:"(\<Union>i\<in>{0..Suc m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M}) = 
        (\<Union>i\<in>{0..m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M})
        \<union> sigma_sets (space X) {f (Suc m) -` A \<inter> (space X) | A. A \<in> sets M}"
      by blast
    {fix a :: "'a set"
      assume "a\<in>(\<Union>i\<in>{0..Suc m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M})"
      then have 1:"a \<in> (\<Union>i\<in>{0..m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M}) 
          \<or> a \<in> sigma_sets (space X) {f (Suc m) -` A \<inter> (space X) | A. A \<in> sets M}"
        using 0 
        by blast
      then have "a\<in>sets X"
      proof (cases "a\<in>(\<Union>i\<in>{0..m}. sigma_sets (space X) {(f i) -` A \<inter> (space X) | A. A \<in> sets M})")
        case True
        then show ?thesis
          using Suc
          by fast
      next
        case False
        then have "a\<in>sigma_sets (space X) {f (Suc m) -` A \<inter> (space X) | A. A \<in> sets M}"
          using 1 
          by argo
        then show ?thesis
          using assms sigma_variable_subalgebra 
          by blast
      qed}
    then show ?case 
      by blast
  qed
  then show ?thesis
    by (simp add: sets.sigma_sets_subset sigma_sequence_def)
qed

lemma sigma_sets_sigma_sequence:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
    and n :: nat
  assumes "\<forall>n. f n \<in> measurable X M"
  shows "sigma_sets (space X) (sigma_sequence n (space X) f M) = sigma_sequence n (space X) f M"
proof -
  have "sigma_sequence n (space X) f M \<subseteq> Pow (space X)"
    using sigma_sequence_subalgebra assms sets.space_closed 
    by blast
  then show ?thesis
    using sigma_sequence_def sigma_sets_mono sigma_sets_superset_generator subset_antisym
    by (metis (no_types, lifting))
qed
    
text\<open>filtration created by sequence of random variables\<close>
definition filtration_sequence :: "nat \<Rightarrow> 'a measure \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'b) \<Rightarrow> 'b measure \<Rightarrow> 'a measure" 
  where
"filtration_sequence n X f M = measure_of (space X) (sigma_sequence n (space X) f M) (emeasure X)"

lemma filtration_sequence_filtration:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
  assumes "\<forall>n. f n \<in> measurable X M"
  shows "filtration (space X) (\<lambda>n. filtration_sequence n X f M)"
        "\<forall>n. subalgebra X (filtration_sequence n X f M)"
        "\<forall>i. sets (filtration_sequence i X f M) = sigma_sequence i (space X) f M"
  unfolding filtration_def subalgebra_def
proof -
  have space:"(\<forall>i. space (filtration_sequence i X f M) = space X)" 
    using filtration_sequence_def space_measure_of_conv
    by metis
  have "\<forall>i. sigma_sequence i (space X) f M \<subseteq> Pow (space X)"
    using sigma_sequence_subalgebra assms sets.space_closed 
    by blast
  then show 0:"\<forall>i. sets (filtration_sequence i X f M) = sigma_sequence i (space X) f M"
    using sets_measure_of_conv sigma_sets_sigma_sequence assms filtration_sequence_def
    by metis
  then have subalg:"\<forall>i. sets (filtration_sequence i X f M) \<subseteq> sets X"
    using assms sigma_sequence_subalgebra 
    by blast
  have 1:"\<forall>i. sets (filtration_sequence i X f M) \<subseteq> sets (filtration_sequence (Suc i) X f M)"
    using sigma_sequence_subsets 0 
    by blast
  {fix n :: nat
    have "\<forall>i. sets (filtration_sequence i X f M) \<subseteq> sets (filtration_sequence (i+n) X f M)"
    proof (induction n)
      case 0 
      then show ?case 
        by simp
    next
      case (Suc m)
      then show ?case
        using 1 
        by auto
    qed}
  then have "\<forall>i j. i \<le> j 
    \<longrightarrow> sets (filtration_sequence i X f M) \<subseteq> sets (filtration_sequence j X f M)"
    using le_iff_add
    by metis
  then show "(\<forall>i. space (filtration_sequence i X f M) = space X) \<and>
    (\<forall>i j. i \<le> j \<longrightarrow> sets (filtration_sequence i X f M) \<subseteq> sets (filtration_sequence j X f M))"
    using space 
    by blast
  then show "\<forall>n. space (filtration_sequence n X f M) = space X 
    \<and> sets (filtration_sequence n X f M) \<subseteq> sets X"
    using space subalg
    by presburger
qed

lemma filtration_sequence_measure:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and A :: "'a set"
    and M :: "'b measure"
    and n :: nat
  assumes "\<forall>n. f n \<in> measurable X M" "A\<in>sets (filtration_sequence n X f M)"
  shows "emeasure (filtration_sequence n X f M) A = emeasure X A"
proof -
  have 0:"measure_space (space X) (sigma_sets (space X) 
      (sigma_sequence n (space X) f M)) (emeasure X)"
    using assms filtration_sequence_filtration(2,3) measure_space_def sub_measure_space 
      sigma_sets_sigma_sequence assms(1)
    by metis
  then have "A \<in> sigma_sets (space X) (sigma_sequence n (space X) f M)"
    using assms filtration_sequence_filtration(3) 
    by blast
  then show ?thesis
    using filtration_sequence_def 0 emeasure_measure_of_conv
    by (metis (no_types, lifting))
qed

lemma filtration_sequence_measurable:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
    and n m :: nat
  assumes "\<forall>n. f n \<in> measurable X M" "n \<le> m"
  shows "f n \<in> measurable (filtration_sequence m X f M) M"
  unfolding measurable_def
proof -
  have "space (filtration_sequence m X f M) = space X"
    using assms(1) filtration_sequence_filtration(2) subalgebra_def
    by metis
  then have 0:"f n \<in> space (filtration_sequence m X f M) \<rightarrow> space M"
    using assms(1) measurable_def
    by fast
  then have "\<forall>y\<in>sets M. f n -` y \<inter> (space X) \<in> sets (filtration_sequence m X f M)"
  proof -
    have 1:"sets (filtration_sequence m X f M) = sigma_sequence m (space X) f M"
      by (simp add: assms(1) filtration_sequence_filtration(3))
    then have "\<forall>y\<in>sets M. f n -` y \<inter> (space X) 
      \<in> sigma_sets (space X) {f n -` A \<inter> (space X) |A. A \<in> sets M}"
      by blast
    then have "\<forall>y\<in>sets M. f n -` y \<inter> (space X) 
      \<in> (\<Union>i\<in>{0..m}. sigma_sets (space X) {f i -` A \<inter> (space X) |A. A \<in> sets M})"
      using assms(2)
      by fastforce
    then have "\<forall>y\<in>sets M. f n -` y \<inter> (space X) \<in> sigma_sets (space X) 
      (\<Union>i\<in>{0..m}. (sigma_sets (space X) {f i -` A \<inter> (space X) |A. A \<in> sets M}))"
      by fast
    then show ?thesis
      using 1 sigma_sequence_def
      by blast
  qed
  then show "f n
    \<in> {fa \<in> space (filtration_sequence m X f M) \<rightarrow> space M.
        \<forall>y\<in>sets M. fa -` y \<inter> space (filtration_sequence m X f M) 
        \<in> sets (filtration_sequence m X f M)}"
    using 0 \<open>space (filtration_sequence m X f M) = space X\<close> 
    by fastforce
qed

lemma filtration_sequence_nested:
  fixes X :: "'a measure" 
    and f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" 
    and M :: "'b measure"
    and n m :: nat
  assumes "\<forall>n. f n \<in> measurable X M" "n \<le> m"
  shows "subalgebra (filtration_sequence m X f M) (filtration_sequence n X f M)"
proof -
  have "filtration (space X) (\<lambda>n. filtration_sequence n X f M)"
    by (simp add: assms(1) filtration_sequence_filtration(1))
  then show ?thesis
    by (simp add: assms(2) filtration_def subalgebra_def)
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

lemma real_cond_exp_eq_c:
  fixes r :: real and f :: "'a \<Rightarrow> real"
  assumes "sigma_finite_subalgebra M F" "AE x in M. f x = r" "integrable M f"
  shows "AE x in M. real_cond_exp M F f x = r"
proof -
  have "AE x in M. f x \<ge> r \<and> f x \<le> r" 
    using assms(2)
    by fast
  then have "(AE x in M. real_cond_exp M F f x \<ge> r) \<and> (AE x in M. real_cond_exp M F f x \<le> r)"
    using assms sigma_finite_subalgebra.real_cond_exp_ge_c 
      sigma_finite_subalgebra.real_cond_exp_le_c eventually_conj_iff
    by (metis (full_types))
  then have "AE x in M. real_cond_exp M F f x \<ge> r \<and> real_cond_exp M F f x \<le> r"
    by auto
  then show ?thesis
    by fastforce
qed

lemma (in finite_measure) real_cond_exp_Suc_r_imp_AE_geq_tst:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real" and r :: real and F :: "nat \<Rightarrow> 'a measure"
  assumes fint:"\<forall>n. integrable M (f n)" and
    fexp:"\<forall>n. AE x in M. real_cond_exp M (F n) (f n) x = r" and
    Ffilt:"filtration (space M) F" and
    SFAF:"\<forall>n. sigma_finite_subalgebra M (F n)"
  shows "\<forall>n. \<forall>k\<ge>n. AE x in M. (real_cond_exp M (F n) (f k)) x = r"
proof -
  have rmes:"(\<lambda>x. r) \<in> borel_measurable M"
    by simp
  have fmes:"\<forall>n. f n \<in> borel_measurable M"
    using fint 
    by blast
  have SAF:"\<forall>n. subalgebra M (F n)"
    using SFAF sigma_finite_subalgebra.subalg
    by fast
  have "\<forall>n. \<forall>k\<ge>n. sets (F n) \<subseteq> sets (F k)
              \<and> space (F n) = space (F k)"
    using filtration_def Ffilt
    by fastforce
  then have "\<forall>n. \<forall>k\<ge>n. subalgebra (F k) (F n)"
    using subalgebra_def 
    by fast
  then have 99:"\<forall>n. \<forall>k\<ge>n. AE x in M. 
    real_cond_exp M (F n) (real_cond_exp M (F k) (f k)) x 
    = real_cond_exp M (F n) (f k) x"
    using sigma_finite_subalgebra.real_cond_exp_nested_subalg SFAF SAF fint 
    by blast
  {fix n k :: nat
    assume "k\<ge>n"
    have 0:"AE x in M. real_cond_exp M (F n) (\<lambda>x. r) x 
      = real_cond_exp M (F n) (f k) x"
    proof -
      have 9999:"real_cond_exp M (F k) (f k) \<in> borel_measurable M"
        using fmes 
        by fastforce
      have 999:"AE x in M. real_cond_exp M (F k) (f k) x = (\<lambda>x. r) x"
        using fexp 
        by auto
      have 99999:"AE x in M. real_cond_exp M (F n)
               (real_cond_exp M (F k) (f k)) x =
              real_cond_exp M (F n) (f k) x"
        using \<open>k\<ge>n\<close> 99 
        by blast
      have "AE x in M. real_cond_exp M (F n) (real_cond_exp M (F k) (f k)) x 
              = real_cond_exp M (F n) (\<lambda>x. r) x"
        using 999 9999 SFAF rmes sigma_finite_subalgebra.real_cond_exp_cong 
          [where ?M="M" and ?g="\<lambda>x. r"
          and ?F="F n" 
          and ?f="real_cond_exp M (F k) (f k)"]
        by blast
      then show "AE x in M. real_cond_exp M (F n) (\<lambda>x. r) x =
              real_cond_exp M (F n) (f k) x"
        using 99999
        by force
    qed
    then have "AE x in M. real_cond_exp M (F n) (f k) x = r"
    proof -
      have 1:"AE x in M. real_cond_exp M (F n) (\<lambda>x. r) x = r"
        using real_cond_exp_eq_c SFAF \<open>k\<ge>n\<close>
        by force
      have "AE x in M. (real_cond_exp M (F n) (f k) x
        = real_cond_exp M (F n) (\<lambda>x. r) x)"
        using 0 \<open>k\<ge>n\<close> 
        by force
      then have "AE x in M. (real_cond_exp M (F n) (f k) x = r)"
        using 1 
        by auto
      then show ?thesis
        by force
    qed}
  then have 2:"\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (F n) (f k) x = r"
    by blast
  then show ?thesis
    by blast
qed

lemma (in finite_measure) real_cond_exp_Suc_r_imp_AE_geq:
  fixes f g :: "nat \<Rightarrow> 'a \<Rightarrow> real" and r :: real
  assumes fint:"\<forall>n. integrable M (f n)" and
    gint:"\<forall>n. integrable M (g n)" and
    fexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f (Suc n)) x = r"
  shows "\<forall>n. \<forall>k>n. AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f k)) x = r"
proof -
  have rmes:"(\<lambda>x. r) \<in> borel_measurable M"
    by simp
  have fmes:"\<forall>n. f n \<in> borel_measurable M"
    using fint 
    by blast
  have gmes:"\<forall>n. g n \<in> borel_measurable M"
    using gint
    by blast
  then have SAF:"\<forall>n. subalgebra M (filtration_sequence n M g borel)"
    using filtration_sequence_filtration(2)
    by metis
  then have SFAF:"\<forall>n. sigma_finite_subalgebra M (filtration_sequence n M g borel)"
    unfolding sigma_finite_subalgebra_def
    using finite_measure.sigma_finite_measure finite_measure_axioms finite_measure_restr_to_subalg 
    by metis
  have "filtration (space M) (\<lambda>n. filtration_sequence n M g borel)"
    using gmes filtration_sequence_filtration(1)
    by blast
  then have "\<forall>n. \<forall>k\<ge>n. sets (filtration_sequence n M g borel) 
              \<subseteq> sets (filtration_sequence k M g borel)
              \<and> space (filtration_sequence n M g borel) = space (filtration_sequence k M g borel)"
    using filtration_def 
    by fastforce
  then have "\<forall>n. \<forall>k\<ge>n. subalgebra (filtration_sequence k M g borel) 
        (filtration_sequence n M g borel)"
    using subalgebra_def 
    by fast
  then have 99:"\<forall>n. \<forall>k\<ge>n. AE x in M. 
    real_cond_exp M (filtration_sequence n M g borel) 
    (real_cond_exp M (filtration_sequence k M g borel) (f (Suc k))) x 
    = real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x"
    using sigma_finite_subalgebra.real_cond_exp_nested_subalg SFAF SAF fint 
    by blast
  {fix n k :: nat
    assume "k\<ge>n"
    have 0:"AE x in M. real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x 
      = real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x"
    proof -
      have 9999:"real_cond_exp M (filtration_sequence k M g borel) (f (Suc k)) \<in> borel_measurable M"
        using fmes 
        by fastforce
      have 999:"AE x in M. real_cond_exp M (filtration_sequence k M g borel) (f (Suc k)) x 
        = (\<lambda>x. r) x"
        using fexp 
        by auto
      have 99999:"AE x in M. real_cond_exp M (filtration_sequence n M g borel)
               (real_cond_exp M (filtration_sequence k M g borel) (f (Suc k))) x =
              real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x"
        using \<open>k\<ge>n\<close> 99 
        by blast
      have "AE x in M. real_cond_exp M (filtration_sequence n M g borel) 
          (real_cond_exp M (filtration_sequence k M g borel) (f (Suc k))) x 
              = real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x"
        using 999 9999 SFAF rmes sigma_finite_subalgebra.real_cond_exp_cong 
          [where ?M="M" and ?g="\<lambda>x. r"
          and ?F="filtration_sequence n M g borel" 
          and ?f="real_cond_exp M (filtration_sequence k M g borel) (f (Suc k))"]
        by blast
      then show "AE x in M. real_cond_exp M (filtration_sequence n M g borel)
               (\<lambda>x. r) x =
              real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x"
        using 99999
        by force
    qed
    then have "AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x = r"
    proof -
      have 1:"AE x in M. real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x = r"
        using real_cond_exp_eq_c SFAF \<open>k\<ge>n\<close>
        by force
      have "AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x
        = real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x)"
        using 0 \<open>k\<ge>n\<close> 
        by force
      then have "AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f (Suc k)) x
        = r)"
        using 1 
        by auto
      then show ?thesis
        by force
    qed}
  then have 2:"\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (filtration_sequence n M g borel) 
    (f (Suc k)) x = r"
    by blast
  then show ?thesis
  proof -
    {fix n k :: nat
      assume "k>n"
      then obtain j where "j\<ge>n \<and> k = Suc j"
        by (meson Nat.lessE less_or_eq_imp_le)
      then have "AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f k) x = r"
        using 2 
        by blast}
    then show ?thesis
      by blast
  qed
qed

lemma (in finite_measure) real_cond_exp_Suc_r_imp_AE_geq_2:
  fixes f g :: "nat \<Rightarrow> 'a \<Rightarrow> real" and r :: real
  assumes fint:"\<forall>n. integrable M (f n)" and
    gint:"\<forall>n. integrable M (g n)" and
    fexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f n) x = r"
  shows "\<forall>n. \<forall>k\<ge>n. AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f k)) x = r"
proof -
  have rmes:"(\<lambda>x. r) \<in> borel_measurable M"
    by simp
  have fmes:"\<forall>n. f n \<in> borel_measurable M"
    using fint 
    by blast
  have gmes:"\<forall>n. g n \<in> borel_measurable M"
    using gint
    by blast
  then have SAF:"\<forall>n. subalgebra M (filtration_sequence n M g borel)"
    using filtration_sequence_filtration(2)
    by metis
  then have SFAF:"\<forall>n. sigma_finite_subalgebra M (filtration_sequence n M g borel)"
    unfolding sigma_finite_subalgebra_def
    using finite_measure.sigma_finite_measure finite_measure_axioms finite_measure_restr_to_subalg 
    by metis
  have "filtration (space M) (\<lambda>n. filtration_sequence n M g borel)"
    using gmes filtration_sequence_filtration(1)
    by blast
  then have "\<forall>n. \<forall>k\<ge>n. sets (filtration_sequence n M g borel) 
                \<subseteq> sets (filtration_sequence k M g borel)
              \<and> space (filtration_sequence n M g borel) = space (filtration_sequence k M g borel)"
    using filtration_def 
    by fastforce
  then have "\<forall>n. \<forall>k\<ge>n. 
    subalgebra (filtration_sequence k M g borel) (filtration_sequence n M g borel)"
    using subalgebra_def 
    by fast
  then have 99:"\<forall>n. \<forall>k\<ge>n. AE x in M. 
    real_cond_exp M (filtration_sequence n M g borel) 
    (real_cond_exp M (filtration_sequence k M g borel) (f k)) x 
    = real_cond_exp M (filtration_sequence n M g borel) (f k) x"
    using sigma_finite_subalgebra.real_cond_exp_nested_subalg SFAF SAF fint 
    by blast
  {fix n k :: nat
    assume "k\<ge>n"
    have 0:"AE x in M. real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x 
      = real_cond_exp M (filtration_sequence n M g borel) (f k) x"
    proof -
      have 9999:"real_cond_exp M (filtration_sequence k M g borel) (f k) \<in> borel_measurable M"
        using fmes 
        by fastforce
      have 999:"AE x in M. real_cond_exp M (filtration_sequence k M g borel) (f k) x = (\<lambda>x. r) x"
        using fexp 
        by auto
      have 99999:"AE x in M. real_cond_exp M (filtration_sequence n M g borel)
               (real_cond_exp M (filtration_sequence k M g borel) (f k)) x =
              real_cond_exp M (filtration_sequence n M g borel) (f k) x"
        using \<open>k\<ge>n\<close> 99 
        by blast
      have "AE x in M. real_cond_exp M (filtration_sequence n M g borel) 
              (real_cond_exp M (filtration_sequence k M g borel) (f k)) x 
              = real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x"
        using 999 9999 SFAF rmes sigma_finite_subalgebra.real_cond_exp_cong 
          [where ?M="M" and ?g="\<lambda>x. r"
          and ?F="filtration_sequence n M g borel" 
          and ?f="real_cond_exp M (filtration_sequence k M g borel) (f k)"]
        by blast
      then show "AE x in M. real_cond_exp M (filtration_sequence n M g borel)
               (\<lambda>x. r) x =
              real_cond_exp M (filtration_sequence n M g borel) (f k) x"
        using 99999
        by force
    qed
    then have "AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f k) x = r"
    proof -
      have 1:"AE x in M. real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x = r"
        using real_cond_exp_eq_c SFAF \<open>k\<ge>n\<close>
        by force
      have "AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f k) x
        = real_cond_exp M (filtration_sequence n M g borel) (\<lambda>x. r) x)"
        using 0 \<open>k\<ge>n\<close> 
        by force
      then have "AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f k) x
        = r)"
        using 1 
        by auto
      then show ?thesis
        by force
    qed}
  then have 2:"\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f k) x = r"
    by blast
  then show ?thesis
  proof -
    {fix n k :: nat
      assume "k\<ge>n"
      then obtain j where "j\<ge>n \<and> k = j"
        by (meson Nat.lessE less_or_eq_imp_le)
      then have "AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f k) x = r"
        using 2 
        by blast}
    then show ?thesis
      by blast
  qed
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

primrec counting :: "'a list \<Rightarrow> nat list" where
"counting [] = []" |
"counting (x#xs) = counting xs@[length xs+1]"

lemma countlen:"length (counting A) = length A"
proof (induction A)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case by simp
qed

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

lemma countingcorrect:"\<forall>i\<in>{0..<length A}. (counting A)!i=i+1"
proof -
  have "rev (counting []) = []"
    by simp
  have 1:"\<And>x xs. rev (counting (x#xs)) = (length xs+1)#(rev (counting xs))"
    by simp
  show ?thesis
  proof (induction A)
    case Nil
    then show ?case by simp
  next
    case (Cons x xs)
    then have "\<forall>i\<in>{0..<length xs}. (counting xs) ! i = i+1"
      by blast
    then have "counting (x#xs) = (counting xs) @ [length xs+1]"
      by auto
    then have "\<forall>i\<in>{0..<length xs}. (counting (x#xs))!i = (counting xs)!i"
    proof -
      have "\<forall>i<length xs. (counting (x#xs))!i = (counting xs)!i"
        using \<open>counting (x#xs) = (counting xs) @ [length xs+1]\<close>
        by (simp add: countlen nth_append)
      then have "\<And>i. i<length xs \<Longrightarrow> i\<in>{0..length xs}"
        by auto
      then show ?thesis
        using \<open>\<forall>i<length xs. (counting (x#xs))!i = (counting xs)!i\<close>
        by auto
    qed
    then have "(counting (x#xs))!(length xs) = length xs+1"
      using \<open>counting (x#xs) = counting xs@[length xs+1]\<close> countlen nth_append_length
      by metis
    then have "\<forall>i. i=length xs \<longrightarrow> (counting (x#xs))!i = i+1"
      by blast
    then have "\<forall>i\<in>{0..<length xs}\<union>{length xs}. counting (x#xs)!i = i+1"
      using \<open>\<forall>i\<in>{0..<length xs}. (counting (x#xs))!i = (counting xs)!i\<close> Cons
      by auto
    then have "{0..<length xs}\<union>{length xs} = {0..<Suc (length xs)}"
      by force
    then have "{0..<length xs}\<union>{length xs} = {0..<length (x#xs)}"
      by force
    then show "\<forall>i\<in>{0..<length (x#xs)}. counting (x#xs)!i = i+1"
      using \<open>\<forall>i\<in>{0..<length xs}\<union>{length xs}. counting (x#xs)!i = i+1\<close>
      by blast
  qed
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

lemma sum_shift_equiv:
  fixes a b n :: nat and f :: "nat \<Rightarrow> real"
  assumes "\<forall>i\<in>{a..b+a}. f i = f (i-a)"
  shows "(\<Sum>i\<in>{a..b+a}. f i) = (\<Sum>i\<in>{0..b}. f i)"
proof (insert assms, induction b)
  case 0
  then have "(\<Sum>i\<in>{a..a+0}. f i) = f a"
    by fastforce
  then have "(\<Sum>i\<in>{a..a+0}. f i) = f 0"
    using assms 
    by force
  then show ?case 
    by auto
next
  case (Suc c)
  then have "\<forall>i\<in>{a..a+c}. f i = f (i-a)"
    by simp
  then have "(\<Sum>i\<in>{a..a+c}. f i) = (\<Sum>i\<in>{0..c}. f i)"
    using Suc
    by (metis add.commute)
  then have "(\<Sum>i\<in>{a..a+Suc c}. f i) = (\<Sum>i\<in>{0..c}. f i) + f (a+Suc c)"
    by auto
  then have "(\<Sum>i\<in>{a..a+Suc c}. f i) = (\<Sum>i\<in>{0..c}. f i) + f (Suc c)"
    using Suc(2)
    by force
  then show ?case
    using add.commute
    by (metis sum.atLeast0_atMost_Suc)
qed

lemma UN_shift:
  fixes a b :: nat and f :: "nat \<Rightarrow> 'a set"
  shows "(\<Union>i\<in>{a..b+a}. f i) = (\<Union>i\<in>{0..b}. f (i+a))"
  using image_add_atLeastAtMost' image_image plus_nat.add_0
  by metis

lemma image_add_atLeast':
  fixes i k :: nat
  shows "(\<lambda>n. n+k) ` {i..} = {i+k..}"
  by (simp add: add.commute [of _ k])

lemma UNION_shift:
  fixes a :: nat and f :: "nat \<Rightarrow> 'a set"
  shows "(\<Union>i\<in>{a..}. f i) = (\<Union>i\<in>{0..}. f (i+a))"
  using image_add_atLeast' image_image plus_nat.add_0 Nat.add_0_right
  by metis

lemma UN_shift_equiv:
  fixes a b :: nat and f g :: "nat \<Rightarrow> 'a set"
  assumes "\<forall>i\<in>{a..b+a}. f i = g (i-a)"
  shows "(\<Union>i\<in>{a..b+a}. f i) = (\<Union>i\<in>{0..b}. g i)"
proof -
  {fix x :: 'a
    have "x\<in>(\<Union>i\<in>{a..b+a}. f i) \<longrightarrow> x\<in>(\<Union>i\<in>{0..b}. g i)"
      using assms 
      by fastforce
    {assume "x\<in>(\<Union>i\<in>{0..b}. g i)"
      then obtain i where i_defn:"i\<in>{0..b} \<and> x \<in> g i"
        by blast
      then have "x\<in>f (i+a)"
        using assms
        by simp
      then have "x\<in>(\<Union>i\<in>{a..b+a}. f i)"
        using i_defn
        by auto}
    then have "x\<in>(\<Union>i\<in>{0..b}. g i) \<longrightarrow> x\<in>(\<Union>i\<in>{a..b+a}. f i)"
      by blast
    then have "(x\<in>(\<Union>i\<in>{0..b}. g i)) = (x\<in>(\<Union>i\<in>{a..b+a}. f i))"
      using \<open>x\<in>(\<Union>i\<in>{a..b+a}. f i) \<longrightarrow> x\<in>(\<Union>i\<in>{0..b}. g i)\<close>
      by blast}
  then show ?thesis
    by fast
qed

lemma UNION_shift_equiv:
  fixes a :: nat and f g :: "nat \<Rightarrow> 'a set"
  assumes "\<forall>i\<in>{a+b..}. f i = g (i-a)"
  shows "(\<Union>i\<in>{a+b..}. f i) = (\<Union>i\<in>{b..}. g i)"
proof -
  {fix x :: 'a
    have "x\<in>(\<Union>i\<in>{a+b..}. f i) \<longrightarrow> x\<in>(\<Union>i\<in>{b..}. g i)"
      using assms 
      by auto
    {assume "x\<in>(\<Union>i\<in>{b..}. g i)"
      then obtain i where i_defn:"i\<in>{b..} \<and> x\<in> g i"
        by blast
      then have "x\<in>f (i+a)"
        using assms
        by auto
      then have "x\<in>(\<Union>i\<in>{a+b..}. f i)"
        using i_defn 
        by auto}
    then have "x\<in>(\<Union>i\<in>{b..}. g i) \<longrightarrow> x\<in>(\<Union>i\<in>{a+b..}. f i)"
      by blast
    then have "(x\<in>(\<Union>i\<in>{b..}. g i)) = (x\<in>(\<Union>i\<in>{a+b..}. f i))"
      using \<open>x\<in>(\<Union>i\<in>{a+b..}. f i) \<longrightarrow> x\<in>(\<Union>i\<in>{b..}. g i)\<close>
      by blast}
  then show ?thesis
    by fast
qed

lemma sum_sum_nat:
  fixes n m :: nat and g h :: "nat \<Rightarrow> real"
  shows "(\<Sum>i\<in>{0..n}. (\<Sum>j\<in>{0..m}. (g i) * (h j))) 
    = (\<Sum>i\<in>{0..((Suc n)*(Suc m))-1}. (g (i div (Suc m))) * (h (i mod (Suc m))))"
proof (induction n)
  case 0
  then show ?case
    by auto+
next
  case (Suc k)
  then have 0:"(\<Sum>i\<in>{0..Suc k}. (\<Sum>j\<in>{0..m}. (g i) * (h j)))
    = (\<Sum>i\<in>{0..((Suc k)*(Suc m))-1}. (g (i div (Suc m))) * (h (i mod (Suc m))))
      + (\<Sum>j\<in>{0..m}. (g (Suc k)) * (h j))"
    by auto
  have 2:"{0..(Suc (Suc k))*(Suc m)-1} = {0..((Suc k)*(Suc m))-1}
        \<union>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}
      \<and> {0..((Suc k)*(Suc m))-1}\<inter>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1} = {}
      \<and> finite {0..((Suc k)*(Suc m))-1} \<and> finite {(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}"
    by auto
  have "\<And>i. i\<ge>(Suc k)*(Suc m) \<and> i\<le>(Suc (Suc k))*(Suc m)-1 \<Longrightarrow> i div (Suc m) = Suc k"
    using less_eq_div_iff_mult_less_eq less_mult_imp_div_less
      Suc_pred' le_imp_less_Suc le_less_Suc_eq mult_pos_pos zero_less_Suc
    by metis
  then have "\<forall>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. i div (Suc m) = Suc k"
    by fastforce
  then have "\<And>i. i\<ge>(Suc k)*(Suc m) \<and> i\<le>(Suc (Suc k))*(Suc m)-1 
    \<Longrightarrow> i mod (Suc m) = i - (Suc k)*(Suc m)"
    using modulo_nat_def 
    by presburger
  then have "\<forall>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
      i mod (Suc m) = (i - (Suc k)*(Suc m)) mod (Suc m)"
    by fastforce
  then have "\<forall>i\<in>{(Suc k)*(Suc m)..m+(Suc k)*(Suc m)}. i mod (Suc m) 
      = (i - (Suc k)*(Suc m)) mod (Suc m)"
    by auto
  then have 1:"\<forall>i\<in>{(Suc k)*(Suc m)..m+(Suc k)*(Suc m)}. 
        (\<lambda>x. (g (Suc k)) * (h (x mod (Suc m)))) i 
      = (\<lambda>x. (g (Suc k)) * (h (x mod (Suc m)))) (i - (Suc k)*(Suc m))"
    by presburger
  then have "(\<Sum>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
        (g (i div (Suc m))) * (h (i mod (Suc m))))
      = (\<Sum>j\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
        (g (Suc k)) * (h ((j - (Suc k)*(Suc m)) mod (Suc m))))"
    using \<open>\<forall>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. i div (Suc m) = Suc k\<close>
    by fastforce
  then have "(\<Sum>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
        (g (i div (Suc m))) * (h (i mod (Suc m))))
      = (\<Sum>j\<in>{(Suc k)*(Suc m)..(Suc k)*(Suc m)+m}. 
        (g (Suc k)) * (h ((j - (Suc k)*(Suc m)) mod (Suc m))))"
    using Nat.add_diff_assoc2 Nat.le_imp_diff_is_add diff_add_inverse le_add1 mult_Suc plus_1_eq_Suc
    by (metis (no_types, lifting))
  then have "(\<Sum>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
        (g (i div (Suc m))) * (h (i mod (Suc m))))
      = (\<Sum>j\<in>{0..m}. (g (Suc k)) * (h (j mod (Suc m))))"
    using 1 sum_shift_equiv add.commute sum_mono
    by (smt (verit, best))
  then have "(\<Sum>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
        (g (i div (Suc m))) * (h (i mod (Suc m))))
      = (\<Sum>j\<in>{0..m}. (g (Suc k)) * (h j))"
    by simp
  then have "(\<Sum>i\<in>{0..Suc k}. (\<Sum>j\<in>{0..m}. (g i) * (h j)))
    = (\<Sum>i\<in>{0..((Suc k)*(Suc m))-1}. (g (i div (Suc m))) * (h (i mod (Suc m))))
      + (\<Sum>i\<in>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. (g (i div (Suc m))) * (h (i mod (Suc m))))"
    using 0  
    by presburger
  then have "(\<Sum>i\<in>{0..Suc k}. (\<Sum>j\<in>{0..m}. (g i) * (h j)))
    = (\<Sum>i\<in>{0..((Suc k)*(Suc m))-1}\<union>{(Suc k)*(Suc m)..(Suc (Suc k))*(Suc m)-1}. 
        (g (i div (Suc m))) * (h (i mod (Suc m))))"
    using 2 sum.union_disjoint
    by (metis (no_types, lifting))
  then show ?case
    using 2 
    by presburger
qed

lemma sum_sum_nat_fun:
  fixes n m :: nat and g h :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  shows "\<forall>y. (\<Sum>i\<in>{0..n}. (\<Sum>j\<in>{0..m}. (g i y) * (h j y))) 
    = (\<Sum>i\<in>{0..((Suc n)*(Suc m))-1}. (g (i div (Suc m)) y) * (h (i mod (Suc m)) y))"
proof -
  {fix y :: 'a
    have "(\<Sum>i\<in>{0..n}. (\<Sum>j\<in>{0..m}. (g i y) * (h j y))) 
    = (\<Sum>i\<in>{0..((Suc n)*(Suc m))-1}. (g (i div (Suc m)) y) * (h (i mod (Suc m)) y))"
      using sum_sum_nat
      by simp}
  then show ?thesis
    by blast
qed

lemma prod_list_shift:
  fixes A B :: "real list" and a b :: nat
  assumes "\<forall>i\<in>{a..a+b}. A!i = B!(i-a)"
  shows "(\<Prod>i\<in>{a..a+b}. A!i) = (\<Prod>i\<in>{0..b}. B!i)"
proof (insert assms, induction b)
  case 0
  then show ?case 
    by force
next
  case (Suc n)
  then have "\<forall>i\<in>{a..a+n}. A!i=B!(i-a)"
    by auto
  then have "(\<Prod>i\<in>{a..a+Suc n}. A!i) = (\<Prod>i\<in>{a..a+n}. A!i) * A!(a+Suc n)"
    by fastforce
  then have "(\<Prod>i\<in>{a..a+Suc n}. A!i) = (\<Prod>i\<in>{0..n}. B!i) * A!(a+Suc n)"
    using \<open>\<forall>i\<in>{a..a+n}. A!i=B!(i-a)\<close> Suc 
    by presburger
  then have "(\<Prod>i\<in>{a..a+Suc n}. A!i) = (\<Prod>i\<in>{0..n}. B!i) * B!(Suc n)"
    using Suc 
    by simp
  then show ?case 
    by force
qed

lemma prod_list_comm:
  fixes A B :: "real list"
  assumes "length A > 0" "length B > 0"
  shows "(\<Prod>i\<in>{0..length (A@B)-1}. (A@B)!i) = (\<Prod>i\<in>{0..length (B@A)-1}. (B@A)!i)"
proof -
  have 1:"finite {0..length A-1} \<and> finite {length A..length A + length B-1} 
    \<and> finite {0..length B-1} \<and> finite {length B..length B + length A-1}"
    by blast
  have 2:"{0..length A-1}\<union>{length A..length A+length B-1} = {0..length (A@B)-1}
    \<and>{0..length B-1}\<union>{length B..length B+length A-1} = {0..length (B@A)-1}"
    by fastforce
  have 3:"{0..length A-1}\<inter>{length A..length A+length B-1}={}
    \<and> {0..length B-1}\<inter>{length B..length B+length A-1}={}"
    using assms 
    by force
  then have 4:"(\<Prod>i\<in>{0..length (A@B)-1}. (A@B)!i) 
      = (\<Prod>i\<in>{0..length A-1}. (A@B)!i) * (\<Prod>i\<in>{length A..length A + length B-1}. (A@B)!i)"
    using 1 2 3 prod.union_disjoint
    by metis
  then have "\<forall>i\<in>{0..length A-1}. (A@B)!i = A!i"
    using assms One_nat_def Suc_pred atLeastAtMost_iff le_imp_less_Suc nth_append
    by metis
  then have 5:"(\<Prod>i\<in>{0..length A-1}. (A@B)!i) = (\<Prod>i\<in>{0..length A-1}. A!i)"
    by fastforce
  then have "\<forall>i\<in>{length A..length A + length B-1}. (A@B)!i = B!(i-length A)"
    by (meson atLeastAtMost_iff linorder_not_less nth_append)
  then have 6:"(\<Prod>i\<in>{length A..length A + length B-1}. (A@B)!i) = (\<Prod>i\<in>{0..length B-1}. B!i)"
    using prod_list_shift One_nat_def Suc_pred add_Suc_right assms(2) diff_Suc_Suc diff_zero
    by (smt (verit, del_insts))
  then have "(\<Prod>i\<in>{0..length (A@B)-1}. (A@B)!i) 
      = (\<Prod>i\<in>{0..length A-1}. A!i) * (\<Prod>i\<in>{0..length B-1}. B!i)"
    using 4 5 
    by presburger
  then have 7:"(\<Prod>i\<in>{0..length (A@B)-1}. (A@B)!i) 
      = (\<Prod>i\<in>{0..length B-1}. B!i) * (\<Prod>i\<in>{0..length A-1}. A!i)"
    by argo
  then have 8:"(\<Prod>i\<in>{0..length (A@B)-1}. (A@B)!i) 
      = (\<Prod>i\<in>{0..length B-1}. B!i) * (\<Prod>i\<in>{length B..length B + length A-1}. (B@A)!i)"
  proof -
    have "\<forall>i\<in>{length B..length B + length A-1}. (B@A)!i = A!(i-length B)"
      by (meson atLeastAtMost_iff linorder_not_less nth_append)
    then have "(\<Prod>i\<in>{length B..length B + length A-1}. (B@A)!i) = (\<Prod>i\<in>{0..length A-1}. A!i)"
      using prod_list_shift One_nat_def Suc_pred add_Suc_right assms(1) diff_Suc_Suc diff_zero
      by (smt (verit, del_insts))
    then show ?thesis
      using 7 
      by presburger
  qed
  then have "\<forall>i\<in>{0..length B-1}. (B@A)!i = B!i"
    using assms One_nat_def Suc_pred atLeastAtMost_iff le_imp_less_Suc nth_append
    by metis
  then have "(\<Prod>i\<in>{0..length (A@B)-1}. (A@B)!i) 
      = (\<Prod>i\<in>{0..length B-1}. (B@A)!i) * (\<Prod>i\<in>{length B..length B + length A-1}. (B@A)!i)"
    using 8 
    by fastforce
  then show ?thesis
    using 1 2 3 prod.union_disjoint
    by metis
qed

lemma prod_mult:
  fixes A :: "real list" and a :: real
  assumes "length A > 0"
  shows "a * (\<Prod>i\<in>{0..length A-1}. A!i) = (\<Prod>i\<in>{0..length A}. (A@[a])!i)"
proof -
  have 1:"finite {0..length A-1} \<and> finite {length A..length A}"
    by blast
  have 2:"{0..length A-1}\<union>{length A..length A} = {0..length A}"
    by fastforce
  have 3:"{0..length A-1}\<inter>{length A..length A}={}"
  proof -
    have "length A \<notin> {0..length A-1}"
      using assms 
      by presburger
    have "{length A..length A} = {length A}"
      by force
    then show ?thesis
      using \<open>length A \<notin> {0..length A-1}\<close>
      by auto
  qed
  then have "(\<Prod>i\<in>{0..length A-1}. (A@[a])!i) * (\<Prod>i\<in>{length A..length A}. (A@[a])!i)
    = (\<Prod>i\<in>{0..length A}. (A@[a])!i)"
    using 1 2 3 prod.union_disjoint
    by metis
  then have 4:"(\<Prod>i\<in>{0..length A-1}. (A@[a])!i) * a
    = (\<Prod>i\<in>{0..length A}. (A@[a])!i)"
    by fastforce
  then have "\<forall>i\<le>length A-1. (A@[a])!i = A!i"
    using nth_append assms diff_diff_cancel diff_less less_imp_diff_less zero_less_one
    by metis
  then have "\<forall>i\<in>{0..length A-1}. (A@[a])!i = A!i"
    by simp
  then have "(\<Prod>i\<in>{0..length A-1}. A!i) * a
    = (\<Prod>i\<in>{0..length A}. (A@[a])!i)"
    using 4 
    by fastforce
  then show "a * (\<Prod>i\<in>{0..length A-1}. A!i) = (\<Prod>i\<in>{0..length A}. (A@[a])!i)"
    by argo
qed

lemma prod_mult_Cons:
  fixes A :: "real list" and a :: real
  assumes "length A > 0"
  shows "a * (\<Prod>i\<in>{0..length A-1}. A!i) = (\<Prod>i\<in>{0..length A}. (a#A)!i)"
proof -
  have "(\<Prod>i\<in>{0..length A}. (a#A)!i) = (\<Prod>i\<in>{0..length A}. (A@[a])!i)"
    using prod_list_comm assms One_nat_def add_Suc_right append.right_neutral append_Cons append_Nil 
      diff_Suc_Suc diff_zero length_append length_greater_0_conv list.size(3) list.size(4)
    by (smt (verit, del_insts))
  then show ?thesis
    using prod_mult assms
    by presburger
qed

lemma prod_real_function:
  fixes A :: "'a list" and f :: "'a \<Rightarrow> real" and a b :: nat
  assumes "a+b<length A"
  shows "(\<Prod>i\<in>{a..a+b}. f (A!i)) = (\<Prod>i\<in>{a..a+b}. (map f A)!i)"
  using assms
  by simp

lemma prod_real_list:
  fixes A :: "'a list" and f :: "'a \<Rightarrow> real"
  assumes "length A > 0"
  shows "(\<Prod>i\<in>{0..length A-1}. f (A!i)) = (\<Prod>i\<in>{0..length (map f A)-1}. (map f A)!i)"
proof -
  have "(\<Prod>i\<in>{0..<length A}. f (A!i)) = (\<Prod>i\<in>{0..<length (map f A)}. (map f A)!i)"
    by simp
  then show ?thesis
    using assms
    by (metis atLeastLessThanSuc_atLeastAtMost diff_Suc_1 length_map less_imp_Suc_add)
qed

lemma prod_sgn_value:
  fixes A :: "real list"
  assumes "length A > 0"
  shows "(\<Prod>i\<in>{0..length A-1}. sgn (A!i)) = -1
  \<or> (\<Prod>i\<in>{0..length A-1}. sgn (A!i)) = 1
  \<or> (\<Prod>i\<in>{0..length A-1}. sgn (A!i)) = 0"
proof (insert assms, induction A)
  case Nil
  then show ?case
    by blast
next
  case (Cons a xs)
  then show ?case
  proof (cases "xs = []")
    case True
    then have "(\<Prod>i\<in>{0..length (a#xs)-1}. sgn ((a#xs)!i)) 
      = (\<Prod>i\<in>{0..length (a#[])-1}. sgn ((a#[])!i))"
      by blast
    then have "(\<Prod>i\<in>{0..length (a#xs)-1}. sgn ((a#xs)!i)) = sgn a"
      by auto
    then show ?thesis
      using sgn_real_def
      by metis
  next
    case False
    let ?m = "map sgn xs"
    have "length ?m=length xs \<and> (\<forall>i\<in>{0..length ?m-1}. ?m!i = sgn (xs!i))"
      by (metis False Suc_diff_1 atLeastAtMost_iff le_imp_less_Suc length_greater_0_conv length_map 
          nth_map)
    then have "length ?m=length xs 
        \<and> (\<forall>i\<in>{0..length ((sgn a)#?m)-1}. ((sgn a)#?m)!i = sgn ((a#xs)!i))"
      using atLeastAtMost_iff diff_Suc_1 le_imp_less_Suc length_Cons list.simps(9) nth_map
      by metis
    then have "(\<Prod>i\<in>{0..length xs-1}. sgn (xs!i)) = -1
      \<or> (\<Prod>i\<in>{0..length xs-1}. sgn (xs!i)) = 1
      \<or> (\<Prod>i\<in>{0..length xs-1}. sgn (xs!i)) = 0"
      using False Cons
      by blast
    then have "(\<Prod>i\<in>{0..length (a#xs)-1}. sgn ((a#xs)!i)) 
      = (\<Prod>i\<in>{0..length ((sgn a)#?m)-1}. ((sgn a)#?m)!i)"
      using \<open>length ?m=length xs 
        \<and> (\<forall>i\<in>{0..length ((sgn a)#?m)-1}. ((sgn a)#?m)!i = sgn ((a#xs)!i))\<close>
      by simp
    then have "(\<Prod>i\<in>{0..length (a#xs)-1}. sgn ((a#xs)!i)) 
      = sgn a * (\<Prod>i\<in>{0..length xs-1}. ?m!i)"
      using prod_mult_Cons False diff_Suc_1 length_Cons length_greater_0_conv
        \<open>length ?m=length xs \<and> (\<forall>i\<in>{0..length ((sgn a)#?m)-1}. ((sgn a)#?m)!i = sgn ((a#xs)!i))\<close>
      by metis
    then have "(\<Prod>i\<in>{0..length (a#xs)-1}. sgn ((a#xs)!i)) 
      = sgn a * (\<Prod>i\<in>{0..length xs-1}. sgn (xs!i))"
      by (metis \<open>length (map sgn xs) = length xs 
        \<and> (\<forall>i\<in>{0..length (map sgn xs) - 1}. map sgn xs ! i = sgn (xs ! i))\<close> prod.cong)
    then show ?thesis
      using \<open>(\<Prod>i\<in>{0..length xs-1}. sgn (xs!i)) = -1
      \<or> (\<Prod>i\<in>{0..length xs-1}. sgn (xs!i)) = 1
      \<or> (\<Prod>i\<in>{0..length xs-1}. sgn (xs!i)) = 0\<close>
      by (metis (no_types, lifting) 
          mult_cancel_left1 mult_cancel_right1 sgn_real_def square_eq_1_iff)
  qed
qed

lemma prod_mult_fun:
  fixes A :: "('a \<Rightarrow> real) list" and a :: "'a \<Rightarrow> real"
  assumes "length A > 0"
  shows "\<forall>y. a y * (\<Prod>i\<in>{0..length A-1}. (A!i) y) = (\<Prod>i\<in>{0..length A}. ((A@[a])!i) y)"
proof -
  {fix y :: 'a
    obtain a' A' where a'_defn:"a' = a y \<and> A' = map (\<lambda>x. x y) A" 
      by blast
    then have "\<forall>i<length A'. (A!i) y = A'!i" 
      by simp
    then have "length A' > 0"
      using assms a'_defn
      by blast
    then have "\<forall>i\<in>{0..length A'-1}. (A!i) y = A'!i" 
      using \<open>\<forall>i<length A'. (A!i) y = A'!i\<close>
      by (metis One_nat_def atLeastAtMost_iff diff_is_0_eq' diff_le_self diff_less diff_less_mono 
          verit_comp_simplify1(3) zero_less_Suc)
    then have "a' * (\<Prod>i\<in>{0..length A'-1}. (A'!i)) = (\<Prod>i\<in>{0..length A'}. ((A'@[a'])!i))"
      using prod_mult \<open>length A'>0\<close>
      by blast
    then have "a y * (\<Prod>i\<in>{0..length A-1}. (A!i) y) = (\<Prod>i\<in>{0..length A}. ((A@[a])!i) y)"
    proof -
      have "a' * (\<Prod>i\<in>{0..length A'-1}. (A'!i)) = a y * (\<Prod>i\<in>{0..length A-1}. (A!i) y)"
        using a'_defn \<open>\<forall>i\<in>{0..length A'-1}. (A!i) y = A'!i\<close>
        by simp
      then have "\<And>i. i=length A' \<Longrightarrow> ((A'@[a'])!i) = a'"
        by fastforce
      then have "\<forall>i\<in>{0..length A'}. i < length A' \<or> i = length A'"
        by auto
      then have "\<forall>i\<in>{0..length A'}. ((A'@[a'])!i) = (if i < length A' then (A'!i) else a')"
        by (simp add: nth_append)
      then have "\<forall>i\<in>{0..length A'}. ((A'@[a'])!i) = (if i < length A' then ((A!i) y) else a y)"
        using a'_defn
        by simp
      then show ?thesis
        using \<open>a' * (\<Prod>i\<in>{0..length A'-1}. (A'!i)) = a y * (\<Prod>i\<in>{0..length A-1}. (A!i) y)\<close>
          \<open>a' * (\<Prod>i\<in>{0..length A'-1}. (A'!i)) = (\<Prod>i\<in>{0..length A'}. ((A'@[a'])!i))\<close>
        by (smt (verit, ccfv_SIG) \<open>\<forall>i\<in>{0..length A'}. i < length A' \<or> i = length A'\<close> a'_defn 
            length_map nth_append nth_append_length prod.cong)
    qed}
  then show ?thesis
    by blast
qed

lemma setlistequiv:
  fixes A :: "'a list list"
  shows "(\<Union>i\<in>{0..<length A}. set (A!i)) 
      = (if length A>0 then (\<Union>i\<in>{0..length A-1}. set (A!i)) else {})"
proof (cases "length A=0")
  case True
  then show ?thesis 
    by simp
next
  case False
  then have "length A>0"
    by blast
  then have "{0..<length A} = {0..length A-1}"
    by (metis Suc_pred' atLeastLessThanSuc_atLeastAtMost)
  then show ?thesis
    by auto
qed

lemma prod_sum_sum_prod_overcomplicated:
  fixes A :: "real list list" and a :: "real list"
  assumes "length a > 0" "\<forall>i<length A. length (A!i) > 0"
  shows "\<exists>a' A'. (\<Prod>i\<in>{0..length (rev A)}. (\<Sum>j\<in>{0..length ((a#(rev A))!i)-1}. ((a#(rev A))!i)!j))
          = (\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          \<and> (set a \<union> (\<Union>i\<in>{0..<length A}. set (A!i))) = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
          \<and> (length a' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
proof (insert assms, induction A)
  case Nil
  then have "(\<Prod>i\<in>{0..length (rev [])}. (\<Sum>j\<in>{0..length ((a#(rev []))!i)-1}. ((a#(rev []))!i)!j))
            = (\<Prod>i\<in>{0..0}. (\<Sum>j\<in>{0..length ((a#[])!i)-1}. ((a#[])!i)!j))"
    by auto
  then have "(\<Prod>i\<in>{0..length (rev [])}. (\<Sum>j\<in>{0..length ((a#(rev []))!i)-1}. ((a#(rev []))!i)!j))
            = (\<Sum>j\<in>{0..length a-1}. a!j)"
    by auto
  then have "\<exists>a' A'. (\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            = (\<Sum>j\<in>{0..length a-1}. a!j)
            \<and> (set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> (length a' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
  proof -
    {fix a' :: "real list" and A' :: "real list list"
      assume "a' = [a!0]" "A' = list_of_list (drop 1 a)"
      then have ln1:"length a' > 0"
        by blast
      then have ln2:"\<forall>i<length A'. length (A'!i) > 0"
        using lollenlen \<open>A' = list_of_list (drop 1 a)\<close>
        by force
      have "length A' = (length a)-1"
        using lollen \<open>A'=list_of_list (drop 1 a)\<close> assms length_drop
        by metis
      have "\<forall>i\<in>{0..length a-1}. (a'#A')!i!0 = a!i"
      proof (cases "length a > 1")
        case True
        then have "length A' > 0"
          using \<open>length A' = (length a)-1\<close>
          by auto
        then have "\<forall>i\<in>{0..length A'-1}. length (A'!i) = 1"
          using lollenlen \<open>A' = list_of_list (drop 1 a)\<close> lollen
            Suc_diff_1 atLeastLessThanSuc_atLeastAtMost atLeastLessThan_iff
          by metis
        then have "\<forall>i\<in>{0..length A'-1}. length ((rev A')!i) = 1"
        proof -
          have "\<forall>i\<in>{0..length A'-1}. (rev A')!i = A'!(length A'-i-1)"
            using Suc_pred' \<open>0 < length A'\<close> atLeastLessThanSuc_atLeastAtMost atLeastLessThan_iff 
              diff_Suc_less le0 rev_nth diff_Suc_eq_diff_pred diff_commute
            by metis
          then show ?thesis
            using \<open>\<forall>i\<in>{0..length A'-1}. length (A'!i) = 1\<close>
            by simp
        qed
        then have "\<forall>i\<in>{0..length A'}. length ((a'#A')!i) = 1"
        proof -
          have "\<forall>i\<in>{0..length A'}. ((a'#A')!i) = (if i = 0 then a' else A'!(i-1))"
            by force
          then show ?thesis 
            using \<open>\<forall>i\<in>{0..length A'-1}. length (A'!i) = 1\<close>  \<open>a'=[a!0]\<close>
            by simp
        qed
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = ((a'#A')!i)!0"
          by fastforce
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a'!0 else A'!(i-1)!0)"
          by fastforce
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else A'!(i-1)!0)"
          using \<open>a' = [a!0]\<close>
          by simp
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else (list_of_list (drop 1 a))!(i-1)!0)"
          using \<open>A' = list_of_list (drop 1 a)\<close>
          by simp
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else [(drop 1 a)!(i-1)]!0)"
        proof -
          {fix i :: nat
            assume "i\<in>{0..length A'}"
            have "length A' = length (drop 1 a)"
              using \<open>A' = list_of_list (drop 1 a)\<close> lollen
              by blast
            then have "(if i=0 then a!0 else (list_of_list (drop 1 a))!(i-1)!0)
                  = (if i=0 then a!0 else [(drop 1 a)!(i-1)]!0)"
              using lolcorrect \<open>i\<in>{0..length A'}\<close>  Cons_nth_drop_Suc One_nat_def Suc_pred assms 
                atLeastLessThanSuc_atLeastAtMost bot_nat_0.not_eq_extremum drop0 length_drop 
                list_of_list.simps(2) nth_Cons_Suc
              by metis}
          then show ?thesis
            using \<open>\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else (list_of_list (drop 1 a))!(i-1)!0)\<close>
            by presburger
        qed
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else [a!i]!0)"
          using nth_drop
          by (simp add: \<open>A' = list_of_list (drop 1 a)\<close> lollen)
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = a!i"
          by fastforce
        then show ?thesis
          using \<open>A' = list_of_list (drop 1 a)\<close> length_drop lollen
            \<open>\<forall>i\<in>{0..length A'}. prod ((!) ((a' # A') ! i)) 
              {0..length ((a' # A') ! i) - 1} = (a' # A') ! i ! 0\<close>
          by metis
      next
        case False
        then have "length a = 1"
          using assms 
          by linarith
        then have "A' = [] \<and> length A' = 0 \<and> a' = [a!0] \<and> length a' = 1"
          by (simp add: \<open>A' = list_of_list (drop 1 a)\<close> \<open>a'=[a!0]\<close>)
        then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          = (\<Sum>i\<in>{0..0}. (\<Prod>j\<in>{0..length ((a'#[])!i)-1}. ((a'#[])!i)!j))"
          by auto
        then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          = (\<Prod>j\<in>{0..0}. a'!j)"
          using \<open>A' = [] \<and> length A' = 0 \<and> a' = [a!0] \<and> length a' = 1\<close>
          by fastforce
        then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          = a!0"
          using \<open>a'=[a!0]\<close>
          by auto
        then show ?thesis
          using Cons_nth_drop_Suc False One_nat_def 
            \<open>(\<Sum>i = 0..length A'. prod ((!) ((a' # A') ! i)) 
              {0..length ((a' # A') ! i) - 1}) = prod ((!) a') {0..0}\<close> 
            \<open>A' = [] \<and> length A' = 0 \<and> a' = [a ! 0] \<and> length a' = 1\<close> assms atLeast0LessThan 
            atLeastLessThanSuc_atLeastAtMost diff_self_eq_0 drop0 drop_eq_Nil2 lessThan_iff less_one 
            linorder_not_less list_of_list.simps(1) list_of_list.simps(2) lolcorrect
          by (metis (no_types, lifting))
      qed
      then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
                = (\<Sum>j\<in>{0..length a-1}. a!j)"
      proof (cases "length a > 1")
        case True
        then have "length A' > 0"
          using \<open>A' = list_of_list (drop 1 a)\<close> lollen drop_eq_Nil2 le_antisym length_greater_0_conv 
            nat_less_le
          by metis
        then have "\<forall>i\<in>{0..length A'-1}. length (A'!i) = 1"
          using lollenlen \<open>A' = list_of_list (drop 1 a)\<close> lollen
            Suc_diff_1 atLeastAtMost_iff less_Suc_eq_le
          by metis
        then have "\<forall>i\<in>{0..length A'-1}. length ((rev A')!i) = 1"
        proof -
          have "\<forall>i\<in>{0..length A'-1}. (rev A')!i = A'!(length A'-i-1)"
            using Suc_pred' \<open>0 < length A'\<close> atLeastLessThanSuc_atLeastAtMost atLeastLessThan_iff 
              diff_Suc_less le0 rev_nth diff_Suc_eq_diff_pred diff_commute
            by metis
          then show ?thesis
            using \<open>\<forall>i\<in>{0..length A'-1}. length (A'!i) = 1\<close>
            by simp
        qed
        then have "\<forall>i\<in>{0..length A'}. length ((a'#A')!i) = 1"
        proof -
          have "\<forall>i\<in>{0..length A'}. ((a'#A')!i) = (if i = 0 then a' else A'!(i-1))"
            by force
          then show ?thesis 
            using \<open>\<forall>i\<in>{0..length A'-1}. length (A'!i) = 1\<close>  \<open>a'=[a!0]\<close>
            by simp
        qed
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = ((a'#A')!i)!0"
          by fastforce
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a'!0 else A'!(i-1)!0)"
          by fastforce
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else A'!(i-1)!0)"
          using \<open>a' = [a!0]\<close>
          by simp
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else (list_of_list (drop 1 a))!(i-1)!0)"
          using \<open>A' = list_of_list (drop 1 a)\<close>
          by simp
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else [(drop 1 a)!(i-1)]!0)"
        proof -
          {fix i :: nat
            assume "i\<in>{0..length A'}"
            have "length A' = length (drop 1 a)"
              using \<open>A' = list_of_list (drop 1 a)\<close> lollen
              by blast
            then have "(if i=0 then a!0 else (list_of_list (drop 1 a))!(i-1)!0)
                  = (if i=0 then a!0 else [(drop 1 a)!(i-1)]!0)"
              using lolcorrect \<open>i\<in>{0..length A'}\<close>  Cons_nth_drop_Suc One_nat_def Suc_pred assms 
                atLeastLessThanSuc_atLeastAtMost bot_nat_0.not_eq_extremum drop0 length_drop 
                list_of_list.simps(2) nth_Cons_Suc
              by metis}
          then show ?thesis
            using \<open>\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else (list_of_list (drop 1 a))!(i-1)!0)\<close>
            by presburger
        qed
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = (if i=0 then a!0 else [a!i]!0)"
          using nth_drop
          by (simp add: \<open>A' = list_of_list (drop 1 a)\<close> lollen)
        then have "\<forall>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j) 
                  = a!i"
          by fastforce
        then show ?thesis
          using \<open>A' = list_of_list (drop 1 a)\<close> length_drop lollen sum.cong
          by (metis (no_types, lifting))
      next
        case False
        then have "length a = 1"
          using assms 
          by linarith
        then have "A' = [] \<and> length A' = 0 \<and> a' = [a!0] \<and> length a' = 1"
          by (simp add: \<open>A' = list_of_list (drop 1 a)\<close> \<open>a'=[a!0]\<close>)
        then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          = (\<Sum>i\<in>{0..0}. (\<Prod>j\<in>{0..length ((a'#[])!i)-1}. ((a'#[])!i)!j))"
          by auto
        then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          = (\<Prod>j\<in>{0..0}. a'!j)"
          using \<open>A' = [] \<and> length A' = 0 \<and> a' = [a!0] \<and> length a' = 1\<close>
          by fastforce
        then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
          = a!0"
          using \<open>a'=[a!0]\<close>
          by auto
        then show ?thesis
          using Cons_nth_drop_Suc False One_nat_def 
            \<open>(\<Sum>i = 0..length A'. prod ((!) ((a' # A') ! i)) 
              {0..length ((a' # A') ! i) - 1}) = prod ((!) a') {0..0}\<close> 
            \<open>A' = [] \<and> length A' = 0 \<and> a' = [a ! 0] \<and> length a' = 1\<close> assms atLeast0LessThan 
            atLeastLessThanSuc_atLeastAtMost diff_self_eq_0 drop0 drop_eq_Nil2 lessThan_iff less_one 
            linorder_not_less list_of_list.simps(1) list_of_list.simps(2) lolcorrect sum.cong
          by (metis (no_types, lifting))
      qed
      then have "(set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))) 
          = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))"
      proof -
        {fix b :: real
          {assume "b\<in>(set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i)))"
            then have "b\<in>set a"
              by auto
            then obtain i where i_defn:"i\<in>{0..length a-1} \<and> b = a!i"
              using One_nat_def Suc_pred assms atLeast0LessThan atLeastLessThanSuc_atLeastAtMost 
                in_set_conv_nth lessThan_iff
              by metis
            then have "b=(a'#A')!i!0"
              using \<open>\<forall>i\<in>{0..length a - 1}. (a' # A') ! i ! 0 = a ! i\<close> 
              by presburger
            then have "b\<in>set a' \<or> b\<in>(\<Union>i\<in>{0..length A'-1}. set (A'!i))"
            proof (cases "i=0")
              case True
              then show ?thesis
                using \<open>b=(a'#A')!i!0\<close> \<open>a'=[a!0]\<close>
                by force
            next
              case False
              then have "i\<in>{1..length a-1}"
                using i_defn 
                by force
              then have "i-1\<in>{0..length A'-1} \<and> b=A'!(i-1)!0"
                using \<open>b=(a'#A')!i!0\<close> False One_nat_def Suc_le_mono Suc_pred not_gr_zero nth_Cons'
                  \<open>A' = list_of_list (drop 1 a)\<close> atLeastAtMost_iff le_zero_eq length_drop lollen 
                  Suc_1 Suc_diff_Suc zero_less_diff
                by metis
              then have "b\<in>(\<Union>i\<in>{0..length A'-1}. {A'!i!0})"
                by blast
              then have "b\<in>(\<Union>i\<in>{0..length A'-1}. set (A'!i))"
              proof -
                have "\<forall>i\<in>{0..<length a-1}. A'!i = [(drop 1 a)!i]"
                  using \<open>A' = list_of_list (drop 1 a)\<close> lolcorrect length_drop
                  by metis
                then have "\<forall>i\<in>{0..length A'-1}. A'!i = [(drop 1 a)!i]"
                  using \<open>A' = list_of_list (drop 1 a)\<close> length_drop One_nat_def Suc_pred 
                    \<open>i\<in>{1..length a-1}\<close> atLeastAtMost_iff atLeastLessThanSuc_atLeastAtMost 
                    le_zero_eq length_greater_0_conv list.size(3) lollen
                  by metis
                then have "\<forall>i\<in>{0..length A'-1}. set (A'!i) = {(drop 1 a)!i}"
                  by simp
                then have "\<forall>i\<in>{0..length A'-1}. set (A'!i) = {a!(i+1)}"
                  using \<open>b\<in>set a\<close> add.commute add_is_0 diff_add_inverse diff_self_eq_0 drop0 
                    drop_Cons' list.set_cases neq_Nil_conv nth_Cons' zero_neq_one
                  by metis
                then show ?thesis
                  using False UN_iff \<open>i - 1 \<in> {0..length A' - 1} \<and> b = A' ! (i - 1) ! 0\<close> 
                    add.commute add_diff_inverse_nat i_defn less_one singletonI
                  by metis
              qed
              then show ?thesis
                by blast
            qed
            then have "b\<in>(set a' \<union> (if length A'>0 then (\<Union>i\<in>{0..length A'-1}. 
                  set (A'!i)) else {}))"
              using UnCI \<open>a'=[a ! 0]\<close> \<open>length A' = length a - 1\<close> i_defn 
              by auto
            then have "b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))"
              using setlistequiv 
              by fastforce
            }
          then have oneway:"b\<in>(set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i)))
            \<Longrightarrow> b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))"
            by blast
          {assume "b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))"
            then have "b\<in>set a"
            proof (cases "b\<in>set a'")
              case True
              then have "b=a!0"
                using \<open>a'=[a!0]\<close>
                by auto
              then show ?thesis
                using assms 
                by auto
            next
              case False
              then have "b\<in>(if length A'>0 then (\<Union>i\<in>{0..length A'-1}. set (A'!i)) else {})"
                using \<open>b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))\<close> setlistequiv
                by (metis UnE)
              then have "length A'>0"
                by force
              then obtain i' where i'_defn:"i'\<in>{0..length A'-1} \<and> b\<in>set (A'!i')"
                using \<open>b\<in>(if length A'>0 then (\<Union>i\<in>{0..length A'-1}. set (A'!i)) else {})\<close>
                by force
              then have "i'\<ge>0 \<and> i' \<le> length A'-1" 
                by presburger
              then have "length A' \<ge> 1"
                using \<open>length A'>0\<close>
                by linarith
              then have "i'\<ge>0 \<and> i' < length A'" 
                using \<open>i'\<ge>0 \<and> i' \<le> length A'-1\<close>
                by linarith
              then have "set (A'!i') \<noteq> {}"
                using i'_defn
                by fastforce
              then have "i'\<in>{0..<length A'}"
                using \<open>i'\<ge>0 \<and> i' < length A'\<close> 
                by fastforce
              then have "i'\<in>{0..<length (drop 1 a)}"
                by (simp add: \<open>length A' = length a - 1\<close>)                
              then have "(list_of_list (drop 1 a))!i' = [(drop 1 a)!i']"
                using lolcorrect assms i'_defn \<open>length A'=(length a)-1\<close>
                by fast
              then show ?thesis
                using  False \<open>A' = list_of_list (drop 1 a)\<close> \<open>a' = [a ! 0]\<close> 
                  \<open>i' \<in> {0..<length (drop 1 a)}\<close> atLeastLessThan_iff i'_defn in_set_dropD 
                  list.set_intros(2) nth_mem set_ConsD
                by metis
            qed
            then have "b\<in>(set a \<union> (if length []>0 then (\<Union>i\<in>{0..length []-1}. set ([]!i)) else {}))"
              by blast
            then have "b\<in>(set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i)))"
              using setlistequiv
              by simp}
          then have "(b\<in>(set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))))
              = (b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i))))"
            using oneway
            by blast}
        then show ?thesis
          by blast
      qed
      then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            = (\<Sum>j\<in>{0..length a-1}. a!j)
            \<and> (set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))"
        using \<open>(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
                = (\<Sum>j\<in>{0..length a-1}. a!j)\<close>
        by blast
      then have "(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            = (\<Sum>j\<in>{0..length a-1}. a!j)
            \<and> (set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> (length a' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
        using ln1 ln2
        by blast
        then have "\<exists>A' a'. (\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            = (\<Sum>j\<in>{0..length a-1}. a!j)
            \<and> (set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> (length a' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
          by blast}
    then have "\<exists>A' a'. (\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            = (\<Sum>j\<in>{0..length a-1}. a!j)
            \<and> (set a \<union> (\<Union>i\<in>{0..<length []}. set ([]!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> (length a' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
      by blast
      then show ?thesis
        by blast
  qed
  then show ?case
    using One_nat_def Suc_pred 
      \<open>(\<Prod>i=0..length (rev []). sum ((!) ((a # rev []) ! i)) 
        {0..length ((a # rev []) ! i) - 1}) = sum ((!) a) {0..length a - 1}\<close> 
      atLeastLessThanSuc_atLeastAtMost 
    by (smt (verit, best))
next
  case (Cons x xs)
  then have "length x > 0"
    by auto
  then have "\<forall>i<length xs. length (xs!i) > 0"
    using Cons in_set_conv_nth list.set_intros(2)
    by (metis (no_types, opaque_lifting))
  then obtain a' A' where a'_defn:"(\<Prod>i = 0..length (rev xs).
         sum ((!) ((a # rev xs) ! i)) {0..length ((a # rev xs) ! i) - 1}) =
     (\<Sum>i = 0..length A'. prod ((!) ((a' # A') ! i)) {0..length ((a' # A') ! i) - 1}) \<and>
     (set a \<union> (\<Union>i\<in>{0..<length xs}. set (xs ! i))) =
     (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A' ! i)))
     \<and> (length a' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
    using Cons
    by blast
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Prod>i\<in>{0..length ((rev xs)@[x])}. (\<Sum>j\<in>{0..length ((a#((rev xs)@[x]))!i)-1}.
              (a#((rev xs)@[x]))!i!j))"
    by simp
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Prod>i\<in>{0..length (rev xs)}\<union>{length (rev xs)+1}. 
              (\<Sum>j\<in>{0..length ((a#((rev xs)@[x]))!i)-1}.
                (a#((rev xs)@[x]))!i!j))"
    by simp 
  then have 1:"(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Prod>i\<in>{0..length (rev xs)}. (\<Sum>j\<in>{0..length ((a#((rev xs)@[x]))!i)-1}.
              (a#((rev xs)@[x]))!i!j))
              * (\<Prod>i\<in>{length (rev xs)+1}. (\<Sum>j\<in>{0..length ((a#((rev xs)@[x]))!i)-1}.
              (a#((rev xs)@[x]))!i!j))"
    by fastforce
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Prod>i\<in>{0..length (rev xs)}. (\<Sum>j\<in>{0..length ((a#(rev xs))!i)-1}.
              (a#(rev xs))!i!j))
              * (\<Prod>i\<in>{length (rev xs)+1}. (\<Sum>j\<in>{0..length ((a#((rev xs)@[x]))!i)-1}.
              (a#((rev xs)@[x]))!i!j))"
  proof -
    have "\<forall>i\<le>length (rev xs). ((a#(rev xs))!i) = ((a#((rev xs)@[x]))!i)"
      using Cons_nth_drop_Suc One_nat_def Suc_eq_plus1 bot_nat_0.not_eq_extremum diff_diff_cancel 
        diff_diff_left diff_less drop_Suc_Cons le_imp_less_Suc length_drop linorder_not_less 
        list.size(4) nth_Cons_0 nth_Cons_pos nth_append zero_less_diff 
      by (smt (verit, best))
    then have "\<forall>i\<in>{0..length (rev xs)}. ((a#(rev xs))!i) = ((a#((rev xs)@[x]))!i)"
      by presburger
    then show ?thesis
      using 1
      by simp
  qed
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>i = 0..length A'. prod ((!) ((a' # A') ! i)) {0..length ((a' # A') ! i) - 1})
              * (\<Prod>i\<in>{length (rev xs)+1}. (\<Sum>j\<in>{0..length ((a#((rev xs)@[x]))!i)-1}.
              (a#((rev xs)@[x]))!i!j))"
    using a'_defn
    by presburger
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>i = 0..length A'. prod ((!) ((a' # A') ! i)) {0..length ((a' # A') ! i) - 1})
              * (\<Sum>j\<in>{0..length x-1}. x!j)"
    using add_diff_cancel_right' add_gr_0 empty_iff finite.intros(1) less_numeral_extra(1) 
      mult.commute mult_cancel_right1 nth_Cons_pos nth_append_length prod.empty prod.insert
    by (smt (verit, ccfv_threshold))
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>k\<in>{0..length x-1}. (\<Sum>i\<in>{0..length A'}. 
                (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a' # A')!i)!j)) * x!k)"
    using sum.cong sum_distrib_left
    by (smt (verit))
  then have "(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>k\<in>{0..length x-1}. (\<Sum>i\<in>{0..length A'}. x!k * 
                (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a' # A')!i)!j)))"
    using sum.cong sum_distrib_right mult.commute
    by (smt (verit))
  then have 99:"(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>i\<in>{0..((Suc (length x-1)) * (Suc (length A')))-1}. 
                x!(i div (Suc (length A'))) 
                * (\<Prod>j\<in>{0..length ((a'#A')!(i mod (Suc (length A'))))-1}. 
                    ((a' # A')!(i mod (Suc (length A'))))!j))"
    using sum_sum_nat [where ?n="length x-1" and ?m="length A'" and ?g="\<lambda>i. x!i" 
        and ?h="\<lambda>i. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a' # A')!i)!j)"]
    by presburger
  {fix i :: nat
    have "length ((a'#A')!(i mod (Suc (length A')))) > 0"
      using a'_defn
      by (metis gr0_conv_Suc in_set_conv_nth length_Suc_conv length_greater_0_conv mod_less_divisor 
          set_ConsD)
    then have "x!(i div (Suc (length A'))) 
                * (\<Prod>j\<in>{0..length ((a'#A')!(i mod (Suc (length A'))))-1}. 
                    ((a' # A')!(i mod (Suc (length A'))))!j)
              =(\<Prod>j\<in>{0..length ((a'#A')!(i mod (Suc (length A'))))}. 
                (((a' # A')!(i mod (Suc (length A'))))@[x!(i div (Suc (length A')))])!j)"
      using prod_mult [where ?a="x!(i div (Suc (length A')))" 
          and ?A="((a'#A')!(i mod (Suc (length A'))))"]
      by blast}
  then have 100:"(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>i\<in>{0..((Suc (length x-1)) * (Suc (length A')))-1}. 
                (\<Prod>j\<in>{0..length ((a'#A')!(i mod (Suc (length A'))))}. 
                  (((a' # A')!(i mod (Suc (length A'))))@[x!(i div (Suc (length A')))])!j))"
    using 99 
    by presburger
  let ?f="\<lambda>i. ((a' # A')!(i mod (Suc (length A'))))@[x!(i div (Suc (length A')))]"
  obtain a'' A'' where a''_defn:"a'' 
        = (list_from_fun (((Suc (length x-1)) * (Suc (length A')))) ?f)!0
      \<and> A'' = drop 1 (list_from_fun (((Suc (length x-1)) * (Suc (length A')))) ?f)"
    by blast
  then have 101:"length A'' = ((Suc (length x-1)) * (Suc (length A')))-1"
    using list_from_fun_length length_drop
    by (metis (no_types, lifting))
  then have 102:"\<forall>i\<le>length A''. (a''#A'')!i = ?f i"
    using a''_defn list_from_fun_correct
    by (metis (no_types, lifting) Cons_nth_drop_Suc One_nat_def Suc_pred drop0 le_imp_less_Suc 
        list_from_fun_length nat_0_less_mult_iff zero_less_Suc)
  then have 103:"(\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>i\<in>{0..length A''}. (\<Prod>j\<in>{0..length ((a''#A'')!i)-1}. ((a''#A'')!i)!j))"
  proof -
    have "\<forall>i\<le>length A''. length ((a''#A'')!i)-1 = length ((a'#A')!(i mod (Suc (length A'))))"
      by (metis diff_Suc_1 length_append_singleton 102)
    then show ?thesis
      using 100 101 102 
      by simp
  qed
  then have "length a'' > 0"
    using a''_defn
    by (metis (no_types, lifting) append_is_Nil_conv length_greater_0_conv list_from_fun_correct 
        nat_0_less_mult_iff not_Cons_self2 zero_less_Suc)
  then have "\<forall>i<length A''. length (A''!i) > 0"
    using a''_defn
    by (smt (verit, best) Suc_pred add_diff_cancel_left' diff_Suc_eq_diff_pred leD 
        length_append_singleton length_drop list_from_fun_correct list_from_fun_length nat.simps(3) 
        nat_less_le nth_drop zero_less_diff zero_less_one zero_order(1))
  then have "(set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))) 
              = (set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))"
  proof -
    have "(set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)))
      = (set a \<union> (\<Union>i\<in>{0..0}. set ((x#xs)!i)) \<union>
        (\<Union>i\<in>{1..<length (x#xs)}. set ((x#xs)!i)))"
    proof -
      have "{1..<length (x#xs)}\<union>{0..0}={0..<length (x#xs)}"
        by fastforce
      then show ?thesis
        using UN_Un Un_assoc
        by blast
    qed
    then have "(set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)))
      = (set a \<union> (\<Union>i\<in>{1..<length (x#xs)}. set ((x#xs)!i))
      \<union> set x)"
      by auto
    then have "(set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)))
      = (set a \<union> (\<Union>i\<in>{0..<length xs}. set (xs!i))
      \<union> set x)"
    proof -
      have "\<forall>i\<in>{1..<length (x#xs)}. set ((x#xs)!i) = set (xs!(i-1))"
        by auto
      then show ?thesis
        using \<open>(set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)))
          = (set a \<union> (\<Union>i\<in>{1..<length (x#xs)}. set ((x#xs)!i))
          \<union> set x)\<close>
        by force
    qed
    then have "(set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)))
      = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i))
      \<union> set x)"
      using a'_defn 
      by presburger
    have "(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x)
      = (set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))"
    proof -
      {fix b :: real
        {assume "b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x)"
          then have "b\<in>set a' \<or> b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<or> b\<in>set x"
            by blast
          then have "b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))"
          proof (cases "b\<in>set a'")
            case True
            then show ?thesis 
              using 102 
              by auto
          next
            case False
            then show ?thesis
            proof (cases "b\<in>set x")
              case True
              then obtain i where "b=x!i \<and> i < length x"
                using nth_index index_less_size_conv
                by metis
              then show ?thesis
              proof (cases "i=0")
                case True
                then show ?thesis 
                  using 102 \<open>b=x!i \<and> i < length x\<close>
                  by force
              next
                case False
                have "i * (Suc (length A')) \<le> length A''"
                  using \<open>b=x!i \<and> i < length x\<close> 101 One_nat_def Suc_mult_less_cancel1 Suc_pred True 
                    length_pos_if_in_set less_Suc_eq_le mult.commute mult_pos_pos zero_less_Suc
                  by (metis (no_types, lifting))
                have "\<And>j k. j\<ge>k*(Suc (length A')) \<and> j <(Suc k) * (Suc (length A'))
                  \<longrightarrow> j div (Suc (length A')) = k"
                  by (simp add: div_nat_eqI mult.commute)
                then have "\<And>j k. j\<ge>k*(Suc (length A')) \<and> j <(Suc k) * (Suc (length A'))
                  \<longrightarrow> x!k \<in> set (?f j)"
                  by simp
                then have "b\<in>set ((a''#A'')!(i * (Suc (length A'))))"
                  using 102 \<open>b=x!i \<and> i < length x\<close> \<open>i * (Suc (length A')) \<le> length A''\<close>
                  by auto
                then have "b\<in>set (A''!((i* (Suc (length A')))-1)) 
                    \<and> ((i* (Suc (length A')))-1) < length A''"
                  using False \<open>i * (Suc (length A')) \<le> length A''\<close>
                  by fastforce
                then show ?thesis
                  by auto
              qed
            next
              case False
              then have "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i))"
                using \<open>b\<in>set a' \<or> b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<or> b\<in>set x\<close>
                  \<open>b\<notin>set a'\<close>
                by blast
              then obtain i where "b\<in>set (A'!i) \<and> i<length A'"
                by force
              then have "b\<in>set (?f (i+1))"
                by simp
              then show "b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))"
              proof -
                have "length A'' \<ge> Suc (length A') - 1"
                  using 101 
                  by simp
                then have "(i+1)\<le> length A''"
                  using \<open>b\<in>set (A'!i) \<and> i<length A'\<close>
                  by force
                then have "b\<in>set (A''!i)"
                  using 102 \<open>b\<in>set (?f (i+1))\<close>
                  by fastforce
                then show ?thesis
                  using \<open>(i+1)\<le> length A''\<close>
                  by fastforce
              qed
            qed
          qed}
        then have oneway:"b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x)
          \<Longrightarrow> b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))"
          by blast
        {assume "b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))"
          then have "b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x)"
          proof (cases "b\<in>set a''")
            case True
            then have "b\<in>set (?f 0)"
              using 102
              by force
            then show ?thesis
              using \<open>length x>0\<close>
              by auto
          next
            case False
            then show ?thesis
            proof (cases "length A'=0")
              case True
              then have "\<And>i. ?f i = a'@[x!i]"
                by simp
              then obtain i where "b\<in>set (A''!i) \<and> i<length A''"
                using \<open>b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))\<close> \<open>b\<notin>set a''\<close>
                by force
              then have "b\<in>set ((a''#A'')!(i+1)) \<and> (i+1)\<le>length A''"
                by simp
              then have "b\<in>set (?f (i+1)) \<and> (i+1)\<le>length A''"
                using 102 
                by metis
              then have "(b\<in>set a' \<or> b=x!(i+1)) \<and> (i+1)\<le>length A''"
                using \<open>\<And>i. ?f i = a'@[x!i]\<close>
                by auto
              then have "b\<in>set a' \<or> b\<in>set x"
              proof -
                have "length x > (length A'') div (Suc (length A'))"
                  using 101
                  by (metis One_nat_def Suc_pred \<open>0 < length x\<close> diff_Suc_less less_mult_imp_div_less
                      mult_pos_pos zero_less_Suc)
                then have "(i+1) div (Suc (length A')) \<le> (length A'') div (Suc (length A'))"
                  using \<open>b\<in>set (?f (i+1)) \<and> (i+1)\<le>length A''\<close> div_le_mono 
                  by blast
                then have "(i+1) div (Suc (length A')) < length x"
                  using \<open>length x > (length A'') div (Suc (length A'))\<close>
                  by linarith
                then show ?thesis
                  using \<open>(b\<in>set a' \<or> b=x!(i+1)) \<and> (i+1)\<le>length A''\<close> using True 
                  by auto
              qed
              then show ?thesis
                by blast
            next
              case False
              then have "length A'>0"
                by blast
              then obtain i where "b\<in>set (A''!i) \<and> i<length A''"
                using \<open>b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i)))\<close> \<open>b\<notin>set a''\<close>
                by force
              then have "b\<in>set ((a''#A'')!(i+1)) \<and> (i+1)\<le>length A''"
                by simp
              then have "b\<in>set (?f (i+1)) \<and> (i+1)\<le>length A''"
                using 102 
                by metis
              then have "b\<in>set ((a'#A')!((i+1) mod Suc (length A'))) 
                  \<or> b=(x!((i+1) div Suc (length A')))"
                by auto
              then have "b\<in>set a' \<or> b\<in>set (A'!((i+1) mod Suc (length A')-1)) 
                  \<or> b=(x!((i+1) div Suc (length A')))"
                by (metis not_gr_zero nth_Cons_0 nth_Cons_pos)
              then have "b\<in>set a' \<or> b\<in>set(A'!((i+1) mod Suc (length A')-1)) \<or> b\<in>set x"
              proof -
                have "length x > (length A'') div (Suc (length A'))"
                  using 101
                  by (metis One_nat_def Suc_pred \<open>0 < length x\<close> diff_Suc_less less_mult_imp_div_less 
                      mult_pos_pos zero_less_Suc)
                then have "(i+1) div (Suc (length A')) \<le> (length A'') div (Suc (length A'))"
                  using \<open>b\<in>set (?f (i+1)) \<and> (i+1)\<le>length A''\<close> div_le_mono 
                  by blast
                then have "(i+1) div (Suc (length A')) < length x"
                  using \<open>length x > (length A'') div (Suc (length A'))\<close>
                  by linarith
                then show ?thesis
                  using \<open>b\<in>set a' \<or> b\<in>set (A'!((i+1) mod Suc (length A')-1)) 
                    \<or> b=(x!((i+1) div Suc (length A')))\<close>
                  by fastforce
              qed
              then show ?thesis
              proof -
                have "((i+1) mod Suc (length A')) < Suc (length A')"
                  by fastforce
                then have "(((i+1) mod Suc (length A'))-1) < length A'"
                  using \<open>length A'>0\<close>
                  by linarith
                then show ?thesis
                  using \<open>b\<in>set a' \<or> b\<in>set(A'!((i+1) mod Suc (length A')-1)) \<or> b\<in>set x\<close>
                  by auto
              qed
            qed
          qed}
        then have "(b\<in>(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x))
          = (b\<in>(set a'' \<union> (\<Union>i\<in>{0..<length A''}. set (A''!i))))"
          using oneway 
          by linarith}
      then show ?thesis
        by blast 
    qed
    then show ?thesis
      using \<open>set a \<union> (\<Union>i\<in>{0..<length (x # xs)}. set ((x # xs) ! i)) 
        = set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A' ! i)) \<union> set x\<close> 
      by presburger
  qed
  then show "\<exists>a' A'. (\<Prod>i\<in>{0..length (rev (x#xs))}. (\<Sum>j\<in>{0..length ((a#rev(x#xs))!i)-1}.
              (a#rev(x#xs))!i!j))
            =(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            \<and> (set a \<union> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> length a' > 0 \<and> (\<forall>i<length A'. length (A'!i) > 0)"
    using 103 \<open>length a'' > 0\<close> \<open>\<forall>i<length A''. length (A''!i) > 0\<close>
    by blast
qed

lemma prod_sum_sum_prod:
  fixes A :: "real list list"
  assumes "length A > 0" "\<forall>i<length A. length (A!i) > 0"
  shows "\<exists>A'. (\<Prod>i\<in>{0..length (rev A)-1}. (\<Sum>j\<in>{0..length ((rev A)!i)-1}. ((rev A)!i)!j))
          = (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. (A'!i)!j))
          \<and> (\<Union>i\<in>{0..<length A}. set (A!i)) = (\<Union>i\<in>{0..<length A'}. set (A'!i))
          \<and> (length A' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
proof -
  obtain a :: "real list" and AA :: "real list list" where "a= A!(length A-1) 
    \<and> AA = take (length A-1) A"
    by blast
  then have a_defn:"length a > 0 \<and> (\<forall>i<length AA. length (AA!i) > 0) \<and> A = AA@[a]"
    using assms One_nat_def Suc_pred append.right_neutral diff_is_0_eq diff_self_eq_0 drop_eq_Nil 
      id_take_nth_drop length_remove_nth less_Suc_eq nth_take remove_nth_take_drop
    by metis
  then have "a#rev(AA) = rev A"
    by auto
  then have "\<exists>a' A'. (\<Prod>i\<in>{0..length (rev AA)}. (\<Sum>j\<in>{0..length ((a#rev(AA))!i)-1}.
              (a#rev(AA))!i!j))
            =(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            \<and> (set a \<union> (\<Union>i\<in>{0..<length AA}. set (AA!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> length a' > 0 \<and> (\<forall>i<length A'. length (A'!i) > 0)"
    using prod_sum_sum_prod_overcomplicated a_defn
    by blast
  then obtain a' A' where a'_defn:"(\<Prod>i\<in>{0..length (rev A)-1}. (\<Sum>j\<in>{0..length ((rev(A))!i)-1}.
              (rev(A))!i!j))
            =(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            \<and> (set a \<union> (\<Union>i\<in>{0..<length AA}. set (AA!i))) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> length a' > 0 \<and> (\<forall>i<length A'. length (A'!i) > 0)"
    using a_defn
    by auto
  then have a'_defn2:"(\<Prod>i\<in>{0..length (rev A)-1}. (\<Sum>j\<in>{0..length ((rev(A))!i)-1}.
              (rev(A))!i!j))
            =(\<Sum>i\<in>{0..length A'}. (\<Prod>j\<in>{0..length ((a'#A')!i)-1}. ((a'#A')!i)!j))
            \<and> (\<Union>i\<in>{0..<length A}. set (A!i)) 
              = (set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
            \<and> length a' > 0 \<and> (\<forall>i<length A'. length (A'!i) > 0)"
  proof -
    have "{0..<length AA} = {0..<length A-1}"
      by (simp add: a_defn)
    then have "(set a \<union> (\<Union>i\<in>{0..<length AA}. set (AA!i)))
      = (set (A!(length A-1)) \<union> (\<Union>i\<in>{0..<length A-1}. set ((take (length A-1) A)!i)))"
      using \<open>a = A ! (length A - 1) \<and> AA = take (length A - 1) A\<close> 
      by blast
    then have "(set a \<union> (\<Union>i\<in>{0..<length AA}. set (AA!i)))
      = (set (A!(length A-1)) \<union> (\<Union>i\<in>{0..<length A-1}. set (A!i)))"
      by force
    then have "(set a \<union> (\<Union>i\<in>{0..<length AA}. set (AA!i)))
      = (\<Union>i\<in>{0..length A-1}. set (A!i))"
      using UN_Un 
      by force
    then have "(set a \<union> (\<Union>i\<in>{0..<length AA}. set (AA!i)))
      = (\<Union>i\<in>{0..<length A}. set (A!i))"
      using assms(1) setlistequiv
      by metis
    then show ?thesis
      using a'_defn
      by presburger
  qed
  then obtain AA' where AA'_defn:"AA'=(a'#A')"
    by metis
  then have "(\<Prod>i\<in>{0..length (rev A)-1}. (\<Sum>j\<in>{0..length ((rev(A))!i)-1}.
              (rev(A))!i!j))
            =(\<Sum>i\<in>{0..length AA'-1}. (\<Prod>j\<in>{0..length (AA'!i)-1}. (AA'!i)!j))
          \<and> (\<Union>i\<in>{0..<length A}. set (A!i)) = (\<Union>i\<in>{0..<length AA'}. set (AA'!i))
          \<and> (length AA' > 0) \<and> (\<forall>i<length AA'. length (AA'!i) > 0)"
  proof -
    have AAp1:"(length AA' > 0) \<and> (\<forall>i<length AA'. length (AA'!i) > 0)"
      using AA'_defn a'_defn in_set_conv_nth length_pos_if_in_set list.set_intros(1) set_ConsD
      by metis
    have "(\<Union>i\<in>{0..<length A}. set (A!i)) = (\<Union>i\<in>{0..<length AA'}. set (AA'!i))"
    proof -
      have "{0..0} \<union> {1..<length AA'} = {0..<length AA'}"
        using AAp1 
        by auto
      have "(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
        = ((\<Union>i\<in>{0..0}. set (AA'!i)) \<union> (\<Union>i\<in>{1..<length AA'}. set (AA'!i)))"
        using AA'_defn 
        by force
      then have "(set a' \<union> (\<Union>i\<in>{0..<length A'}. set (A'!i)))
        = (\<Union>i\<in>{0..<length AA'}. set (AA'!i))"
        using UN_Un \<open>{0..0} \<union> {1..<length AA'} = {0..<length AA'}\<close> 
        by metis
      then show ?thesis
        using a'_defn2
        by presburger
    qed
    then show ?thesis
      using AAp1 a'_defn2 AA'_defn
      by simp
  qed
  then show ?thesis 
    by blast
qed

lemma prod_sum_sum_prod_fun:
  fixes A :: "('a \<Rightarrow> real) list list"
  assumes "length A > 0" "\<forall>i<length A. length (A!i) > 0"
  shows "\<exists>A'. \<forall>y. (\<Prod>i\<in>{0..length (rev A)-1}. (\<Sum>j\<in>{0..length ((rev A)!i)-1}. (((rev A)!i)!j) y))
          = (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
          \<and> (\<Union>i\<in>{0..<length A}. set (A!i)) = (\<Union>i\<in>{0..<length A'}. set (A'!i))
          \<and> (length A' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
proof (insert assms, induction A)
  case Nil
  then show ?case 
    by blast
next
  case (Cons x xs)
  then show ?case
  proof (cases "length xs>0")
    case True
    then have "length xs > 0 \<and> (\<forall>i\<in>{0..<length xs}. length (xs!i)>0)"
      using Suc_less_eq atLeastLessThan_iff length_Suc_conv nth_Cons_Suc Cons
      by (metis (no_types, opaque_lifting))
    then obtain A' where A'_defn:"\<forall>y. (\<Prod>i\<in>{0..length (rev xs)-1}. 
      (\<Sum>j\<in>{0..length ((rev xs)!i)-1}. (((rev xs)!i)!j) y)) =
       (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A' ! i) - 1}. (A'!i!j) y)) \<and>
       (\<Union>i\<in>{0..<length xs}. set (xs!i)) =
       (\<Union>i\<in>{0..<length A'}. set (A'!i))
       \<and> (length A' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
      using Cons 
      by auto
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                ((rev(x#xs))!i!j) y))
              = (\<Prod>i\<in>{0..length ((rev xs)@[x])-1}. (\<Sum>j\<in>{0..length (((rev xs)@[x])!i)-1}.
                (((rev xs)@[x])!i!j) y))"
      by simp
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                ((rev(x#xs))!i!j) y))
              =(\<Prod>i\<in>{0..length (rev xs)-1}\<union>{length (rev xs)}. (\<Sum>j\<in>{0..length (((rev xs)@[x])!i)-1}.
                (((rev xs)@[x])!i!j) y))"
      using \<open>length xs > 0\<close> length_rev One_nat_def Suc_pred Un_insert_right add_diff_cancel_right' 
        atLeastAtMost_iff diff_less finite_atLeastAtMost linorder_not_less list.size(4) mult.commute 
        nat_less_le prod.cl_ivl_Suc prod.insert sup_bot.right_neutral zero_less_one
      by (smt (verit, best) rev.simps(2))
    then have 1:"\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                  ((rev(x#xs))!i!j) y))
              =(\<Prod>i\<in>{0..length (rev xs)-1}. (\<Sum>j\<in>{0..length (((rev xs)@[x])!i)-1}.
                  (((rev xs)@[x])!i!j) y))
                * (\<Prod>i\<in>{length (rev xs)}. (\<Sum>j\<in>{0..length (((rev xs)@[x])!i)-1}.
                  (((rev xs)@[x])!i!j) y))"
      by (smt (verit, ccfv_threshold) One_nat_def Suc_pred True 
          \<open>\<forall>y. (\<Prod>i = 0..length (rev (x # xs)) - 1. 
            \<Sum>j = 0..length (rev (x # xs) ! i) - 1. (rev (x # xs) ! i ! j) y) 
          = (\<Prod>i = 0..length (rev xs @ [x]) - 1. \<Sum>j = 0..length ((rev xs @ [x]) ! i) - 1. 
            ((rev xs @ [x]) ! i ! j) y)\<close> add_diff_cancel_right' atLeastLessThan0 atLeastLessThan_iff
          finite.intros(1) length_rev linorder_not_less list.size(4) mult_cancel_left2 nat_less_le 
          prod.cl_ivl_Suc prod.empty prod.insert rev.simps(2))
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                  ((rev(x#xs))!i!j) y))
              =(\<Prod>i\<in>{0..length (rev xs)-1}. (\<Sum>j\<in>{0..length (((rev xs))!i)-1}.
                  (((rev xs))!i!j) y))
                * (\<Prod>i\<in>{length (rev xs)}. (\<Sum>j\<in>{0..length (((rev xs)@[x])!i)-1}.
                  (((rev xs)@[x])!i!j) y))"
    proof -
      have "\<forall>i\<le>length (rev xs)-1. (((rev xs))!i) = ((((rev xs)@[x]))!i)"
        using Cons_nth_drop_Suc One_nat_def Suc_eq_plus1 bot_nat_0.not_eq_extremum diff_diff_cancel 
          diff_diff_left diff_less drop_Suc_Cons le_imp_less_Suc length_drop linorder_not_less 
          list.size(4) nth_Cons_0 nth_Cons_pos nth_append zero_less_diff 
        by (smt (verit, best) True length_rev)
      then have "\<forall>i\<in>{0..length (rev xs)-1}. (((rev xs))!i) = ((((rev xs)@[x]))!i)"
        by presburger
      then show ?thesis
        using 1
        by simp
    qed
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                    ((rev(x#xs))!i!j) y))
              =(\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A' ! i) - 1}. (A'!i!j) y))
                * (\<Prod>i\<in>{length (rev xs)}. (\<Sum>j\<in>{0..length (((rev xs)@[x])!i)-1}.
                    (((rev xs)@[x])!i!j) y))"
      using A'_defn
      by presburger
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                    ((rev(x#xs))!i!j) y))
              =(\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A' ! i) - 1}. (A'!i!j) y))
                * (\<Sum>j\<in>{0..length x-1}. (x!j) y)"
      using add_gr_0 empty_iff finite.intros(1) sum.cong
        mult.commute mult_cancel_right1 nth_append_length prod.empty prod.insert
      by (metis (no_types, lifting))
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                    ((rev(x#xs))!i!j) y))
              =(\<Sum>k\<in>{0..length x-1}. (\<Sum>i\<in>{0..length A'-1}. 
                (\<Prod>j\<in>{0..length ((A')!i)-1}. (((A')!i)!j) y)) * (x!k) y)"
      using sum.cong sum_distrib_left
      by (smt (verit))
    then have 98:"\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                    ((rev(x#xs))!i!j) y))
              =(\<Sum>k\<in>{0..length x-1}. (\<Sum>i\<in>{0..length A'-1}. 
                (x!k) y * (\<Prod>j\<in>{0..length ((A')!i)-1}. (((A')!i)!j) y)))"
      using sum.cong sum_distrib_right mult.commute
      by (smt (verit))
    then have "\<forall>y. (\<Sum>i = 0..length x - 1.
            \<Sum>j = 0..length A' - 1.
               (x ! i) y * (\<Prod>ja = 0..length (A' ! j) - 1. (A' ! j ! ja) y)) =
        (\<Sum>i = 0..Suc (length x - 1) * Suc (length A' - 1) - 1.
            (x ! (i div Suc (length A' - 1))) y *
            (\<Prod>j = 0..length (A' ! (i mod Suc (length A' - 1))) - 1.
                (A' ! (i mod Suc (length A' - 1)) ! j) y))"
      using sum_sum_nat_fun [where ?n="length x-1" and ?m="length A'-1" and ?g="\<lambda>i y. (x!i) y"
          and ?h="\<lambda>i y. \<Prod>j\<in>{0..length ((A')!i)-1}. (((A')!i)!j) y"]
      by blast
    then have 99:"\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                    ((rev(x#xs))!i!j) y))=
        (\<Sum>i = 0..Suc (length x - 1) * Suc (length A' - 1) - 1.
            (x ! (i div Suc (length A' - 1))) y *
            (\<Prod>j = 0..length (A' ! (i mod Suc (length A' - 1))) - 1.
                (A' ! (i mod Suc (length A' - 1)) ! j) y))"
      using 98 
      by presburger
    {fix i :: nat
      have "length (A'!(i mod (Suc (length A' - 1)))) > 0"
        using A'_defn One_nat_def Suc_pred mod_less_divisor 
        by presburger
      then have "\<forall>y. (x!(i div (Suc (length A'-1)))) y 
                  * (\<Prod>j\<in>{0..length ((A')!(i mod (Suc (length A'-1))))-1}. 
                    (((A')!(i mod (Suc (length A'-1))))!j) y)
                =(\<Prod>j\<in>{0..length ((A')!(i mod (Suc (length A'-1))))}. 
                    ((((A')!(i mod (Suc (length A'-1))))@[x!(i div (Suc (length A'-1)))])!j) y)"
        using prod_mult_fun
        by blast}
    then have 100:"\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                      ((rev(x#xs))!i!j) y)) =
              (\<Sum>i\<in>{0..Suc (length x-1) * Suc (length A'-1)-1}. 
                (\<Prod>j\<in>{0..length ((A')!(i mod (Suc (length A'-1))))}. 
                  ((((A')!(i mod (Suc (length A'-1))))@[x!(i div (Suc (length A'-1)))])!j) y))"
      using 99 
      by presburger
    let ?f="\<lambda>i. (A'!(i mod (Suc (length A'-1))))@[x!(i div (Suc (length A'-1)))]"
    obtain A'' where A''_defn:"A'' = list_from_fun (((Suc (length x-1)) * (Suc (length A'-1)))) ?f"
      by blast
    then have 101:"length A'' = ((Suc (length x-1)) * (Suc (length A'-1)))"
      using list_from_fun_length
      by (metis (no_types, lifting))
    then have 102:"\<forall>i<length A''. A''!i = ?f i"
      using A''_defn list_from_fun_correct list_from_fun_length
      by auto
    then have 103:"\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                      ((rev(x#xs))!i!j) y)) =
              (\<Sum>i\<in>{0..length A''-1}. (\<Prod>j\<in>{0..length (A''!i)-1}. ((A''!i)!j) y))"
    proof -
      have "\<forall>i<length A''. length (A''!i)-1 = length (A'!(i mod (Suc (length A'-1))))"
        by (metis diff_Suc_1 length_append_singleton 102)
      then show ?thesis
        using 100 101 102 
        by simp
    qed
    then have "length A'' > 0"
      using 101 mult_pos_pos zero_less_Suc
      by metis
    then have "\<forall>i<length A''. length (A''!i) > 0"
      using A''_defn
      by (smt (verit, best) Suc_pred add_diff_cancel_left' diff_Suc_eq_diff_pred leD 
          length_append_singleton length_drop list_from_fun_correct list_from_fun_length 
          nat.simps(3) nat_less_le nth_drop zero_less_diff zero_less_one zero_order(1))
    then have "(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)) 
                = (\<Union>i\<in>{0..<length A''}. set (A''!i))"
    proof -
      have "(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))
        = (\<Union>i\<in>{0..0}. set ((x#xs)!i)) \<union>
          (\<Union>i\<in>{1..<length (x#xs)}. set ((x#xs)!i))"
      proof -
        have "{1..<length (x#xs)}\<union>{0..0}={0..<length (x#xs)}"
          by fastforce
        then show ?thesis
          using UN_Un Un_assoc
          by blast
      qed
      then have "(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))
        = (\<Union>i\<in>{1..<length (x#xs)}. set ((x#xs)!i)) \<union> set x"
        by auto
      then have "(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))
        = (\<Union>i\<in>{0..<length xs}. set (xs!i)) \<union> set x"
      proof -
        have "\<forall>i\<in>{1..<length (x#xs)}. set ((x#xs)!i) = set (xs!(i-1))"
          by auto
        then show ?thesis
          using \<open>(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))
            = (\<Union>i\<in>{1..<length (x#xs)}. set ((x#xs)!i))
            \<union> set x\<close>
          by force
      qed
      then have "(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))
        = (\<Union>i\<in>{0..<length A'}. set (A'!i))
        \<union> set x"
        using A'_defn 
        by presburger
      have "(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x
        = (\<Union>i\<in>{0..<length A''}. set (A''!i))"
      proof -
        {fix b :: "'a \<Rightarrow> real"
          {assume "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x"
            then have "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<or> b\<in>set x"
              by blast
            then have "b\<in>(\<Union>i\<in>{0..<length A''}. set (A''!i))"
            proof (cases "b\<in>set x")
              case True
              then obtain i where "b=x!i \<and> i < length x"
                using nth_index index_less_size_conv
                by metis
              then show ?thesis
              proof -
                have "i * (Suc (length A'-1)) < length A''"
                  using \<open>b=x!i \<and> i < length x\<close> 101 One_nat_def Suc_mult_less_cancel1 Suc_pred True 
                    length_pos_if_in_set less_Suc_eq_le mult.commute zero_less_Suc less_or_eq_imp_le
                  by (metis (no_types, lifting))
                have "\<And>j k. j\<ge>k*(Suc (length A'-1)) \<and> j <(Suc k) * (Suc (length A'-1))
                  \<longrightarrow> j div (Suc (length A'-1)) = k"
                  by (simp add: div_nat_eqI mult.commute)
                then have "\<And>j k. j\<ge>k*(Suc (length A'-1)) \<and> j <(Suc k) * (Suc (length A'-1))
                  \<longrightarrow> x!k \<in> set (?f j)"
                  by simp
                then have "b\<in>set (A''!(i * (Suc (length A'-1))))"
                  using 102 \<open>b=x!i \<and> i < length x\<close> \<open>i * (Suc (length A'-1)) < length A''\<close>
                  by auto
                then have "b\<in>set (A''!((i* (Suc (length A'-1))))) 
                  \<and> ((i* (Suc (length A'-1)))) < length A''"
                  using \<open>i * (Suc (length A'-1)) < length A''\<close>
                  by blast
                then show ?thesis
                  by auto
              qed
              next
                case False
                then have "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i))"
                  using \<open>b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<or> b\<in>set x\<close>
                  by blast
                then obtain i where "b\<in>set (A'!i) \<and> i<length A'"
                  by force
                then have "b\<in>set (?f i)"
                  by fastforce
                then show "b\<in>(\<Union>i\<in>{0..<length A''}. set (A''!i))"
                proof -
                  have "length A'' \<ge> Suc (length A') - 1"
                    using 101 
                    by simp
                  then have "(i+1)\<le> length A''"
                    using \<open>b\<in>set (A'!i) \<and> i<length A'\<close>
                    by force
                  then have "b\<in>set (A''!i)"
                    using 102 \<open>b\<in>set (?f i)\<close>
                    by fastforce
                  then show ?thesis
                    using \<open>(i+1)\<le> length A''\<close>
                    by fastforce
                qed
              qed}
          then have oneway:"b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x
            \<Longrightarrow> b\<in>(\<Union>i\<in>{0..<length A''}. set (A''!i))"
            by blast
          {assume "b\<in>(\<Union>i\<in>{0..<length A''}. set (A''!i))"
            then have "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x"
            proof -
              have "length A'>0"
                using A'_defn 
                by blast
              then obtain i where "b\<in>set (A''!i) \<and> i<length A''"
                using \<open>b\<in>(\<Union>i\<in>{0..<length A''}. set (A''!i))\<close>
                by force
              then have "b\<in>set (?f i) \<and> i<length A''"
                using 102 
                by metis
              then have "b\<in>set (A'!(i mod Suc (length A'-1))) \<or> b=(x!(i div Suc (length A'-1)))"
                by auto
              then have "b\<in>set (A'!(i mod Suc (length A'-1))) \<or> b\<in>set x"
              proof (cases "b\<in>set(A'!(i mod Suc (length A'-1)))")
                case True
                then show ?thesis
                  by blast
              next
                case False
                then have "b=(x!(i div Suc (length A'-1)))"
                  using \<open>b\<in>set (A'!(i mod Suc (length A'-1))) \<or> b=(x!(i div Suc (length A'-1)))\<close>
                  by blast
                then have "i div Suc (length A'-1) < length x"
                  by (metis "101" Cons.prems(1) Cons.prems(2) One_nat_def Suc_pred 
                     \<open>b \<in> set (A' ! (i mod Suc (length A' - 1)) @ [x ! (i div Suc (length A' - 1))])
                      \<and> i < length A''\<close> div_less_iff_less_mult gr0_conv_Suc nth_Cons_0)
                then show ?thesis
                  using \<open>b=(x!(i div Suc (length A'-1)))\<close>
                  by auto
              qed
              then show ?thesis
              proof -
                have "(i mod Suc (length A'-1)) < Suc (length A'-1)"
                  by fastforce
                then have "(i mod Suc (length A'-1)) < length A'"
                  using \<open>length A'>0\<close>
                  by linarith
                then show ?thesis
                  using \<open>b\<in>set(A'!(i mod Suc (length A'-1))) \<or> b\<in>set x\<close>
                  by auto
              qed
            qed}
          then have "(b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)) \<union> set x)
            = (b\<in>(\<Union>i\<in>{0..<length A''}. set (A''!i)))"
            using oneway 
            by linarith}
        then show ?thesis
          by blast 
      qed
      then show ?thesis
        using \<open>(\<Union>i\<in>{0..<length (x # xs)}. set ((x # xs) ! i)) 
          = (\<Union>i\<in>{0..<length A'}. set (A' ! i)) \<union> set x\<close> 
        by presburger
      qed
    then show ?thesis
      using 103 \<open>length A'' > 0\<close> \<open>\<forall>i<length A''. length (A''!i) > 0\<close>
      by blast
  next
    case False
    then have "length xs = 0"
      by blast
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                ((rev(x#xs))!i!j) y))
              = (\<Prod>i\<in>{0..0}. (\<Sum>j\<in>{0..length ([x]!i)-1}. (([x]!i)!j) y))"
      by auto
    then have "\<forall>y. (\<Prod>i\<in>{0..length (rev (x#xs))-1}. (\<Sum>j\<in>{0..length ((rev(x#xs))!i)-1}.
                ((rev(x#xs))!i!j) y))
              = (\<Sum>j\<in>{0..length x-1}. (x!j) y)"
      by auto
    then have "\<exists>A'. \<forall>y. (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
              = (\<Sum>j\<in>{0..length x-1}. (x!j) y)
              \<and> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)) 
                = (\<Union>i\<in>{0..<length A'}. set (A'!i))
              \<and> (length A' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
    proof -
      {fix A' :: "('a \<Rightarrow> real) list list"
        assume A'_defn:"A' = list_of_list x"
        then have ln1:"length A' > 0"
          by (metis Cons.prems(1) Cons.prems(2) lollen nth_Cons_0)
        then have ln2:"\<forall>i<length A'. length (A'!i) > 0"
          using lollenlen \<open>A' = list_of_list x\<close>
          by force
        have ln3:"length A' = length x"
          using lollen \<open>A'=list_of_list x\<close> assms
          by metis
        have "\<forall>i\<in>{0..<length x}. A'!i!0 = x!i"
          using lolcorrect
          by (metis \<open>A' = list_of_list x\<close> nth_Cons_0)
        then have "\<forall>y. (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
                  = (\<Sum>j\<in>{0..length A'-1}. (x!j) y)"
        proof -
          have "{0..length A'-1} = {0..<length A'}"
            using ln1 ln3
            by (metis Suc_diff_1 atLeastLessThanSuc_atLeastAtMost)
          then have "\<forall>i\<in>{0..<length A'}. length (A'!i) = 1"
            using lollenlen A'_defn 
            by force
          then have "\<forall>y. (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
                    = (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..0}. ((A'!i)!j) y))"
            using \<open>{0..length A'-1} = {0..<length A'}\<close>
            by auto
          then have "\<forall>y. (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
                    = (\<Sum>i\<in>{0..length A'-1}. ((A'!i)!0) y)"
            by simp
          then show ?thesis
            using \<open>\<forall>i\<in>{0..<length x}. A'!i!0 = x!i\<close> ln3 \<open>{0..length A' - 1} = {0..<length A'}\<close> 
            by auto
        qed
        then have "(\<Union>i\<in>{0..<length [x]}. set ([x]!i)) 
            = (\<Union>i\<in>{0..<length A'}. set (A'!i))"
        proof -
          {fix b :: "'a \<Rightarrow> real"
            {assume "b\<in>(\<Union>i\<in>{0..<length [x]}. set ([x]!i))"
              then have "b\<in>set x"
                by auto
              then obtain i where i_defn:"i\<in>{0..<length x} \<and> b = x!i"
                by (metis atLeastLessThan_iff bot_nat_0.extremum in_set_conv_nth)
              then have "b=A'!i!0"
                using \<open>\<forall>i\<in>{0..<length x}. A'!i!0 = x!i\<close> 
                by presburger
              then have "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i))"
                by (metis UN_iff atLeastLessThan_iff i_defn ln2 ln3 nth_mem)
              then have "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i))"
                using setlistequiv 
                by fastforce}
            then have oneway:"b\<in>(\<Union>i\<in>{0..<length [x]}. set ([x]!i))
              \<Longrightarrow> b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i))"
              by blast
            {assume "b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i))"
              then have "b\<in>set x"
              proof -
                obtain i' where i'_defn:"i'\<in>{0..<length A'} \<and> b\<in>set (A'!i')"
                  using \<open>b \<in> (\<Union>i\<in>{0..<length A'}. set (A' ! i))\<close> 
                  by blast
                then have "i'\<ge>0 \<and> i' \<le> length A'-1" 
                  by fastforce
                then have "length A' \<ge> 1"
                  using \<open>length A'>0\<close>
                  by linarith
                then have "i'\<ge>0 \<and> i' < length A'" 
                  using \<open>i'\<ge>0 \<and> i' \<le> length A'-1\<close>
                  by linarith
                then have "set (A'!i') \<noteq> {}"
                  using i'_defn
                  by fastforce
                then have "i'\<in>{0..<length A'}"
                  using \<open>i'\<ge>0 \<and> i' < length A'\<close> 
                  by fastforce
                then have "i'\<in>{0..<length x}"
                  by (simp add: ln3)                
                then have "list_of_list x!i' = [x!i']"
                  using lolcorrect assms i'_defn ln3
                  by fast
                then show ?thesis
                  using False \<open>A' = list_of_list x\<close>  
                    \<open>i' \<in> {0..<length x}\<close> atLeastLessThan_iff i'_defn in_set_dropD 
                    list.set_intros(2) nth_mem set_ConsD
                  by simp
              qed
              then have "b\<in>(\<Union>i\<in>{0..<length [x]}. set ([x]!i))"
                using setlistequiv
                by simp}
            then have "(b\<in>(\<Union>i\<in>{0..<length [x]}. set ([x]!i)))
                = (b\<in>(\<Union>i\<in>{0..<length A'}. set (A'!i)))"
              using oneway
              by blast}
          then show ?thesis
            by blast
        qed
        then have "(\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i))
          = (\<Union>i\<in>{0..<length A'}. set (A'!i))"
          using \<open>length xs = 0\<close>
          by blast
        then have "\<forall>y. (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
              = (\<Sum>j\<in>{0..length x-1}. (x!j) y)
              \<and> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)) 
                = (\<Union>i\<in>{0..<length A'}. set (A'!i))
              \<and> (length A' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
          using ln1 ln2
          by (metis \<open>\<forall>y. (\<Sum>i = 0..length A' - 1. \<Prod>j = 0..length (A' ! i) - 1. (A' ! i ! j) y) 
            = (\<Sum>j = 0..length A' - 1. (x ! j) y)\<close> ln3)}
      then show "\<exists>A'. \<forall>y. (\<Sum>i\<in>{0..length A'-1}. (\<Prod>j\<in>{0..length (A'!i)-1}. ((A'!i)!j) y))
              = (\<Sum>j\<in>{0..length x-1}. (x!j) y)
              \<and> (\<Union>i\<in>{0..<length (x#xs)}. set ((x#xs)!i)) 
                = (\<Union>i\<in>{0..<length A'}. set (A'!i))
              \<and> (length A' > 0) \<and> (\<forall>i<length A'. length (A'!i) > 0)"
        by meson
    qed          
    then show ?thesis
      by (smt (verit, ccfv_threshold) 
          \<open>\<forall>y. (\<Prod>i = 0..length (rev (x # xs)) - 1. \<Sum>j = 0..length (rev (x # xs) ! i) - 1. 
            (rev (x # xs) ! i ! j) y) = (\<Sum>j = 0..length x - 1. (x ! j) y)\<close>)
  qed
qed

lemma integrable_mults_pre:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real" and M :: "'a measure"
  assumes fpint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x))"
  shows fint:"\<forall>n. integrable M (f n)" 
    and fnint:"\<forall>n. \<forall>m>0. integrable M (\<lambda>x. (f n x)^m)"
    and f2int:"\<forall>n. integrable M (\<lambda>x. (f n x)^2)"
    and SIint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Sum>i\<in>{0..length I}. f (I!i) x))"
    and Sint:"\<forall>n. integrable M (\<lambda>x. (\<Sum>i\<in>{0..n}. f i x))"
    and SpIint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Sum>i\<in>{0..<length I}. (\<Prod>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
    and SIpint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
proof -
  have fpint2:"\<And>I. length I > 0 \<Longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x))"
    using fpint 
    by blast
  show fint:"\<forall>n. integrable M (f n)"
  proof -
    {fix n :: nat
      {fix I :: "nat list"
        assume "I = [n]"
        then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x))"
          using fpint emeasure_eq_AE
          by blast}}
    then show ?thesis
      by auto
  qed
  show fnint:"\<forall>n. \<forall>m>0. integrable M (\<lambda>x. (f n x)^m)"
  proof -
    {fix n m :: nat
      assume "m>0"
      have "integrable M (\<lambda>x. (f n x)^m)"
      proof -
        have 3:"\<And>x. (\<Prod>i\<in>{0..<length (replicate m n)}. f ((replicate m n)!i) x) = (f n x)^m"
        proof (induction m)
          case 0
          then show ?case 
            by auto
        next
          case (Suc l)
          then have 1:"replicate (Suc l) n = (replicate l n) @ [n]"
            using replicate_append_same replicate_Suc
            by metis
          then have "\<And>x. (\<Prod>i\<in>{0..<length (replicate (Suc l) n)}. f ((replicate (Suc l) n)!i) x)
            = (\<Prod>i\<in>{0..<Suc l}. f (((replicate l n)@[n])!i) x)"
            using replicate_append_same
            by simp
          then have "\<And>x. (\<Prod>i\<in>{0..<length (replicate (Suc l) n)}. f ((replicate (Suc l) n)!i) x)
            = (\<Prod>i\<in>{0..<l}. f (((replicate l n)@[n])!i) x) 
              * (\<Prod>i\<in>{l..l}. f (((replicate l n)@[n])!i) x)"
            by auto
          then have 2:"\<And>x. (\<Prod>i\<in>{0..<length (replicate (Suc l) n)}. f ((replicate (Suc l) n)!i) x)
            = (\<Prod>i\<in>{0..<l}. f (((replicate l n)@[n])!i) x) * (f n x)"
            using length_replicate nth_append_length prod.cong 
              replicate_Suc replicate_append_same prod.atLeast0_lessThan_Suc 
            by (metis (mono_tags, lifting))
          have "\<And>x. (\<Prod>i\<in>{0..<length (replicate (Suc l) n)}. f ((replicate (Suc l) n)!i) x)
            = (\<Prod>i\<in>{0..<l}. f ((replicate l n)!i) x) * (f n x)"
          proof -
            have "\<forall>i\<in>{0..<l}. (((replicate (Suc l) n))!i) = ((replicate l n)!i)"
              using atLeastLessThan_iff less_SucI less_Suc_eq_le nth_replicate
              by metis
            then show "\<And>x. (\<Prod>i\<in>{0..<length (replicate (Suc l) n)}. f ((replicate (Suc l) n)!i) x)
            = (\<Prod>i\<in>{0..<l}. f ((replicate l n)!i) x) * (f n x)"
              using 1 2 prod.cong replicate_append_same
              by (metis (mono_tags, lifting)) 
          qed
          then show ?case 
            using Suc 
            by auto
        qed
        then show "integrable M (\<lambda>x. (f n x)^m)"
        proof -
          have "length (replicate m n)>0"
            using \<open>m>0\<close>
            by simp
          then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length (replicate m n)}. f ((replicate m n)!i) x))"
            using fpint2 [where ?I="replicate m n"]
            by blast
          then show ?thesis
            using 3 
            by simp
        qed
      qed}
    then show ?thesis
      by blast
  qed
  then show f2int:"\<forall>n. integrable M (\<lambda>x. (f n x)^2)"
    by auto
  show SIint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Sum>i\<in>{0..length I}. f (I!i) x))"
    using fint 
    by auto
  show Sint:"\<forall>n. integrable M (\<lambda>x. (\<Sum>i\<in>{0..n}. f i x))"
    using fint
    by auto
  show SpIint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Sum>i\<in>{0..<length I}. (\<Prod>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
  proof -
    {fix I :: "nat list list"
      assume ass1:"length I > 0 \<and> (\<forall>i\<in>{0..<length I}. length (I!i) > 0)"
      then have "\<forall>i\<in>{0..<length I}. integrable M (\<lambda>x. (\<Prod>j\<in>{0..<length (I!i)}. f ((I!i)!j) x))"
        using fpint 
        by blast
      then have "integrable M (\<lambda>x. (\<Sum>i\<in>{0..<length I}. (\<Prod>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
        using ass1 
        by fast}
    then show ?thesis
      by blast
  qed
  show SIpint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
  proof -
    {fix I :: "nat list list"
      assume ass1:"length I > 0 \<and> (\<forall>i\<in>{0..<length I}. length (I!i) > 0)"
      then obtain J :: "('a \<Rightarrow> real) list list" where J_defn:"J = map (\<lambda>x. map (\<lambda>i. f i) x) I"
        by blast
      then have "length J = length I \<and> (\<forall>i\<in>{0..<length J}. length (J!i) = length (I!i))"
        by fastforce
      then have ass2:"length J > 0 \<and> (\<forall>i\<in>{0..<length J}. length (J!i) > 0)"
        using ass1
        by auto
      then have "{0..length (rev J) - 1} = {0..<length (rev J)}"
        using length_rev Suc_diff_1 atLeastLessThanSuc_atLeastAtMost
        by metis
      have "\<forall>i\<in>{0..<length J}. {0..length ((rev J)!i) - 1} = {0..<length ((rev J)!i)}"
      proof -
        {fix i :: nat
          assume "i\<in>{0..<length J}"
          then have "i<length J"
            by fastforce
          then have "length ((rev J)!i) = length (J!(length J - Suc i))"
            using rev_nth 
            by metis
          then have "length ((rev J)!i) > 0"
            using ass2 
            by simp
          then have "{0..length ((rev J)!i) - 1} = {0..<length ((rev J)!i)}"
            using One_nat_def Suc_pred atLeastLessThanSuc_atLeastAtMost
            by metis}
        then show ?thesis
          by blast
      qed
      then have "\<forall>i\<in>{0..<length J}. \<forall>j\<in>{0..<length (J!i)}. J!i!j = f (I!i!j)"
        using J_defn
        by auto
      then have "\<forall>x. \<forall>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x)
        = (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)"
        using \<open>length J = length I \<and> (\<forall>i\<in>{0..<length J}. length (J!i) = length (I!i))\<close>
        by simp
      then have "\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
        = (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x))"
        using \<open>length J = length I \<and> (\<forall>i\<in>{0..<length J}. length (J!i) = length (I!i))\<close>
        by simp
      have "\<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)) 
            = (\<Prod>i\<in>{0..<length (rev J)}. (\<Sum>j\<in>{0..<length ((rev J)!i)}. ((rev J)!i!j) x))"
      proof -
        {fix i :: nat
          assume "i\<in>{0..<length J}"
          then have "i<length J"
            using ass2
            by fastforce
          then have "\<forall>x. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x) 
            = (\<Sum>j\<in>{0..<length ((rev J)!(length J - Suc i))}. ((rev J)!(length J - Suc i)!j) x)"
            using \<open>i<length J\<close> rev_nth length_rev rev_rev_ident
            by metis}
        then have "\<forall>x. \<forall>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x) 
            = (\<Sum>j\<in>{0..<length ((rev J)!(length J - Suc i))}. ((rev J)!(length J - Suc i)!j) x)"
          by blast
        then have "\<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)) 
            = (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length ((rev J)!(length J - Suc i))}. 
              ((rev J)!(length J - Suc i)!j) x))"
          using \<open>\<forall>x. \<forall>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x) 
            = (\<Sum>j\<in>{0..<length ((rev J)!(length J - Suc i))}. ((rev J)!(length J - Suc i)!j) x)\<close>
          by simp
        {fix x :: 'a
          have "\<And>g. (\<Prod>i\<in>{0..<length J}. g i) = (\<Prod>i\<in>{0..<length J}. g (length J - Suc i))"
            by (metis add.right_neutral prod.atLeastLessThan_rev)
          then have "(\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length ((rev J)!i)}. ((rev J)!i!j) x))
              = (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length ((rev J)!(length J - Suc i))}. 
                ((rev J)!(length J - Suc i)!j) x))"
            by blast}
        then have "\<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)) 
            = (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length ((rev J)!i)}. ((rev J)!i!j) x))"
          using \<open>\<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)) 
            = (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length ((rev J)!(length J - Suc i))}. 
              ((rev J)!(length J - Suc i)!j) x))\<close>
          by presburger
        then show "\<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)) 
            = (\<Prod>i\<in>{0..<length (rev J)}. (\<Sum>j\<in>{0..<length ((rev J)!i)}. ((rev J)!i!j) x))"
          using length_rev
          by metis
      qed
      have "\<forall>a\<in>(\<Union>i\<in>{0..<length J}. set (J ! i)). \<exists>j. a = f j"
        using J_defn
        by auto
      have "\<exists>J'. \<forall>x. (\<Prod>i\<in>{0..length (rev J)-1}. (\<Sum>j\<in>{0..length ((rev J)!i)-1}. (((rev J)!i)!j) x))
              = (\<Sum>i\<in>{0..length J'-1}. (\<Prod>j\<in>{0..length (J'!i)-1}. ((J'!i)!j) x)) \<and>
             (\<Union>i\<in>{0..<length J}. set (J ! i)) = (\<Union>i\<in>{0..<length J'}. set (J' ! i)) \<and>
             0 < length J' \<and> (\<forall>i<length J'. 0 < length (J' ! i))"
        using prod_sum_sum_prod_fun [where ?A="J"] ass2 
        by auto
      then have "\<exists>J'. \<forall>x. (\<Prod>i\<in>{0..<length (rev J)}. 
                (\<Sum>j\<in>{0..<length ((rev J)!i)}. (((rev J)!i)!j) x))
              = (\<Sum>i\<in>{0..length J'-1}. (\<Prod>j\<in>{0..length (J'!i)-1}. ((J'!i)!j) x)) \<and>
             (\<Union>i\<in>{0..<length J}. set (J ! i)) = (\<Union>i\<in>{0..<length J'}. set (J' ! i)) \<and>
             0 < length J' \<and> (\<forall>i<length J'. 0 < length (J' ! i))"
        using \<open>{0..length (rev J) - 1} = {0..<length (rev J)}\<close>
          \<open>\<forall>i\<in>{0..<length J}. {0..length ((rev J)!i) - 1} = {0..<length ((rev J)!i)}\<close>
        by auto
      then have "\<exists>J'. \<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x))
              = (\<Sum>i\<in>{0..length J'-1}. (\<Prod>j\<in>{0..length (J'!i)-1}. ((J'!i)!j) x)) \<and>
             (\<Union>i\<in>{0..<length J}. set (J ! i)) = (\<Union>i\<in>{0..<length J'}. set (J' ! i)) \<and>
             0 < length J' \<and> (\<forall>i<length J'. 0 < length (J' ! i))"
        using \<open>\<forall>x. (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x)) 
            = (\<Prod>i\<in>{0..<length (rev J)}. (\<Sum>j\<in>{0..<length ((rev J)!i)}. ((rev J)!i!j) x))\<close>
        by presburger
      then obtain J' where J'_defn:"\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
              = (\<Sum>i\<in>{0..length J'-1}. (\<Prod>j\<in>{0..length (J'!i)-1}. ((J'!i)!j) x)) \<and>
             (\<Union>i\<in>{0..<length J}. set (J ! i)) = (\<Union>i\<in>{0..<length J'}. set (J' ! i)) \<and>
             0 < length J' \<and> (\<forall>i<length J'. 0 < length (J' ! i))"
        using \<open>\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
          = (\<Prod>i\<in>{0..<length J}. (\<Sum>j\<in>{0..<length (J!i)}. (J!i!j) x))\<close>
        by presburger
      then have "\<forall>i<length J'. \<forall>j<length (J'!i). J'!i!j \<in> (\<Union>k\<in>{0..<length J'}. set (J'!k))"
        by fastforce
      then have "\<forall>i<length J'. \<forall>j<length (J'!i). J'!i!j \<in> (\<Union>k\<in>{0..<length J}. set (J!k))"
        using J'_defn 
        by presburger
      then have "\<forall>i<length J'. \<forall>j<length (J'!i). \<exists>k. J'!i!j = f k"
        using \<open>\<forall>a\<in>\<Union>i\<in>{0..<length J}. set (J ! i). \<exists>j. a = f j\<close> 
        by presburger
      then have "\<forall>i<length J'. \<forall>j<length (J'!i). f (SOME k. J'!i!j = f k) = J'!i!j"
        by (simp add: verit_sko_ex')
      then obtain I' where I'_defn:"I' = map (\<lambda>y. map (\<lambda>x. (SOME i. x = f i)) y) J'"
        by blast
      then have "length I'>0 \<and> (\<forall>i\<in>{0..<length I'}. length (I'!i)>0)"
        using J'_defn 
        by simp
      then have "\<forall>i<length I'. \<forall>j<length (I'!i). f (I'!i!j) = J'!i!j"
        using \<open>\<forall>i<length J'. \<forall>j<length (J'!i). f (SOME k. J'!i!j = f k) = J'!i!j\<close>
          I'_defn
        by auto
      then have "\<forall>i\<in>{0..<length I'}. \<forall>j\<in>{0..<length (I'!i)}. f (I'!i!j) = J'!i!j"
        by auto
      then have "\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
              = (\<Sum>i\<in>{0..<length I'}. (\<Prod>j\<in>{0..<length (I'!i)}. f ((I'!i)!j) x))"
      proof -
        have "{0..length I'-1} = {0..<length I'}"
          using \<open>length I'>0 \<and> (\<forall>i\<in>{0..<length I'}. length (I'!i)>0)\<close>
          by (metis Suc_diff_1 atLeastLessThanSuc_atLeastAtMost)
        then have I'_len:"length I' = length J' 
          \<and> (\<forall>i\<in>{0..length I'-1}. length (I'!i) = length (J'!i))"
          using I'_defn 
          by simp
        then have "\<forall>i\<in>{0..<length I'}. {0..length (I'!i)-1} = {0..<length (I'!i)}"
          using \<open>length I'>0 \<and> (\<forall>i\<in>{0..<length I'}. length (I'!i)>0)\<close>
          by (metis Suc_diff_1 atLeastLessThanSuc_atLeastAtMost)
        then have "\<forall>i\<in>{0..length I'-1}. \<forall>j\<in>{0..length (I'!i)-1}. f (I'!i!j) = J'!i!j"
          using \<open>\<forall>i\<in>{0..<length I'}. \<forall>j\<in>{0..<length (I'!i)}. f (I'!i!j) = J'!i!j\<close>
            \<open>{0..length I'-1} = {0..<length I'}\<close> 
          by blast
        then have "\<forall>x. \<forall>i\<in>{0..length I'-1}. (\<Prod>j\<in>{0..length (I'!i)-1}. f (I'!i!j) x)
          = (\<Prod>j\<in>{0..length (I'!i)-1}. (J'!i!j) x)"
          using I'_defn
          by fastforce
        then have "\<forall>x. \<forall>i\<in>{0..length I'-1}. (\<Prod>j\<in>{0..length (I'!i)-1}. f (I'!i!j) x)
          = (\<Prod>j\<in>{0..length (J'!i)-1}. (J'!i!j) x)"
          using I'_len 
          by metis
        then have "\<forall>x. (\<Sum>i\<in>{0..length I'-1}. (\<Prod>j\<in>{0..length (I'!i)-1}. f (I'!i!j) x))
          = (\<Sum>i\<in>{0..length I'-1}. (\<Prod>j\<in>{0..length (J'!i)-1}. (J'!i!j) x))"
          by simp
        then have "\<forall>x. (\<Sum>i\<in>{0..length I'-1}. (\<Prod>j\<in>{0..length (I'!i)-1}. f (I'!i!j) x))
          = (\<Sum>i\<in>{0..length J'-1}. (\<Prod>j\<in>{0..length (J'!i)-1}. (J'!i!j) x))"
          using I'_len 
          by metis
        then have "\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
              = (\<Sum>i\<in>{0..length I'-1}. (\<Prod>j\<in>{0..length (I'!i)-1}. f ((I'!i)!j) x))"
          using J'_defn 
          by presburger
        then show "\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
              = (\<Sum>i\<in>{0..<length I'}. (\<Prod>j\<in>{0..<length (I'!i)}. f ((I'!i)!j) x))"
          using \<open>\<forall>i\<in>{0..<length I'}. {0..length (I'!i)-1} = {0..<length (I'!i)}\<close>
            \<open>{0..length I'-1} = {0..<length I'}\<close>
          by simp
      qed
      then have "integrable M (\<lambda>x. (\<Sum>i\<in>{0..<length I'}. 
        (\<Prod>j\<in>{0..<length (I'!i)}. f ((I'!i)!j) x)))"
        using SpIint \<open>length I'>0 \<and> (\<forall>i\<in>{0..<length I'}. length (I'!i)>0)\<close>
        by blast
      then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x)))"
        using \<open>\<forall>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x))
              = (\<Sum>i\<in>{0..<length I'}. (\<Prod>j\<in>{0..<length (I'!i)}. f ((I'!i)!j) x))\<close>
        by presburger}
    then show ?thesis
      by blast
  qed
qed

lemma (in finite_measure) integrable_mults:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes fpint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x))"
  shows fint:"\<forall>n. integrable M (f n)" 
    and fnint:"\<forall>n m. integrable M (\<lambda>x. (f n x)^m)"
    and f2int:"\<forall>n. integrable M (\<lambda>x. (f n x)^2)"
    and SIint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Sum>i\<in>{0..length I}. f (I!i) x))"
    and Sint:"\<forall>n. integrable M (\<lambda>x. (\<Sum>i\<in>{0..n}. f i x))"
    and SpIint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Sum>i\<in>{0..<length I}. (\<Prod>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
    and SIpint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
proof -
  show fint:"\<forall>n. integrable M (f n)" 
    using integrable_mults_pre fpint 
    by blast
  show fnint:"\<forall>n m. integrable M (\<lambda>x. (f n x)^m)"
  proof -
    {fix n m :: nat
      have "integrable M (\<lambda>x. (f n x)^m)"
      proof (cases "m=0")
        case True
        then have "(\<lambda>x. (f n x)^m) = (\<lambda>x. 1)"
          by simp
        then show ?thesis 
          by simp
      next
        case False
        then have "m>0"
          by blast
        then show ?thesis
          using fpint integrable_mults_pre(2)
          by metis
      qed}
    then show ?thesis
      by blast
  qed
  then show f2int:"\<forall>n. integrable M (\<lambda>x. (f n x)^2)"
    using integrable_mults_pre fpint
    by blast
  show SIint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Sum>i\<in>{0..length I}. f (I!i) x))"
    using integrable_mults_pre(4) fpint
    by blast
  show Sint:"\<forall>n. integrable M (\<lambda>x. (\<Sum>i\<in>{0..n}. f i x))"
    using integrable_mults_pre fpint
    by blast
  show SpIint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Sum>i\<in>{0..<length I}. (\<Prod>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
    using integrable_mults_pre(6) fpint
    by blast
  show SIpint:"\<forall>I. length I > 0 \<longrightarrow> (\<forall>i\<in>{0..<length I}. length (I!i) > 0) \<longrightarrow>
      integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f ((I!i)!j) x)))"
    using integrable_mults_pre(7) fpint
    by blast
qed

subsection\<open>Kolmogorov inequality: more general than the typical statement,
as there is no requirement for independent random variables, but random variables can be
dependent on natural filtrations from sequences of other random variables\<close>
lemma (in prob_space) kolmogorov_inequality: 
  fixes f g :: "nat \<Rightarrow> 'a \<Rightarrow> real" 
    and m :: nat
    and \<epsilon> :: real
  assumes fpint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x))" and
    gint:"\<forall>n. integrable M (g n)" and
    fexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M g borel) (f (Suc n)) x = 0" and
    epos:"\<epsilon>>0" and
    fadg:"\<forall>n. f n \<in> borel_measurable (filtration_sequence n M g borel)"
  shows "prob {x\<in>space M. Max ((\<lambda>k. \<bar>(\<Sum>i\<in>{0..k}. f i x)\<bar>) ` {0..m}) \<ge> \<epsilon>} 
    \<le> (\<Sum>i\<in>{0..m}. expectation (\<lambda>x. (f i x)^2)) / (\<epsilon>^2)"
proof -
  have fint:"\<forall>n. integrable M (f n)"
    using fpint integrable_mults
    by blast
  have fexptr:"\<forall>n. \<forall>k>n. AE x in M. (real_cond_exp M (filtration_sequence n M g borel) (f k)) x = 0"
    using real_cond_exp_Suc_r_imp_AE_geq fint fexp gint 
    by blast
  have f2int:"\<forall>n. integrable M (\<lambda>x. (f n x)^2)"
    using fpint integrable_mults
    by presburger
  have fijint:"\<forall>j k. integrable M (\<lambda>x. f j x * f k x)"
  proof -
    {fix j k :: nat
      fix I :: "nat list"
      assume "I = [j,k]"
      then have "length I > 0"
        by simp
      then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x))"
        using fpint 
        by blast
      then have "integrable M (\<lambda>x. f j x * f k x)"
        using \<open>I = [j,k]\<close>
        by simp}
    then show ?thesis
      by auto
  qed
  have fmes:"\<forall>n. f n \<in> borel_measurable M"
    using fint 
    by blast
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
  have fpintm:"\<forall>I m. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (m+1+I!i) x))"
    using fpint 
    by fastforce
  have fint1m:"\<forall>n m. integrable M (f (m+1+n))"
    using fpint integrable_mults 
    by blast
  have fmesm:"\<forall>n m. f (m+1+n) \<in> borel_measurable M"
    using fint1m
    by blast
  have "\<forall>n. ?S n \<in> borel_measurable (?F n)"
    using 0 atLeastAtMost_iff borel_measurable_sum
    by metis
  have Sint:"\<forall>n. integrable M (?S n)"
    using fint
    by auto
  have Sijint:"\<forall>j k. integrable M (\<lambda>x. (?S j x) * (?S k x))"
  proof -
    {fix j k :: nat
      fix I :: "nat list list"
      assume "I = [list_from_fun (Suc j) (\<lambda>x. nat x), list_from_fun (Suc k) (\<lambda>x. nat x)]"
      then have "length I > 0 \<and> (\<forall>i\<in>{0..<length I}. length (I!i)>0)"
        using \<open>I = [list_from_fun (Suc j) (\<lambda>x. nat x), list_from_fun (Suc k) (\<lambda>x. nat x)]\<close> 
          list_from_fun_length
        by (metis One_nat_def atLeastLessThan_iff cancel_comm_monoid_add_class.diff_cancel 
            length_Cons length_greater_0_conv less_Suc_eq less_one list.size(3) nth_Cons')
      then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. (\<Sum>j\<in>{0..<length (I!i)}. f (I!i!j) x)))"
        using fpint integrable_mults
        by presburger
      then have "integrable M (\<lambda>x. (\<Sum>l\<in>{0..<length (list_from_fun (Suc j) (\<lambda>x. nat x))}. 
        f ((list_from_fun (Suc j) (\<lambda>x. nat x))!l) x) 
          * (\<Sum>l\<in>{0..<length (list_from_fun (Suc k) (\<lambda>x. nat x))}. 
            f ((list_from_fun (Suc k) (\<lambda>x. nat x))!l) x))"
        using \<open>I = [list_from_fun (Suc j) (\<lambda>x. nat x), list_from_fun (Suc k) (\<lambda>x. nat x)]\<close>
        by auto
      then have "\<forall>n. \<forall>x. (\<Sum>j\<in>{0..<length (list_from_fun (Suc n) (\<lambda>x. nat x))}. 
        f ((list_from_fun (Suc n) (\<lambda>x. nat x))!j) x) = ?S n x"
      proof -
        have "\<forall>n. \<forall>x. \<forall>l<length (list_from_fun (Suc n) (\<lambda>q. nat q)). 
          f ((list_from_fun (Suc n) (\<lambda>q. nat q))!l) x = f l x"
          using list_from_fun_correct list_from_fun_length nat_int
          by metis
        then have "\<forall>n. {0..<length (list_from_fun (Suc n) (\<lambda>x. nat x))} = {0..n}"
          using list_from_fun_length 
          by (metis atLeastLessThanSuc_atLeastAtMost)
        then have "\<forall>n. \<forall>x. \<forall>l\<in>{0..<length (list_from_fun (Suc n) (\<lambda>q. nat q))}. 
          f ((list_from_fun (Suc n) (\<lambda>q. nat q))!l) x = f l x"
          using \<open>\<forall>n. \<forall>x. \<forall>l<length (list_from_fun (Suc n) (\<lambda>q. nat q)). 
            f ((list_from_fun (Suc n) (\<lambda>q. nat q))!l) x = f l x\<close>
          by (meson atLeastLessThan_iff)
        then show ?thesis
          using \<open>\<forall>n. {0..<length (list_from_fun (Suc n) (\<lambda>x. nat x))} = {0..n}\<close>
          by simp
      qed
      then have "integrable M (\<lambda>x. (?S j x) * (?S k x))"
        using \<open>integrable M (\<lambda>x. (\<Sum>l\<in>{0..<length (list_from_fun (Suc j) (\<lambda>x. nat x))}. 
          f ((list_from_fun (Suc j) (\<lambda>x. nat x))!l) x) 
            * (\<Sum>l\<in>{0..<length (list_from_fun (Suc k) (\<lambda>x. nat x))}. 
              f ((list_from_fun (Suc k) (\<lambda>x. nat x))!l) x))\<close>
        by presburger}
    then show ?thesis
      by blast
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
            using fpint integrable_mults(7) 
              \<open>length ?I > 0 \<and> (\<forall>i\<in>{0..<length ?I}. length (?I!i) > 0)\<close>
            by presburger
          then have "integrable M (\<lambda>x. (f (Suc k) x)^2)"
            using fpint integrable_mults 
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
            using fpint integrable_mults(7) 
              \<open>length ?I2 > 0 \<and> (\<forall>i\<in>{0..<length ?I2}. length (?I2!i) > 0)\<close>
            by presburger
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
            using fpint integrable_mults(3)
            by meson
          then show ?thesis 
            by auto
        qed
        then have "expectation (\<lambda>x. (\<Sum>i\<in>{0..Suc k}. f i x)^2) = 
          expectation (\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2) + (f (Suc k) x)^2) 
          + expectation (\<lambda>x. 2 * (\<Sum>i\<in>{0..k}. f i x) * (f (Suc k) x))"
          using Bochner_Integration.integral_add [where ?M="M" and ?f="\<lambda>x. (\<Sum>i\<in>{0..k}. (f i x)^2)"
              and ?g="\<lambda>x. (f (Suc k) x)^2"] 2 fpint integrable_mults(3)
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
  then have "prob (?T m) \<le> expectation (\<lambda>x. (\<Sum>i\<in>{0..m}. (f i x)^2)) / (\<epsilon>^2)"
    using \<open>prob (?T m) \<le> expectation (\<lambda>x. (?S m x)^2) / (\<epsilon>^2)\<close>
    by presburger
  then show ?thesis
    using fpint integrable_mults(3) Bochner_Integration.integral_sum 
      [where ?I="{0..m}" and ?M="M" and ?f="f"]
    by simp
qed

lemma emeasure_measure_inf:
  fixes A :: "'a set" and M :: "'a measure"
  assumes "emeasure M A = \<infinity>"
  shows "measure M A = 0"
  using measure_def real_of_ereal_enn2ereal enn2real_top infinity_ennreal_def assms
  by metis

lemma lim_add_const:
  fixes f :: "nat \<Rightarrow> real" and c l :: real
  assumes "lim f = l" "convergent f"
  shows "lim (\<lambda>n. f n + c) = l + c" "convergent (\<lambda>n. f n + c)"
proof -
  have "f \<longlonglongrightarrow> l"
    using assms lim_conv
    by blast
  then have "\<forall>r>0. \<exists>N. \<forall>n\<ge>N. norm (f n - l) < r"
    using LIMSEQ_iff
    by blast
  then have "\<forall>r>0. \<exists>N. \<forall>n\<ge>N. norm ((\<lambda>n. f n + c) n - (l + c)) < r"
    by simp
  then have "(\<lambda>n. f n + c) \<longlonglongrightarrow> l + c"
    using LIMSEQ_iff
    by blast
  then show "lim (\<lambda>n. f n + c) = l + c" "convergent (\<lambda>n. f n + c)"
    using convergentI limI 
    by auto+
qed

lemma lim_neg:
  fixes f :: "nat \<Rightarrow> real" and c l :: real
  assumes "lim f = l" "convergent f"
  shows "lim (\<lambda>n. - f n) = - l"
proof -
  have "f \<longlonglongrightarrow> l"
    using assms lim_conv
    by blast
  then have 0:"\<forall>r>0. \<exists>N. \<forall>n\<ge>N. norm (f n - l) < r"
    using LIMSEQ_iff
    by blast
  then have "\<forall>r>0. \<exists>N. \<forall>n\<ge>N. norm (- f n - (- l)) < r"
    by force
  then have "(\<lambda>n. -f n) \<longlonglongrightarrow> -l"
    using LIMSEQ_iff
    by blast
  then show "lim (\<lambda>n. -f n) = -l"
    using limI 
    by auto
qed

lemma (in finite_measure) LIMSEQ_meas_conv_Un_1:
  fixes A :: "nat \<Rightarrow> 'a set" and B :: "'a set"
  assumes "B=(\<Union>n\<in>{0::nat..}. A n)" "\<forall>n. A n \<in> sets M" "\<forall>n. A n \<subseteq> A (Suc n)"
  shows "(\<lambda>n. measure M (A n)) \<longlonglongrightarrow> measure M B"
proof -
  have 99:"\<forall>n. \<forall>m>n. A n \<subseteq> A m"
    using assms(3) lift_Suc_mono_le
    by (metis nless_le)
  have 0:"\<forall>n. measure M B = measure M (A n) + measure M (B - A n)"
  proof -
    have 01:"\<forall>n. A n \<subseteq> B \<and> B \<in> sets M \<and> (B - A n) \<in> sets M"
      using assms SUP_upper atLeast_iff less_Suc_eq_le zero_less_Suc
        image_subset_iff sets.Diff sets.countable_UN
      by metis
    then have "\<forall>n. B = (A n) \<union> (B - (A n)) \<and> (A n) \<inter> (B - (A n)) = {}"
      by blast
    then show ?thesis
      using 01 assms(2) finite_measure_Union
      by metis
  qed
  have 2:"\<forall>n. \<forall>k\<ge>n. measure M (A k) = measure M (A n) + measure M (A k - A n)"
  proof -
    have "\<forall>n. \<forall>k\<ge>n. A k = (A n) \<union> (A k - (A n)) \<and> (A n) \<inter> (A k - (A n)) = {}"
      using assms(3) lift_Suc_mono_le nat_less_le 
      by blast
    then show ?thesis
      using Un_Diff_cancel assms(2) finite_measure_Union'
      by metis
  qed
  have "\<forall>n. measure M (A (Suc n)) \<ge> measure M (A n)"
    using assms(2,3) finite_measure_mono
    by metis
  then have mon:"incseq (\<lambda>n. measure M (A n))"
    by (simp add: incseq_Suc_iff)
  have bnd:"\<exists>B. \<forall>n. measure M (A n) \<le> B"
    using bounded_measure emeasure_finite
    by metis
  then have conv:"convergent (\<lambda>n. measure M (A n))"
    using mon bnd convergent_def incseq_convergent 2
    by metis
  then show ?thesis
  proof -
    {fix n :: nat
      have "A 0 \<union> (\<Union>i\<in>{0..n}. A (Suc i) - A i) = A (Suc n)"
      proof (induction n)
        case 0
        then show ?case using 99 by auto
      next
        case (Suc m)
        have "{0..Suc m} = {0..m} \<union> {Suc m}"
          by fastforce
        then have "A 0 \<union> (\<Union>i\<in>{0..Suc m}. A (Suc i) - A i) = A 0 \<union> (\<Union>i\<in>{0..m}. A (Suc i) - A i) 
          \<union> (A (Suc (Suc m)) - A (Suc m))"
          by blast
        then show ?case 
          using assms(3) Suc 
          by auto
      qed}
    then have "\<forall>n. A 0 \<union> (\<Union>i\<in>{0..n}. A (Suc i) - A i) = A (Suc n)"
      by argo
    have "A 0 \<inter> (\<Union>i\<in>{0..}. A (Suc i) - A i) = {}"
    proof -
      {fix n :: nat
        have "A 0 \<inter> (\<Union>i\<in>{0..n}. A (Suc i) - A i) = {}"
        proof (induction n)
          case 0
          then show ?case using assms(3) by auto
        next
          case (Suc m)
          have "{0..Suc m} = {0..m} \<union> {Suc m}"
            by fastforce
          then have "(\<Union>i\<in>{0..Suc m}. A (Suc i) - A i) = (\<Union>i\<in>{0..m}. A (Suc i) - A i) 
            \<union> (A (Suc (Suc m)) - A (Suc m))"
            by blast
          then show ?case 
            using assms(3) lift_Suc_mono_le Suc 
            by blast
        qed}
      then show ?thesis 
        by fastforce
    qed
    have "A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i) = (\<Union>i\<in>{0..}. A i)"
    proof -
      show ?thesis
      proof -
        {fix x :: 'a
          {assume "x\<in>(\<Union>i\<in>{0..}. A i)"
            then obtain n where "x\<in>A n"
              by fast
            then have "x\<in>A 0 \<union> (\<Union>i\<in>{0..n}. A (Suc i) - A i)"
              using assms(3) \<open>\<forall>n. A 0 \<union> (\<Union>i\<in>{0..n}. A (Suc i) - A i) = A (Suc n)\<close>
              by auto
            then have "x\<in>A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i)"
              by blast}
          {assume "x\<in>A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i)"
            then obtain n where "x\<in>A (Suc n)"
              using \<open>\<forall>n. A 0 \<union> (\<Union>i\<in>{0..n}. A (Suc i) - A i) = A (Suc n)\<close>
              by blast
            then have "x\<in>(\<Union>i\<in>{0..Suc n}. A i)"
              by auto
            then have "x\<in>(\<Union>i\<in>{0..}. A i)"
              by blast}
          then have "(x\<in>(\<Union>i\<in>{0..}. A i)) = (x\<in>A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i))"
            using \<open>x \<in> \<Union> (A ` {0..}) \<Longrightarrow> x \<in> A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i)\<close> 
            by linarith}
        then show ?thesis
          by auto
      qed
    qed
    then have "(\<Union>i\<in>{0..}. A (Suc i) - A i) = (\<Union>i\<in>{0..}. A i) - A 0"
      using \<open>A 0 \<inter> (\<Union>i\<in>{0..}. A (Suc i) - A i) = {}\<close>
      by auto
    then have 1:"B = A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i)"
      using assms(1) \<open>A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i) = (\<Union>i\<in>{0..}. A i)\<close>
      by argo
    have ins:"\<Union> (range (\<lambda>n. A (Suc n) - A n)) \<in> sets M
      \<and> range (\<lambda>n. A (Suc n) - A n) \<subseteq> sets M"
      using assms(2) 
      by fast
    then have "\<forall>n. \<forall>m\<noteq>n. (A (Suc n) - A n) \<inter> (A (Suc m) - A m) = {}"
      using 99 Diff_Int2 Diff_Int_distrib Diff_Int_distrib2 Diff_disjoint Int_Diff 
        inf.strict_order_iff less_trans_Suc linorder_neqE_nat assms(3) Diff_eq_empty_iff
      by (smt (verit))
    then have "\<forall>n m. m\<noteq>n \<longrightarrow> (A (Suc n) - A n) \<inter> (A (Suc m) - A m) = {}"
      by blast
    then have disj:"disjoint_family (\<lambda>n. A (Suc n) - A n)"
      using disjoint_family_on_def 
      by blast
    {fix n :: nat
      have "(\<Union>i\<in>{0..n}. A (Suc i) - A i) = (A (Suc n) - A 0)"
      proof (induction n)
        case 0
        then show ?case by simp
      next
        case (Suc m)
        then have "{0..Suc m} = {0..m}\<union>{Suc m}" by auto
        then have "(\<Union>i\<in>{0..Suc m}. A (Suc i) - A i) 
          = (A (Suc m) - A 0) \<union> (A (Suc (Suc m)) - A (Suc m))"
          using Suc 
          by auto
        then show ?case
          using \<open>\<And>n. A 0 \<union> (\<Union>i\<in>{0..n}. A (Suc i) - A i) = A (Suc n)\<close> 
          by auto
      qed}
    then have 20:"\<forall>n. (\<Union>i\<in>{0..n}. A (Suc i) - A i) = (A (Suc n) - A 0)"
      by blast
    have "A 0 \<in> sets M \<and> (\<Union>i\<in>{0..}. A (Suc i) - A i) \<in> sets M" 
      using assms(2) 
      by blast
    then have 3:"measure M B = measure M (A 0) + measure M (\<Union>i\<in>{0..}. A (Suc i) - A i)"
      using 0 \<open>A 0 \<union> (\<Union>i\<in>{0..}. A (Suc i) - A i) = \<Union> (A ` {0..})\<close> assms(1) 
        \<open>(\<Union>i\<in>{0..}. A (Suc i) - A i) = \<Union> (A ` {0..}) - A 0\<close>
      by metis
    then have 40:"measure M B = measure M (A 0) + (lim (\<lambda>n. (\<Sum>i<n. measure M (A (Suc i) - A i))))"
    proof -
      have "measure M (\<Union>i. A (Suc i) - A i) = (\<Sum>i. measure M (A (Suc i) - A i))"
        using ins disj finite_measure_UNION [where ?A="\<lambda>n. A (Suc n) - A n"] sums_unique 
        by blast
      then have "measure M (\<Union>i\<in>{0..}. A (Suc i) - A i) 
        = lim (\<lambda>n. \<Sum>i<n. measure M (A (Suc i) - A i))"
        by (simp add: suminf_eq_lim)
      then show ?thesis using 3 
        by argo
    qed
    {fix n :: nat
      have "finite {0..<n} \<and> (\<lambda>n. A (Suc n) - A n) ` {0..<n} \<subseteq> sets M 
        \<and> disjoint_family_on (\<lambda>n. A (Suc n) - A n) {0..<n}"
        using ins disj disjoint_family_on_def
        by force
      then have "(\<Sum>i\<in>{0..<n}. measure M (A (Suc i) - A i)) 
        = measure M (\<Union>i\<in>{0..<n}. (A (Suc i) - A i))"
        by (simp add: finite_measure_finite_Union)
      then have "(\<Sum>i<n. measure M (A (Suc i) - A i)) = measure M (\<Union>i<n. (A (Suc i) - A i))"
        using lessThan_atLeast0 
        by presburger}
    then have 30:"lim (\<lambda>n. \<Sum>i<n. measure M (A (Suc i) - A i)) 
      = lim (\<lambda>n. measure M (\<Union>i<n. (A (Suc i) - A i)))"
      by presburger
    have 50:"measure M B = measure M (A 0) + lim (\<lambda>n. measure M (A n - A 0))"
    proof -
      have "\<And>n. (\<Union>i\<in>{0..n}. A (Suc i) - A i) = (\<Union>i<Suc n. A (Suc i) - A i)"
        by fastforce
      then have "\<forall>n>0. (\<Union>i<n. A (Suc i) - A i) = (A n - A 0)"
        using 20 Suc_pred
        by (metis (no_types, lifting))
      then have "\<forall>n. (\<Union>i<n. A (Suc i) - A i) = (A n - A 0)"
        using Diff_cancel SUP_bot_conv(2) gr_zeroI lessThan_iff less_nat_zero_code
        by (metis (mono_tags, lifting))
      then have "lim (\<lambda>n. measure M (\<Union>i<n. (A (Suc i) - A i))) = lim (\<lambda>n. measure M (A n - A 0))"
        by simp
      then have "lim (\<lambda>n. (\<Sum>i<n. measure M (A (Suc i) - A i))) = lim (\<lambda>n. measure M (A n - A 0))"
        using 30 
        by argo
      then show ?thesis
        using 40 
        by argo
    qed
    then have "measure M B = measure M (A 0) + lim (\<lambda>n. measure M (A n)) - measure M (A 0)"
    proof -
      {fix n :: nat
        have "A 0 \<subseteq> A n"
          using assms(3) lift_Suc_mono_le zero_le
          by metis
        then have "measure M (A n - A 0) = measure M (A n) - measure M (A 0)"
          by (simp add: assms(2) measure_Diff)}
      then have "lim (\<lambda>n. measure M (A n - A 0)) = lim (\<lambda>n. measure M (A n) - measure M (A 0))"
        by simp
      then have "lim (\<lambda>n. measure M (A n - A 0)) = lim (\<lambda>n. measure M (A n) + (-measure M (A 0)))"
        by simp
      then have "lim (\<lambda>n. measure M (A n - A 0)) = lim (\<lambda>n. measure M (A n)) + (-measure M (A 0))"
        using lim_add_const conv 
        by presburger
      then show ?thesis
        using 50 
        by simp
    qed
    then show ?thesis
      using conv convergent_LIMSEQ_iff
      by auto
  qed
qed

lemma (in finite_measure) LIMSEQ_meas_conv_Un:
  fixes A :: "nat \<Rightarrow> 'a set" 
  defines "B\<equiv>(\<Union>n\<in>{0::nat..}. A n)"
  assumes "\<forall>n. A n \<in> sets M" "\<forall>n. A n \<subseteq> A (Suc n)"
  shows "(\<lambda>n. measure M (A n)) \<longlonglongrightarrow> measure M B"
  using assms LIMSEQ_meas_conv_Un_1 by blast

lemma (in finite_measure) LIMSEQ_meas_conv_In_1:
  fixes A :: "nat \<Rightarrow> 'a set" and B :: "'a set"
  assumes "B=(\<Inter>n\<in>{0::nat..}. A n)" "\<forall>n. A n \<in> sets M" "\<forall>n. A (Suc n) \<subseteq> A n"
  shows "(\<lambda>n. measure M (A n)) \<longlonglongrightarrow> measure M B"
proof -
  have "B \<in> sets M"
    using assms(1,2)
    by blast
  have "\<forall>n. A n \<subseteq> space M"
    using assms(2)
    by (simp add: sets.sets_into_space)
  have bound:"\<forall>n. -measure M (A n) \<le> 0"
    by simp
  have "\<forall>n. measure M (A (Suc n)) \<le> measure M (A n)"
    using assms(2,3) finite_measure_mono
    by metis
  then have "\<forall>n. -measure M (A (Suc n)) \<ge> -measure M (A n)"
    by auto
  then have "incseq (\<lambda>n. -measure M (A n))"
    by (simp add: incseq_SucI)
  then have conv:"convergent (\<lambda>n. -measure M (A n))"
    using bound convergent_def incseq_convergent
    by metis
  have conv2:"convergent (\<lambda>n. measure M (space M) - measure M (A n))"
  proof -
    have bound2:"\<forall>n. measure M (space M) - measure M (A n) \<le> measure M (space M)"
      by simp
    then have "incseq (\<lambda>n. measure M (space M) - measure M (A n))"
      using \<open>incseq (\<lambda>n. -measure M (A n))\<close>
      by (simp add: incseq_Suc_iff)
    then show ?thesis
      using bound2 convergent_def incseq_convergent
      by metis
  qed
  let ?cA = "\<lambda>n. space M - A n"
  let ?cB = "(\<Union>n\<in>{0..}. ?cA n)"
  have "?cB = space M - B \<and> ?cB \<in> sets M"
    using assms(1) \<open>B\<in>sets M\<close>
    by auto
  then have 0:"measure M ?cB = measure M (space M) - measure M B"
    using \<open>B\<in>sets M\<close> finite_measure_compl 
    by presburger
  have 1:"\<forall>n. ?cA n \<subseteq> ?cA (Suc n)"
    using assms(3) \<open>\<forall>n. A n \<subseteq> space M\<close>
    by fastforce
  have 2:"\<forall>n. ?cA n \<in> sets M"
    using assms(2)
    by simp
  then have 3:"\<forall>n. measure M (?cA n) = measure M (space M) - measure M (A n)"
    using finite_measure_compl assms(2) 
    by presburger
  then have "(\<lambda>n. measure M (?cA n)) \<longlonglongrightarrow> measure M ?cB"
    using LIMSEQ_meas_conv_Un 1 2 
    by metis
  then have "(\<lambda>n. measure M (space M) - measure M (A n)) \<longlonglongrightarrow> measure M ?cB"
    using 3 
    by auto
  then have "measure M B = measure M (space M) - lim (\<lambda>n. measure M (space M) - measure M (A n))"
    using 0 conv2
    by (simp add: limI)
  then have "measure M B = measure M (space M) - lim (\<lambda>n. (-measure M (A n)) + measure M (space M))"
    by auto
  then have "measure M B = measure M (space M) - (lim (\<lambda>n. -measure M (A n)) + measure M (space M))"
    using lim_add_const conv 
    by presburger
  then have "measure M B = - lim (\<lambda>n. -measure M (A n))"
    by argo
  then show ?thesis
    using lim_neg conv convergentD limI tendsto_minus_cancel_left
    by metis
qed

lemma (in finite_measure) LIMSEQ_meas_conv_In:
  fixes A :: "nat \<Rightarrow> 'a set"
  defines "B\<equiv>(\<Inter>n\<in>{0::nat..}. A n)" 
  assumes "\<forall>n. A n \<in> sets M" "\<forall>n. A (Suc n) \<subseteq> A n"
  shows "(\<lambda>n. measure M (A n)) \<longlonglongrightarrow> measure M B"
  using LIMSEQ_meas_conv_In_1 assms by blast

lemma (in prob_space) LIMSEQ_meas_seq:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real" and fr :: "'a \<Rightarrow> real"
  assumes "\<forall>n. f n \<in> borel_measurable M" "fr \<in> borel_measurable M"
  shows "(AE x in M. (\<lambda>n. f n x) \<longlonglongrightarrow> (fr x)) =
    (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>k\<in>{n..}. {x\<in>space M. \<bar>f k x - fr x\<bar> \<ge> \<delta>})) \<longlonglongrightarrow> 0)"
proof -
  let ?rec = "\<lambda>n::nat. 1/(real n)"
  let ?recsuc = "\<lambda>n::nat. 1/(real (Suc n))"
  let ?B = "\<lambda>n \<delta>. {x\<in>space M. \<bar>f n x - fr x\<bar> \<ge> \<delta>}"
  let ?B\<delta> = "\<lambda>\<delta>. (\<Inter>n\<in>{0::nat..}. \<Union>k\<in>{n..}. ?B k \<delta>)"
  have subs:"\<forall>i j. i < j \<longrightarrow> ?B\<delta> j \<subseteq> ?B\<delta> i"
    by force
  have "\<forall>n. (\<lambda>x. \<bar>f n x - fr x\<bar>) \<in> borel_measurable M"
    using assms borel_measurable_diff borel_measurable_abs 
    by blast
  then have 9:"\<And>n \<delta>. {x\<in>space M. \<bar>f n x - fr x\<bar> \<ge> \<delta>} \<in> sets M"
    using borel_measurable_iff_ge
    by metis
  then have 0:"\<And>n \<delta>. (\<Union>k\<in>{n..}. {x\<in>space M. \<bar>f n x - fr x\<bar> \<ge> \<delta>}) \<in> sets M"
    by blast
  have 1:"\<And>n \<delta>. (\<Union>k\<in>{Suc n..}. ?B k \<delta>) \<subseteq> (\<Union>k\<in>{n..}. ?B k \<delta>)"
    by fastforce
  have 2:"\<And>\<delta>. ?B\<delta> \<delta> = (\<Inter>n\<in>{0..}. (\<Union>k\<in>{n..}. ?B k \<delta>))"
    by blast
  {fix \<delta> :: real
    have "(\<lambda>n. measure M (\<Union>k\<in>{n..}. ?B k \<delta>)) \<longlonglongrightarrow> measure M (?B\<delta> \<delta>)"
      using 0 1 2 LIMSEQ_meas_conv_In [where ?A="\<lambda>n. \<Union>k\<in>{n..}. ?B k \<delta>"] 
      by simp}
  then have "\<And>\<delta>. (\<lambda>n. measure M (\<Union>k\<in>{n..}. ?B k \<delta>)) \<longlonglongrightarrow> measure M (?B\<delta> \<delta>)"
    by blast
  then have 99:"{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} = (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
  proof -
    {fix x :: 'a
      {assume "x\<in>{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)}"
        then have "\<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x) \<and> x \<in> space M"
          by blast
        then have "\<not>(\<forall>\<delta>>0. \<exists>N. \<forall>n\<ge>N. \<bar>f n x - fr x\<bar> < \<delta>) \<and> x \<in> space M"
          using LIMSEQ_iff real_norm_def
          by metis
        then have "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
          by force}
      then have oneway:"x\<in>{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} \<Longrightarrow> x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        by blast
      {assume "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        then have "\<not>(\<forall>\<delta>>0. \<exists>N. \<forall>n\<ge>N. \<bar>f n x - fr x\<bar> < \<delta>) \<and> x \<in> space M"
          by fastforce
        then have "\<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x) \<and> x \<in> space M"
          using LIMSEQ_iff real_norm_def
          by metis
        then have "x\<in>{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)}"
          by blast}
      then have "(x\<in>{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)}) = (x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>))"
        using oneway
        by argo}
    then show ?thesis
      by auto
  qed
  have equiv:"(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) = (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
  proof -
    {fix x :: 'a
      {assume "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))"
        then have "\<exists>X\<in>{1::nat..}. x\<in>?B\<delta> (1/X)"
          by blast
        then obtain X where "X\<in>{1::nat..} \<and> x\<in> ?B\<delta> (1/X)"
          by blast
        then have "1/X>0 \<and> x \<in> ?B\<delta> (1/X)"
          by fastforce
        then have "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
          by blast}
      then have oneway:"x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x)) \<Longrightarrow> x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        by argo
      {assume "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        then obtain d::real where d_defn:"x \<in> ?B\<delta> d \<and> d>0"
          by blast
        then have dpos:"d>0"
          by blast
        then obtain N::nat where N_defn:"N>1/d \<and> N>0"
          using reals_Archimedean2 
          by fastforce
        then have "1/N<d"
          using dpos divide_less_eq mult.commute  of_nat_less_0_iff
          by metis
        then have "x \<in> ?B\<delta> (1/N)"
          using d_defn 
          by force
        then have "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))"
          using N_defn 
          by fastforce}
      then have "(x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))) = (x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>))"
        using oneway
        by argo}
    then show ?thesis
      using Collect_cong Sup_set_def mem_Collect_eq
      by (metis (mono_tags, lifting))
  qed
  then have 100:"{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} = (\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))"
    using 99
    by argo
  have "\<And>n \<delta>. ?B n \<delta> \<in> sets M"
    using 9 
    by blast
  then have "\<And>N \<delta>. (\<Union>n\<in>{N..}. ?B n \<delta>) \<in> sets M"
    by blast
  then have 8:"\<And>\<delta>. ?B\<delta> \<delta> \<in> sets M"
    by blast
  then have "\<And>\<delta> n. (\<Union>x\<in>{1::nat..n}. ?B\<delta> (1/x)) \<in> sets M"
    by blast
  then have "(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x)) \<in> sets M"
    using 8
    by blast
  then have "(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) \<in> sets M"
    using 99 100 
    by argo
  then have "{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} \<in> sets M"
    using 99
    by argo
  have "{x\<in>space M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x} = space M - {x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)}"
    by blast
  then have lim_in_sets:"{x\<in>space M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x}\<in>sets M"
    using \<open>{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} \<in> sets M\<close>
    by simp
  have "{x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} = space M - {x\<in>space M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x}"
    by blast
  then have "(AE x in M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x) 
    = (measure M {x\<in>space M. \<not>((\<lambda>n. f n x) \<longlonglongrightarrow> fr x)} = 0)"
    using finite_measure_compl prob_Collect_eq_1 prob_space lim_in_sets
    by auto
  then have 300:"(AE x in M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x) = (measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0)"
    using 99 
    by presburger
  then have "(AE x in M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x) = (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)"
  proof -
    have "(measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0) = (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)"
    proof -
      {assume "measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0"
        have "\<nexists>d. d>0 \<and> measure M (?B\<delta> d) > 0"
        proof (rule ccontr)
          assume "\<not> \<not> (\<exists>d>0. 0 < prob (\<Inter>n\<in>{0..}. \<Union>k\<in>{n..}. {x \<in> space M. d \<le> \<bar>f k x - fr x\<bar>}))"
          then have "\<exists>d. d>0 \<and> measure M (?B\<delta> d) > 0"
            by blast
          then obtain d where d_defn:"d>0 \<and> measure M (?B\<delta> d) > 0"
            by blast
          then have "?B\<delta> d \<subseteq> (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
            by blast
          then have "measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) > measure M (?B\<delta> d)"
            using \<open>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)\<in>sets M\<close> \<open>?B\<delta> d \<in> sets M\<close>
            by (smt (verit, ccfv_threshold) 
                \<open>0 < d \<and> 0 < prob (\<Inter>n\<in>{0..}. \<Union>k\<in>{n..}. {x \<in> space M. d \<le> \<bar>f k x - fr x\<bar>})\<close> 
                \<open>prob (\<Union>\<delta>\<in>{x. 0 < x}. \<Inter>n\<in>{0..}. \<Union>k\<in>{n..}. {x \<in> space M. \<delta> \<le> \<bar>f k x - fr x\<bar>}) = 0\<close> 
                finite_measure_mono)
          then have False
            using d_defn \<open>measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0\<close>
            by argo
          then show "\<not> \<not> (\<exists>d>0. 0 < prob (\<Inter>n\<in>{0..}. \<Union>k\<in>{n..}. {x \<in> space M. d \<le> \<bar>f k x - fr x\<bar>})) 
            \<Longrightarrow> False"
            by blast
        qed
        then have "\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0"
          by (smt (verit, best) 
              \<open>\<And>\<delta>. (\<Inter>n\<in>{0..}. \<Union>k\<in>{n..}. {x \<in> space M. \<delta> \<le> \<bar>f k x - fr x\<bar>}) \<in> events\<close> 
              bounded_measure finite_measure_compl)}
      then have oneway:"(measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0) \<Longrightarrow> (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)"
        by argo
      {assume "\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0"
        then have "\<forall>x::nat. measure M (?B\<delta> (?recsuc x)) = 0"
          by auto
        then have "(\<lambda>n. measure M (?B\<delta> (?recsuc n))) \<longlonglongrightarrow> 0"
        proof -
          have "(\<lambda>n. 0) \<longlonglongrightarrow> 0"
            by simp
          then show ?thesis
            using \<open>\<forall>x::nat. measure M (?B\<delta> (?recsuc x)) = 0\<close>
            by simp
        qed
        then have "\<And>x. (\<lambda>n. ?B\<delta> (?recsuc x)) x \<in> sets M"
          using 8 
          by blast
        have 200:"(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{0::nat..}. (\<lambda>n. ?B\<delta> (?recsuc n)) x)"
          by blast
        have subs2:"\<forall>x::nat. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x \<subseteq> (\<lambda>n::nat. ?B\<delta> (?recsuc n)) (Suc x)"
        proof -
          have "\<forall>x::nat. (x+1) < (Suc x+1) \<and> (x+1)\<noteq>0"
            by fastforce
          then have "\<forall>x::nat. 1/(x+1) > 1/(Suc x+1)"
            using inverse_eq_divide less_imp_inverse_less less_nat_zero_code linorder_less_linear 
              of_nat_0_less_iff of_nat_less_iff Nat.add_0_right add_Suc_right not_less_eq of_nat_1 
              of_nat_Suc
            by metis
          then have "\<forall>x. ?B\<delta> (?recsuc x) \<subseteq> ?B\<delta> (?recsuc (Suc x))"
            using subs 
            by simp
          then show ?thesis
            by auto
        qed
        have "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{0::nat..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x)"
          by blast
        then have "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) 
          = (\<Union> ((\<lambda>n::nat. ?B\<delta> (?recsuc n)) ` {0::nat..}))"
          by blast
        then have "(\<lambda>n::nat. measure M ((\<lambda>n::nat. ?B\<delta> (?recsuc n)) n)) 
            \<longlonglongrightarrow> measure M (\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))"
          using \<open>\<And>x. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x \<in> sets M\<close> 200 subs2
            LIMSEQ_meas_conv_Un 
          by presburger
        then have "measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x) = (0::real)"
          using \<open>(\<lambda>n. measure M ((\<lambda>n::nat. ?B\<delta> (?recsuc n)) n)) \<longlonglongrightarrow> 0\<close> LIMSEQ_unique
          by blast
        then have "measure M (\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = 0"
          using \<open>measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x) = (0::real)\<close>
          by blast
        then have "measure M (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) = 0"
        proof -
          have "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
          proof -
            {fix x :: 'a
              {assume "x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))"
                then have "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                  by force}
              then have oneway:"x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) 
                \<Longrightarrow> x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                by blast
              {assume "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                then obtain y where "y\<in>{1::nat..} \<and> x\<in>?B\<delta> (?rec y)"
                  by blast
                then have "(y-1)\<in>{0::nat..} \<and> x\<in>?B\<delta> ((?recsuc (y-1)))"
                  by simp
                then have "x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))"
                  by blast}
              then have "(x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))) = (x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)))"
                using oneway
                by argo}
            then have "\<forall>y. (y\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))) 
              = (y\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)))"
              by blast
            then show "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
            proof -
              obtain A B where AB:"A=(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) 
                \<and> B = (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                by blast
              then have "\<And>x. (x\<in>A) = (x\<in>B)"
                using \<open>\<forall>y. (y\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))) 
                  = (y\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)))\<close>
                by presburger
              then have "A=B"
                by blast
              then show ?thesis
                using AB
                by argo
            qed
          qed
          then have "measure M (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) 
            = measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x)"
            using 200
            by presburger
          then show "measure M (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) = 0"
            using \<open>measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc x)) x) = 0\<close>
            by linarith
        qed
        then have "measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0"
          using equiv 
          by auto}
      then show ?thesis
        using oneway
        by blast
    qed
    then show ?thesis
      using 300
      by blast
  qed
  then have "(\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0) = (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>k\<in>{n..}. 
    {x\<in>space M. \<bar>f k x - fr x\<bar> \<ge> \<delta>})) \<longlonglongrightarrow> 0)"
  proof -
    have "(\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0) = (\<forall>\<delta>>0. measure M (\<Inter>n\<in>{0..}. (\<Union>k\<in>{n..}. ?B k \<delta>)) = 0)" 
      by blast
    have subs3:"\<forall>\<delta>>0. \<forall>n. (\<Union>k\<in>{Suc n..}. ?B k \<delta>) \<subseteq> (\<Union>k\<in>{n..}. ?B k \<delta>)"
      by fastforce
    have "\<forall>\<delta>>0. \<forall>n. (\<Union>k\<in>{Suc n..}. ?B k \<delta>) \<in> sets M"
      by (simp add: 
          \<open>\<And>(\<delta>::real) N::nat. (\<Union>n::nat\<in>{N..}. {x::'a \<in> space (M::'a measure). 
            \<delta> \<le> \<bar>(f::nat \<Rightarrow> 'a \<Rightarrow> real) n x - (fr::'a \<Rightarrow> real) x\<bar>}) \<in> events\<close>)
    have "\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>k\<in>{n..}. ?B k \<delta>)) \<longlonglongrightarrow>  measure M (?B\<delta> \<delta>)"
      using \<open>\<And>\<delta>. (\<lambda>n. prob (\<Union>k\<in>{n..}. {x \<in> space M. \<delta> \<le> \<bar>f k x - fr x\<bar>})) 
        \<longlonglongrightarrow> prob (\<Inter>n\<in>{0..}. \<Union>k\<in>{n..}. {x \<in> space M. \<delta> \<le> \<bar>f k x - fr x\<bar>})\<close> 
      by presburger
    then show "(\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0) = (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>k\<in>{n..}. ?B k \<delta>)) \<longlonglongrightarrow> 0)"
      using LIMSEQ_unique
      by fastforce
  qed
  then show ?thesis
    using \<open>(AE x in M. (\<lambda>n. f n x) \<longlonglongrightarrow> fr x) = (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)\<close>
    by blast
qed

lemma (in prob_space) Cauchy_meas_seq:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes "\<forall>n. f n \<in> borel_measurable M"
  shows "(AE x in M. Cauchy (\<lambda>n. f n x)) =
    (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. {x\<in>space M. \<bar>f j x - f k x\<bar> \<ge> \<delta>}))) \<longlonglongrightarrow> 0)"
proof -
  let ?rec = "\<lambda>n::nat. 1/(real n)"
  let ?recsuc = "\<lambda>n::nat. 1/(real (Suc n))"
  let ?B = "\<lambda>j k \<delta>. {x\<in>space M. \<bar>f j x - f k x\<bar> \<ge> \<delta>}"
  let ?B\<delta> = "\<lambda>\<delta>. (\<Inter>n\<in>{0::nat..}. \<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))"
  have subs:"\<forall>i j. i < j \<longrightarrow> ?B\<delta> j \<subseteq> ?B\<delta> i"
    by force
  have "\<forall>j k. (\<lambda>x. \<bar>f j x - f k x\<bar>) \<in> borel_measurable M"
    using assms borel_measurable_diff borel_measurable_abs 
    by blast
  then have 9:"\<And>j k \<delta>. {x\<in>space M. \<bar>f j x - f k x\<bar> \<ge> \<delta>} \<in> sets M"
    using borel_measurable_iff_ge
    by metis
  then have 0:"\<And>n \<delta>. (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. {x\<in>space M. \<bar>f j x - f k x\<bar> \<ge> \<delta>})) \<in> sets M"
    by blast
  have 1:"\<And>n \<delta>. (\<Union>j\<in>{Suc n..}. (\<Union>k\<in>{Suc n..}. ?B j k \<delta>)) \<subseteq> (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))"
    by fastforce
  have 2:"\<And>\<delta>. ?B\<delta> \<delta> = (\<Inter>n\<in>{0..}. (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>)))"
    by blast
  {fix \<delta> :: real
    have "(\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))) \<longlonglongrightarrow> measure M (?B\<delta> \<delta>)"
      using 0 1 2 LIMSEQ_meas_conv_In [where ?A="\<lambda>n. \<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>)"] 
      by simp}
  then have "\<And>\<delta>. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))) \<longlonglongrightarrow> measure M (?B\<delta> \<delta>)"
    by blast
  then have 99:"{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} = (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
  proof -
    {fix x :: 'a
      {assume "x\<in>{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))}"
        then have "\<not>(Cauchy (\<lambda>n. f n x)) \<and> x \<in> space M"
          by blast
        then have "\<not>(\<forall>\<delta>>0. \<exists>N. \<forall>n\<ge>N. \<forall>m\<ge>N. \<bar>f n x - f m x\<bar> < \<delta>) \<and> x \<in> space M"
          using Cauchy_iff real_norm_def
          by fastforce
        then have "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
          by force}
      then have oneway:"x\<in>{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} \<Longrightarrow> x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        by blast
      {assume "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        then have "\<not>(\<forall>\<delta>>0. \<exists>N. \<forall>n\<ge>N. \<forall>m\<ge>N. \<bar>f n x - f m x\<bar> < \<delta>) \<and> x \<in> space M"
          by fastforce
        then have "\<not>(Cauchy (\<lambda>n. f n x)) \<and> x \<in> space M"
          using Cauchy_iff real_norm_def
          by metis
        then have "x\<in>{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))}"
          by blast}
      then have "(x\<in>{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))}) = (x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>))"
        using oneway
        by argo}
    then show ?thesis
      by auto
  qed
  have equiv:"(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) = (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
  proof -
    {fix x :: 'a
      {assume "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))"
        then have "\<exists>X\<in>{1::nat..}. x\<in>?B\<delta> (1/X)"
          by blast
        then obtain X where "X\<in>{1::nat..} \<and> x\<in> ?B\<delta> (1/X)"
          by blast
        then have "1/X>0 \<and> x \<in> ?B\<delta> (1/X)"
          by fastforce
        then have "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
          by blast}
      then have oneway:"x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x)) \<Longrightarrow> x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        by argo
      {assume "x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
        then obtain d::real where d_defn:"x \<in> ?B\<delta> d \<and> d>0"
          by blast
        then have dpos:"d>0"
          by blast
        then obtain N::nat where N_defn:"N>1/d \<and> N>0"
          using reals_Archimedean2 
          by fastforce
        then have "1/N<d"
          using dpos divide_less_eq mult.commute  of_nat_less_0_iff
          by metis
        then have "x \<in> ?B\<delta> (1/N)"
          using d_defn 
          by force
        then have "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))"
          using N_defn 
          by fastforce}
      then have "(x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))) = (x\<in>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>))"
        using oneway
        by argo}
    then show ?thesis
      using Collect_cong Sup_set_def mem_Collect_eq
      by (metis (mono_tags, lifting))
  qed
  then have 100:"{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} = (\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x))"
    using 99
    by argo
  have "\<And>n m \<delta>. ?B n m \<delta> \<in> sets M"
    using 9 
    by blast
  then have "\<And>N \<delta>. (\<Union>n\<in>{N..}. (\<Union>m\<in>{N..}. ?B n m \<delta>)) \<in> sets M"
    by blast
  then have 8:"\<And>\<delta>. ?B\<delta> \<delta> \<in> sets M"
    by blast
  then have "\<And>\<delta> n. (\<Union>x\<in>{1::nat..n}. ?B\<delta> (1/x)) \<in> sets M"
    by blast
  then have "(\<Union>x\<in>{1::nat..}. ?B\<delta> (1/x)) \<in> sets M"
    using 8
    by blast
  then have "(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) \<in> sets M"
    using 99 100 
    by argo
  then have "{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} \<in> sets M"
    using 99
    by argo
  have "{x\<in>space M. Cauchy (\<lambda>n. f n x)} = space M - {x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))}"
    by blast
  then have lim_in_sets:"{x\<in>space M. Cauchy (\<lambda>n. f n x)}\<in>sets M"
    using \<open>{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} \<in> sets M\<close>
    by simp
  have "{x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} = space M - {x\<in>space M. Cauchy (\<lambda>n. f n x)}"
    by blast
  then have "(AE x in M. Cauchy (\<lambda>n. f n x)) = (measure M {x\<in>space M. \<not>(Cauchy (\<lambda>n. f n x))} = 0)"
    using finite_measure_compl prob_Collect_eq_1 prob_space lim_in_sets
    by auto
  then have 300:"(AE x in M. Cauchy (\<lambda>n. f n x)) = (measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0)"
    using 99 
    by presburger
  then have "(AE x in M. Cauchy (\<lambda>n. f n x)) = (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)"
  proof -
    have "(measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0) = (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)"
    proof -
      {assume "measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0"
        have "\<nexists>d. d>0 \<and> measure M (?B\<delta> d) > 0"
        proof (rule ccontr)
          assume "\<not> \<not> (\<exists>d>0. 0 < prob (\<Inter>n\<in>{0..}. 
            \<Union>j\<in>{n..}. \<Union>k\<in>{n..}. {x \<in> space M. d \<le> \<bar>f j x - f k x\<bar>}))"
          then have "\<exists>d. d>0 \<and> measure M (?B\<delta> d) > 0"
            by blast
          then obtain d where d_defn:"d>0 \<and> measure M (?B\<delta> d) > 0"
            by blast
          then have "?B\<delta> d \<subseteq> (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)"
            by blast
          then have "measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) > measure M (?B\<delta> d)"
            using \<open>(\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>)\<in>sets M\<close> \<open>?B\<delta> d \<in> sets M\<close> d_defn finite_measure_mono
            by (smt (verit, best) 
                \<open>prob (\<Union>\<delta>\<in>{x. 0 < x}. \<Inter>n\<in>{0..}. \<Union>j\<in>{n..}. \<Union>k\<in>{n..}. 
                  {x \<in> space M. \<delta> \<le> \<bar>f j x - f k x\<bar>}) = 0\<close>)
          then have False
            using d_defn \<open>measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0\<close>
            by argo
          then show "\<not> \<not> (\<exists>d>0. 0 < prob (\<Inter>n\<in>{0..}. \<Union>j\<in>{n..}. \<Union>k\<in>{n..}. 
            {x \<in> space M. d \<le> \<bar>f j x - f k x\<bar>})) \<Longrightarrow> False"
            by blast
        qed
        then have "\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0"
          using bounded_measure finite_measure_compl 8
          by (smt (verit, best))
      }
      then have oneway:"(measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0) \<Longrightarrow> (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)"
        by argo
      {assume "\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0"
        then have "\<forall>x::nat. measure M (?B\<delta> (?recsuc x)) = 0"
          by auto
        then have "(\<lambda>n. measure M (?B\<delta> (?recsuc n))) \<longlonglongrightarrow> 0"
        proof -
          have "(\<lambda>n. 0) \<longlonglongrightarrow> 0"
            by simp
          then show ?thesis
            using \<open>\<forall>x::nat. measure M (?B\<delta> (?recsuc x)) = 0\<close>
            by simp
        qed
        then have "\<And>x. (\<lambda>n. ?B\<delta> (?recsuc x)) x \<in> sets M"
          using 8 
          by blast
        have 200:"(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{0::nat..}. (\<lambda>n. ?B\<delta> (?recsuc n)) x)"
          by blast
        have subs2:"\<forall>x::nat. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x \<subseteq> (\<lambda>n::nat. ?B\<delta> (?recsuc n)) (Suc x)"
        proof -
          have "\<forall>x::nat. (x+1) < (Suc x+1) \<and> (x+1)\<noteq>0"
            by fastforce
          then have "\<forall>x::nat. 1/(x+1) > 1/(Suc x+1)"
            using inverse_eq_divide less_imp_inverse_less less_nat_zero_code linorder_less_linear 
              of_nat_0_less_iff of_nat_less_iff Nat.add_0_right add_Suc_right not_less_eq of_nat_1 
              of_nat_Suc
            by metis
          then have "\<forall>x. ?B\<delta> (?recsuc x) \<subseteq> ?B\<delta> (?recsuc (Suc x))"
            using subs 
            by simp
          then show ?thesis
            by auto
        qed
        have "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{0::nat..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x)"
          by blast
        then have "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) 
          = (\<Union> ((\<lambda>n::nat. ?B\<delta> (?recsuc n)) ` {0::nat..}))"
          by blast
        then have "(\<lambda>n::nat. measure M ((\<lambda>n::nat. ?B\<delta> (?recsuc n)) n)) 
            \<longlonglongrightarrow> measure M (\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))"
          using \<open>\<And>x. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x \<in> sets M\<close> 200 subs2
            LIMSEQ_meas_conv_Un 
          by presburger
        then have "measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x) = (0::real)"
          using \<open>(\<lambda>n. measure M ((\<lambda>n::nat. ?B\<delta> (?recsuc n)) n)) \<longlonglongrightarrow> 0\<close> LIMSEQ_unique
          by blast
        then have "measure M (\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = 0"
          using \<open>measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x) = (0::real)\<close>
          by blast
        then have "measure M (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) = 0"
        proof -
          have "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
          proof -
            {fix x :: 'a
              {assume "x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))"
                then have "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                  by force}
              then have oneway:"x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) 
                \<Longrightarrow> x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                by blast
              {assume "x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                then obtain y where "y\<in>{1::nat..} \<and> x\<in>?B\<delta> (?rec y)"
                  by blast
                then have "(y-1)\<in>{0::nat..} \<and> x\<in>?B\<delta> ((?recsuc (y-1)))"
                  by simp
                then have "x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))"
                  by blast}
              then have "(x\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))) = (x\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)))"
                using oneway
                by argo}
            then have "\<forall>y. (y\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))) 
              = (y\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)))"
              by blast
            then show "(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) = (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
            proof -
              obtain A B where AB:"A=(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x)) 
                \<and> B = (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x))"
                by blast
              then have "\<And>x. (x\<in>A) = (x\<in>B)"
                using \<open>\<forall>y. (y\<in>(\<Union>x\<in>{0::nat..}. ?B\<delta> (?recsuc x))) 
                  = (y\<in>(\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)))\<close>
                by presburger
              then have "A=B"
                by blast
              then show ?thesis
                using AB
                by argo
            qed
          qed
          then have "measure M (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) 
            = measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc n)) x)"
            using 200
            by presburger
          then show "measure M (\<Union>x\<in>{1::nat..}. ?B\<delta> (?rec x)) = 0"
            using \<open>measure M (\<Union>x\<in>{0..}. (\<lambda>n::nat. ?B\<delta> (?recsuc x)) x) = 0\<close>
            by linarith
        qed
        then have "measure M (\<Union>\<delta>\<in>{x. x>0}. ?B\<delta> \<delta>) = 0"
          using equiv 
          by auto}
      then show ?thesis
        using oneway
        by blast
    qed
    then show ?thesis
      using 300
      by blast
  qed
  then have "(\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0) 
    = (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. {x\<in>space M. \<bar>f j x - f k x\<bar> \<ge> \<delta>}))) \<longlonglongrightarrow> 0)"
  proof -
    have "(\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0) 
      = (\<forall>\<delta>>0. measure M (\<Inter>n\<in>{0..}. (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))) = 0)" 
      by blast
    have subs3:"\<forall>\<delta>>0. \<forall>n. (\<Union>j\<in>{Suc n..}. (\<Union>k\<in>{Suc n..}. ?B j k \<delta>)) 
      \<subseteq> (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))"
      by fastforce
    have "\<forall>\<delta>>0. \<forall>n. (\<Union>j\<in>{Suc n..}. (\<Union>k\<in>{Suc n..}. ?B j k \<delta>)) \<in> sets M"
      by (simp add: 0)
    have "\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))) \<longlonglongrightarrow>  measure M (?B\<delta> \<delta>)"
      using \<open>\<And>\<delta>. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))) \<longlonglongrightarrow> measure M (?B\<delta> \<delta>)\<close> 
      by presburger
    then show "(\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0) 
      = (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. ?B j k \<delta>))) \<longlonglongrightarrow> 0)"
      using LIMSEQ_unique
      by fastforce
  qed
  then show ?thesis
    using \<open>(AE x in M. Cauchy (\<lambda>n. f n x)) = (\<forall>\<delta>>0. measure M (?B\<delta> \<delta>) = 0)\<close>
    by blast
qed

lemma (in prob_space) real_cond_exp_0_X_0:
  assumes "AE x in M. X x = 0" "integrable M X" "sigma_finite_subalgebra M F"
  shows "AE x in M. real_cond_exp M F X x = 0"
  using assms
  using real_cond_exp_eq_c by blast

lemma (in prob_space) real_cond_exp_subalg_0:
  assumes "AE x in M. real_cond_exp M F2 X x = 0" "sigma_finite_subalgebra M F2" "subalgebra F2 F1" 
    "integrable M X" "subalgebra M F2" "sigma_finite_subalgebra M F1"
  shows "AE x in M. real_cond_exp M F1 X x = 0"
proof -
  have "integrable M (real_cond_exp M F2 X)"
    using assms sigma_finite_subalgebra.nested_subalg_is_sigma_finite 
      sigma_finite_subalgebra.real_cond_exp_int(1) by blast
  have "AE x in M. real_cond_exp M F1 (real_cond_exp M F2 X) x = real_cond_exp M F1 X x"
    using assms sigma_finite_subalgebra.real_cond_exp_nested_subalg
    by blast
  then have "AE x in M. real_cond_exp M F1 X x = real_cond_exp M F1 (real_cond_exp M F2 X) x"
    by force
  then show "AE x in M. real_cond_exp M F1 X x = 0"
    using assms real_cond_exp_0_X_0 [where ?X="real_cond_exp M F2 X" and ?F="F1"] 
      \<open>integrable M (real_cond_exp M F2 X)\<close>
    by fastforce
qed

lemma filtration_shift_subalgebra:
  assumes "\<forall>n. X n \<in> measurable M borel"
  shows "subalgebra (filtration_sequence (n+m) M X borel) 
      (filtration_sequence n M (\<lambda>i. X (i+m)) borel)"
proof -
  have "\<forall>n. (\<lambda>i. X (i+m)) n \<in> measurable M borel"
    using assms 
    by blast
  have "space (filtration_sequence (n+m) M X borel) 
    = space (filtration_sequence n M (\<lambda>i. X (i+m)) borel)"
    using assms filtration_sequence_filtration(2) subalgebra_def
    by metis
  have 0:"sets (filtration_sequence (n+m) M X borel) 
    = sigma_sets (space M) (\<Union>i\<in>{0..(n+m)}. 
      sigma_sets (space M) {X i -` A \<inter> (space M) |A. A \<in> sets borel})"
    using assms filtration_sequence_filtration(3) sigma_sequence_def
    by metis
  have 1:"sets (filtration_sequence n M (\<lambda>i. X (i+m)) borel) 
    = sigma_sets (space M) (\<Union>i\<in>{0..n}. 
      sigma_sets (space M) {X (i+m) -` A \<inter> (space M) |A. A \<in> sets borel})"
    using \<open>\<forall>n. (\<lambda>i. X (i+m)) n \<in> measurable M borel\<close> filtration_sequence_filtration(3) 
      sigma_sequence_def assms
    by (metis (mono_tags))
  then have "(\<Union>i\<in>{m..n + m}. sigma_sets (space M) {X i -` A \<inter> space M |A. A \<in> sets borel}) =
    (\<Union>i\<in>{0..n}. sigma_sets (space M) {X (i + m) -` A \<inter> space M |A. A \<in> sets borel})"
    using UN_shift [where ?b="n" and ?a="m" 
        and ?f="\<lambda>i. sigma_sets (space M) {X i -` A \<inter> (space M) |A. A \<in> sets borel}"]
    by argo    
  then have 3:"sets (filtration_sequence n M (\<lambda>i. X (i+m)) borel) 
    = sigma_sets (space M) (\<Union>i\<in>{m..n + m}. 
      sigma_sets (space M) {X i -` A \<inter> space M |A. A \<in> sets borel})"
    using 1
    by argo
  then have "(\<Union>i\<in>{m..n + m}. sigma_sets (space M) {X i -` A \<inter> space M |A. A \<in> sets borel}) 
    \<subseteq> (\<Union>i\<in>{0..(n+m)}. sigma_sets (space M) {X i -` A \<inter> (space M) |A. A \<in> sets borel})"
    by auto
  then have "sets (filtration_sequence n M (\<lambda>i. X (i+m)) borel) 
    \<subseteq> sets (filtration_sequence (n+m) M X borel)"
    using 0 3
    by (simp add: sigma_sets_subseteq)
  then show ?thesis
    using \<open>space (filtration_sequence (n+m) M X borel) 
      = space (filtration_sequence n M (\<lambda>i. X (i+m)) borel)\<close>
      subalgebra_def
    by fast
qed

lemma (in prob_space) real_cond_exp_filtration_shift:
  fixes X Y :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M Y borel) (X (Suc n)) x = 0"
    and Yint:"\<forall>n. integrable M (Y n)"
    and Xint:"\<forall>n. integrable M (X n)"
  shows "\<forall>n m. AE x in M. real_cond_exp M 
    (filtration_sequence n M (\<lambda>i. Y (m+i)) borel) ((\<lambda>i. X (m+i)) (Suc n)) x = 0"
proof -
  have Ymes:"\<forall>n. Y n \<in> measurable M borel"
    using Yint 
    by blast
  have Xmes:"\<forall>n. X n \<in> measurable M borel"
    using Xint 
    by blast
  have "\<forall>n m x. Y (m+n) x = Y (n+m) x"
    by (simp add: add.commute)
  have Ymesm:"\<forall>n m. (\<lambda>i. Y (i+m)) n \<in> measurable M borel"
    using Ymes 
    by blast
  have sfaf:"\<forall>n m. sigma_finite_subalgebra M (filtration_sequence n M (\<lambda>i. Y (i+m)) borel)"
    by (simp add: Ymes filtration_sequence_filtration(2) prob_space_axioms 
        prob_space_imp_sigma_finite prob_space_restr_to_subalg sigma_finite_subalgebra_def)
  {fix m :: nat
    have fc:"\<forall>n. (filtration_sequence n M (\<lambda>i. Y (i+m)) borel) 
      = (filtration_sequence n M (\<lambda>i. Y (m+i)) borel)"
      using \<open>\<forall>n m x. Y (m+n) x = Y (n+m) x\<close>
      by presburger
    have sa:"\<forall>n. subalgebra (filtration_sequence (n+m) M Y borel) 
      (filtration_sequence n M (\<lambda>i. Y (i+m)) borel)"
      using assms filtration_shift_subalgebra 
      by blast
    then have "\<forall>n. AE x in M. real_cond_exp M 
      (filtration_sequence (n+m) M Y borel) (X (Suc (n+m))) x = 0"
      using Xexp 
      by presburger
    then have "\<forall>n. AE x in M. real_cond_exp M 
      (filtration_sequence n M (\<lambda>i. Y (i+m)) borel) (X (Suc (n+m))) x = 0"
      using sa Yint Ymes Xint Xmes filtration_sequence_filtration(2) real_cond_exp_subalg_0 sfaf 
        sigma_finite_subalgebra.nested_subalg_is_sigma_finite 
      by blast
    then have "\<forall>n. AE x in M. real_cond_exp M 
      (filtration_sequence n M (\<lambda>i. Y (m+i)) borel) (X (Suc (n+m))) x = 0"
      using fc 
      by force}
  then show ?thesis
    using \<open>\<forall>n m x. Y (m+n) x = Y (n+m) x\<close> add.commute add_Suc_right
    by metis
qed

lemma advar_subalg:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real" and F :: "nat \<Rightarrow> 'a measure" and M :: "'a measure"
  assumes XmesF:"\<forall>n. X n \<in> borel_measurable (F n)" and Xmes:"\<forall>n. X n \<in> borel_measurable M" 
    and Ffilt:"filtration (space M) F"
  shows "\<forall>n. subalgebra (F n) (filtration_sequence n M X borel)"
proof -
  {fix m :: nat
    have 1:"X m \<in> borel_measurable (F m)"
      using XmesF
      by blast
    have 2:"space (F m) = space M"
      using Ffilt filtration_def 
      by metis
    then have 33:"sets (filtration_sequence m M X borel) = sigma_sequence m (space (F m)) X borel"
      using 1 filtration_sequence_filtration(3) Xmes
      by metis
    then have "sets (filtration_sequence m M X borel) \<subseteq> sets (F m)"
    proof -
      have "(\<Union>i\<in>{0..m}. sigma_sets (space M) 
        {(X i) -` A \<inter> (space M) | A. A \<in> sets borel}) \<subseteq> sets (F m)"
      proof (induction m)
        case 0
        have 1:"X 0 \<in> borel_measurable (F 0)"
          using assms
          by blast
        have 2:"space (F 0) = space M"
          using Ffilt filtration_def 
          by metis
        have "(\<Union>i\<in>{0..0}. sigma_sets (space M) {(X i) -` A \<inter> (space M) | A. A \<in> sets borel}) 
            = sigma_sets (space M) {(X 0) -` A \<inter> (space M) | A. A \<in> sets borel}"
          by auto
        then show ?case
          using 1 2 sigma_variable_subalgebra(1) [where ?f="X 0" and ?X="F 0" and ?M="borel"]
          by presburger
      next
        case (Suc m)
        then have "(\<Union>i\<in>{0..Suc m}. sigma_sets (space M) 
          {(X i) -` A \<inter> (space M) | A. A \<in> sets borel}) 
        = (\<Union>i\<in>{0..m}\<union>{Suc m}. sigma_sets (space M) {(X i) -` A \<inter> (space M) | A. A \<in> sets borel})"
          using atLeast0_atMost_Suc 
          by force
        then have 0:"(\<Union>i\<in>{0..Suc m}. sigma_sets (space M) 
          {(X i) -` A \<inter> (space M) | A. A \<in> sets borel}) 
        = (\<Union>i\<in>{0..m}. sigma_sets (space M) {(X i) -` A \<inter> (space M) | A. A \<in> sets borel})
            \<union> sigma_sets (space M) {X (Suc m) -` A \<inter> (space M) | A. A \<in> sets borel}"
          by blast
        {fix a :: "'a set"
          assume "a\<in>(\<Union>i\<in>{0..Suc m}. sigma_sets (space M) {(X i) -` A \<inter> (space M) | A. 
            A \<in> sets borel})"
          then have 1:"a \<in> (\<Union>i\<in>{0..m}. sigma_sets (space M) {(X i) -` A \<inter> (space M) | A. 
              A \<in> sets borel}) 
            \<or> a \<in> sigma_sets (space M) {X (Suc m) -` A \<inter> (space M) | A. A \<in> sets borel}"
            using 0 
            by blast
          then have "a\<in>sets (F (Suc m))"
          proof (cases "a\<in>(\<Union>i\<in>{0..m}. sigma_sets (space M) {(X i) -` A \<inter> (space M) | A. 
            A \<in> sets borel})")
            case True
            then show ?thesis
              using Suc
              by (meson Ffilt Suc_n_not_le_n filtration.sets_F_mono in_mono linorder_le_cases)
          next
            case False
            then have 3:"a\<in>sigma_sets (space M) {X (Suc m) -` A \<inter> (space M) | A. A \<in> sets borel}"
              using 1 
              by argo
            have 1:"X (Suc m) \<in> borel_measurable (F (Suc m))"
              using assms
              by blast
            have 2:"space (F (Suc m)) = space M"
              using Ffilt filtration_def 
              by metis
            then show ?thesis
              using 1 2 3 sigma_variable_subalgebra(1)
              by (smt (verit) Collect_cong subset_iff)
          qed}
        then show ?case 
          by blast
      qed
      then show ?thesis
        using sigma_sequence_def 2 33 sets.sigma_sets_subset
        by (smt (verit) Collect_cong Sup.SUP_cong)
    qed}
  then show ?thesis
    using filtration.space_F filtration_sequence_filtration(2) subalgebra_def
    by (metis (mono_tags, opaque_lifting) Ffilt Xmes)
qed

lemma (in prob_space) prob_sets_limits:
  fixes g :: "nat \<Rightarrow> 'a set" and P :: "real \<Rightarrow> bool"
  assumes "\<forall>n. (prob (\<Union>j\<in>{0..n}. g j)) < x" "range g \<subseteq> sets M"
  shows "(prob (\<Union>j\<in>{0..}. g j)) \<le> x"
proof -
  have "\<And>A. prob (A) \<ge> 0"
    by simp
  obtain g' where g'_defn:"g' = disjointed g"
    by blast
  then have "\<forall>n. (\<Union>k\<in>{0..n}. g k) = (\<Union>k\<in>{0..n}. g' k)"
    using atLeastLessThanSuc_atLeastAtMost finite_UN_disjointed_eq
    by metis
  then have "\<forall>n. (\<Union>k\<in>{0..}. g k) = (\<Union>k\<in>{0..}. g' k)"
    by (simp add: UN_disjointed_eq g'_defn)
  have "range g' \<subseteq> events"
    by (simp add: assms(2) g'_defn sets.range_disjointed_sets')
  have "countable (range g')"
    by simp
  then have "\<Union>(range g')\<in>events"
    using sets.countable_Union \<open>range g' \<subseteq> events\<close>
    by blast
  then have "disjoint_family g'"
    using g'_defn disjoint_family_disjointed 
    by blast
  then have "prob (\<Union>k\<in>{0..}. g' k) = (\<Sum>k. prob (g' k))"
    using \<open>\<Union>(range g')\<in>events\<close> \<open>range g' \<subseteq> events\<close> finite_measure_UNION sums_unique
    by (metis atLeast_0)
  {fix n :: nat
    have "finite {0..n} \<and> (g' ` {0..n} \<subseteq> events) \<and> (disjoint_family_on g' {0..n})"
      using \<open>range g' \<subseteq> events\<close> \<open>disjoint_family g'\<close>  disjoint_family_on_mono finite_atLeastAtMost 
        image_subsetI range_subsetD subset_UNIV
      by metis
    then have "prob (\<Union>k\<in>{0..n}. g' k) = (\<Sum>k\<in>{0..n}. prob (g' k))"
      using finite_measure_finite_Union
      by metis}
  then have "\<forall>n. prob (\<Union>k\<in>{0..n}. g' k) = (\<Sum>k\<in>{0..n}. prob (g' k))"
    by blast
  have "\<forall>n. (prob (\<Union>k\<in>{0..n}. g' k)) < x"
    using assms(1) \<open>\<forall>n. (\<Union>k\<in>{0..n}. g k) = (\<Union>k\<in>{0..n}. g' k)\<close>
    by fastforce
  then have "\<forall>n. (\<Sum>k\<in>{0..n}. prob (g' k)) < x"
    using \<open>\<forall>n. prob (\<Union>k\<in>{0..n}. g' k) = (\<Sum>k\<in>{0..n}. prob (g' k))\<close>
    by auto
  then have "\<forall>n. (\<Sum>k\<in>{..<n}. prob (g' k)) < x"
  proof -
    have "(\<Sum>k\<in>{..<0}. prob (g' k)) = 0"
      by auto
    {fix n :: nat
      assume "n>0"
      then obtain l where "l=n-1"
        by blast
      then have "{..<n}={0..l}"
        using \<open>n>0\<close>
        by fastforce
      then have "(\<Sum>k\<in>{..<n}. prob (g' k)) < x"
        using \<open>\<forall>n. (\<Sum>k\<in>{0..n}. prob (g' k)) < x\<close>
        by presburger}
    then show "\<forall>n. (\<Sum>k\<in>{..<n}. prob (g' k)) < x"
      using \<open>(\<Sum>k\<in>{..<0}. prob (g' k)) = 0\<close>
      by (metis 
          \<open>\<forall>n. (\<Sum>k = 0..n. prob (g' k)) < x\<close> 
          \<open>\<forall>n. prob (\<Union> (g' ` {0..n})) = (\<Sum>k = 0..n. prob (g' k))\<close> dual_order.strict_trans2 gr0I 
          measure_nonneg)
  qed
  have "\<And>n. (\<Sum>k\<le>n. prob (g' k)) = prob (\<Union>k\<le>n. g' k)"
    by (simp add: \<open>\<forall>n. prob (\<Union> (g' ` {0..n})) = (\<Sum>k = 0..n. prob (g' k))\<close> atMost_atLeast0)
  then have "\<And>n. ((\<Sum>k\<le>n. prob (g' k)) \<le> 1) \<and> (prob (g' n) \<ge> 0)"
    by simp
  then have "summable (\<lambda>n. prob (g' n))"
    using bounded_imp_summable 
    by metis
  then have "suminf (\<lambda>n. prob (g' n)) \<le> x"
    using \<open>\<forall>n. (\<Sum>k\<in>{..<n}. prob (g' k)) < x\<close> suminf_le_const
    by (metis order_less_imp_le)
  then have "(prob (\<Union>j\<in>{0..}. g' j)) \<le> x"
    using \<open>prob (\<Union> (g' ` {0..})) = (\<Sum>k. prob (g' k))\<close> 
    by auto
  then show ?thesis
    by (metis \<open>\<forall>n. \<Union> (g ` {0..}) = \<Union> (g' ` {0..})\<close>)
qed

lemma (in prob_space) union_from_n_finite:
  fixes f :: "nat \<Rightarrow> 'a set" and n m :: nat and N :: "'a measure"
  assumes "range f \<subseteq> events"
  shows "prob (\<Union>j\<in>{n..n+m}. f j) = (\<Sum>j\<in>{0..m}. prob (disjointed (\<lambda>j. f (j+n)) j))"
proof -
  have "(\<Union>j\<in>{n..n+m}. f j) = (\<Union>j\<in>{0..m}. f (j+n))"
    using UN_shift 
    by fastforce
  let ?f = "\<lambda>j. f (j+n)"
  let ?f2 = "disjointed ?f"
  have "finite {0..m}"
    by simp
  have "range ?f2 \<subseteq> events"
    using assms image_subsetI range_subsetD sets.range_disjointed_sets'
    by meson
  then have "?f2 ` {0..m} \<subseteq> events"
    by blast
  have "disjoint_family ?f2"
    using disjoint_family_disjointed 
    by blast
  then have "disjoint_family_on ?f2 {0..m}"
    using disjoint_family_on_mono subset_UNIV 
    by blast
  have "(\<Union>j\<in>{0..m}. ?f j) = (\<Union>j\<in>{0..m}. ?f2 j)"
  proof -
    have "(\<Union>j\<in>{0..<Suc m}. ?f j) = (\<Union>j\<in>{0..<Suc m}. ?f2 j)"
      using finite_UN_disjointed_eq
      by metis
    then show ?thesis
      by fastforce
  qed
  then have "(\<Union>j\<in>{n..n+m}. f j) = (\<Union>j\<in>{0..m}. ?f2 j)"
    using UN_shift \<open>\<Union> (f ` {n..n + m}) = (\<Union>j\<in>{0..m}. f (j + n))\<close> 
    by presburger
  then show "prob (\<Union>j\<in>{n..n+m}. f j) = (\<Sum>j\<in>{0..m}. prob (?f2 j))"
    using finite_measure_finite_Union \<open>?f2 ` {0..m} \<subseteq> events\<close> \<open>disjoint_family_on ?f2 {0..m}\<close> 
      \<open>finite {0..m}\<close>
    by metis
qed

lemma (in prob_space) union_from_n_finite2:
  fixes f :: "nat \<Rightarrow> 'a set" and m :: nat and N :: "'a measure"
  assumes "range f \<subseteq> events"
  shows "prob (\<Union>j\<in>{..<m}. f j) = (\<Sum>j\<in>{..<m}. prob (disjointed (\<lambda>j. f j) j))"
proof (cases "m>0")
  case True
  then have "{..<m} = {0..m-1}"
    by force
  then have "(\<Sum>j\<in>{..<m}. prob (disjointed (\<lambda>j. f j) j)) 
    = (\<Sum>j\<in>{0..m-1}. prob (disjointed (\<lambda>j. f j) j))"
    by presburger
  then have "prob (\<Union>j\<in>{0..m-1}. f j) = (\<Sum>j\<in>{..<m}. prob (disjointed (\<lambda>j. f j) j))"
    using union_from_n_finite [where ?f="f" and ?n="0" and ?m="m-1"] assms
    by simp
  then show ?thesis
    using \<open>m>0\<close>
    by (metis \<open>{..<m} = {0..m - 1}\<close>)
next
  case False
  then show ?thesis
    by simp
qed

lemma (in prob_space) union_from_n:
  fixes f :: "nat \<Rightarrow> 'a set" and n :: nat
  assumes "range f \<subseteq> events"
  shows "prob (\<Union>j\<in>{n..}. f j) = (\<Sum>j. prob (disjointed (\<lambda>j. f (j+n)) j))"
proof -
  have "(\<Union>j\<in>{n..}. f j) = (\<Union>j\<in>{0..}. f (j+n))"
    using UNION_shift 
    by metis
  let ?f = "\<lambda>j. f (j+n)"
  let ?f2 = "disjointed ?f"
  have "range ?f2 \<subseteq> events"
    using assms image_subsetI range_subsetD sets.range_disjointed_sets'
    by meson
  have "(\<Union>(range ?f2)) \<in> events"
    using \<open>range ?f2 \<subseteq> events\<close>
    by blast
  have "disjoint_family ?f2"
    using disjoint_family_disjointed 
    by blast    
  have "(\<Union>j\<in>{0..}. ?f j) = (\<Union>j\<in>{0..}. ?f2 j)"
    by (simp add: UN_disjointed_eq)
  then have "(\<Union>j\<in>{n..}. f j) = (\<Union>j\<in>{0..}. ?f2 j)"
    using UNION_shift
    by metis
  then show "prob (\<Union>j\<in>{n..}. f j) = (\<Sum>j. prob (?f2 j))"
    using \<open>(\<Union>(range ?f2)) \<in> events\<close> \<open>range ?f2 \<subseteq> events\<close> finite_measure_UNION sums_unique atLeast_0
      \<open>disjoint_family ?f2\<close>
    by metis
qed

lemma (in prob_space) prob_UN_leq_sum_prob:
  fixes A :: "nat \<Rightarrow> 'a set" and n m :: nat
  assumes "\<forall>n. A n \<in> events" 
  shows "prob (\<Union>j\<in>{n..n+m}. A j) \<le> (\<Sum>j\<in>{n..n+m}. prob (A j))"
proof (induct m)
  case 0
  then show ?case 
    by simp
next
  case (Suc k)
  then have "prob (\<Union>j\<in>{n..n+k}. A j) \<le> (\<Sum>j\<in>{n..n+k}. prob (A j))"
    by blast
  have "(\<Union>j\<in>{n..n+k}. A j)\<in>events"
    using assms
    by blast
  have "{n..n+Suc k} = {n..n+k}\<union>{n+Suc k}"
    by fastforce
  then have "prob (\<Union>j\<in>{n..n+Suc k}. A j) = prob ((\<Union>j\<in>{n..n+k}. A j)\<union>(\<Union>j\<in>{n+Suc k}. A j))"
    by (metis UN_Un)
  then have "prob (\<Union>j\<in>{n..n+Suc k}. A j) = prob ((\<Union>j\<in>{n..n+k}. A j)\<union>A (n+Suc k))"
    by simp
  then have "prob (\<Union>j\<in>{n..n+Suc k}. A j) \<le> prob (\<Union>j\<in>{n..n+k}. A j)+prob (A (n+Suc k))"
    using assms \<open>(\<Union>j\<in>{n..n+k}. A j)\<in>events\<close> finite_measure_subadditive
    by presburger
  then show ?case
    using \<open>prob (\<Union>j\<in>{n..n+k}. A j) \<le> (\<Sum>j\<in>{n..n+k}. prob (A j))\<close>
    by simp
qed

lemma (in prob_space) prob_UNION:
  fixes f :: "nat \<Rightarrow> 'a set"
  assumes "range f \<subseteq> events"
  shows "prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>n. prob (\<Union>k\<in>{0..n}. f k))"
    "convergent (\<lambda>n. prob (\<Union>k\<in>{0..n}. f k))"
proof -
  have "prob (\<Union>k\<in>{0..}. f k) = (\<Sum>k. prob (disjointed (\<lambda>k. f k) k))"
    using union_from_n [where ?f="f" and n="0"] assms
    by simp
  then have "prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k)))"
    using suminf_eq_lim 
    by auto
  have "\<And>k. prob (disjointed (\<lambda>k. f k) k) \<ge> 0"
    by simp
  then have "mono (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k)))"
    by (simp add: incseq_sumI)
  then have "\<And>m. (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k))) m \<le> 1"
    by (metis assms subprob_measure_le_1 union_from_n_finite2)
  then have "summable (\<lambda>k. prob (disjointed (\<lambda>k. f k) k))"
    using \<open>mono (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k)))\<close>
    by (meson \<open>\<And>k. 0 \<le> prob (disjointed f k)\<close> summableI_nonneg_bounded)
  then have "convergent (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k)))"
    using summable_iff_convergent 
    by auto
  then have "convergent (\<lambda>m. (\<Sum>k\<in>{..m}. prob (disjointed (\<lambda>k. f k) k)))"
    using summable_iff_convergent' \<open>summable (\<lambda>k. prob (disjointed (\<lambda>k. f k) k))\<close>
    by blast
  then have "convergent (\<lambda>m. (\<Sum>k\<in>{0..m}. prob (disjointed (\<lambda>k. f k) k)))"
  proof -
    have "\<forall>m::nat. {0..m} = {..m}"
      by fastforce
    then show ?thesis
      using \<open>convergent (\<lambda>m. (\<Sum>k\<in>{..m}. prob (disjointed (\<lambda>k. f k) k)))\<close>
      by simp
  qed
  have "prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>m. (\<Sum>k\<in>{..<(Suc m)}. prob (disjointed (\<lambda>k. f k) k)))"
  proof -
    have "(\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k))) \<longlonglongrightarrow> prob (\<Union>k\<in>{0..}. f k)"
      using \<open>prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k)))\<close>
        \<open>convergent (\<lambda>m. (\<Sum>k\<in>{..<m}. prob (disjointed (\<lambda>k. f k) k)))\<close>
      by (metis convergent_LIMSEQ_iff)
    then have "(\<lambda>m. (\<Sum>k\<in>{..<Suc m}. prob (disjointed (\<lambda>k. f k) k))) \<longlonglongrightarrow> prob (\<Union>k\<in>{0..}. f k)"
      using LIMSEQ_Suc
      by fast
    then show ?thesis
      by (simp add: limI)
  qed
  then have "prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>m. (\<Sum>k\<in>{0..m}. prob (disjointed (\<lambda>k. f k) k)))"
  proof -
    have "\<And>m. {..<(Suc m)} = {0..m}"
      by fastforce
    then show ?thesis
      using \<open>prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>m. (\<Sum>k\<in>{..<(Suc m)}. prob (disjointed (\<lambda>k. f k) k)))\<close>
      by presburger
  qed
  then show "prob (\<Union>k\<in>{0..}. f k) = lim (\<lambda>m. prob (\<Union>k\<in>{0..m}. f k))"
    using union_from_n_finite [where ?f="f" and ?n="0"] assms
    by fastforce
  have "(\<lambda>m. prob (\<Union>k\<in>{0..m}. f k)) = (\<lambda>m. (\<Sum>k\<in>{0..m}. prob (disjointed (\<lambda>k. f k) k)))"
    using union_from_n_finite [where ?f="f" and ?n="0"] assms
    by force
  then show "convergent (\<lambda>m. prob (\<Union>k\<in>{0..m}. f k))"
    using \<open>convergent (\<lambda>m. (\<Sum>k\<in>{0..m}. prob (disjointed (\<lambda>k. f k) k)))\<close>
    by argo
qed

lemma (in prob_space) equiv:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes "\<forall>\<delta>>0. (\<lambda>m. prob (\<Union>k\<in>{0..}. 
    {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<delta>})) \<longlonglongrightarrow> 0"
    "\<forall>n. X n \<in> borel_measurable M"
  shows "\<forall>\<delta>>0. (\<lambda>n. prob (\<Union>j\<in>{n..}. 
    \<Union>k\<in>{n..}. {x \<in> space M. \<delta> \<le> \<bar>(\<Sum>i = 0..j. X i x) - (\<Sum>i = 0..k. X i x)\<bar>})) \<longlonglongrightarrow> 0"
proof -
  {fix A B :: "'a set"
    assume "\<forall>x. x\<in>space M = (x\<in>A\<or>x\<in>B)\<and>(\<not>(x\<in>A\<and>x\<in>B))"
    then have "space M-A=B"
      by blast}
  then have setsforequiv:"\<And>A B. (\<forall>x. x\<in>space M = (x\<in>A\<or>x\<in>B)\<and>(\<not>(x\<in>A\<and>x\<in>B))) \<Longrightarrow> space M-A=B"
    by blast
  have "\<And>j k x. \<bar>(\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)\<bar>
    = \<bar>\<Sum>i = Suc (min j k)..(max j k). X i x\<bar>"
  proof -
    {fix j k :: nat and x :: 'a
      have "{0..(max j k)} = {0..(min j k)}\<union>{Suc (min j k)..(max j k)}"
      proof (cases "max j k = min j k")
        case True
        then show ?thesis 
          by simp
      next
        case False
        then show ?thesis
          by fastforce
      qed
      have "finite {0..(min j k)} \<and> finite {Suc (min j k)..(max j k)}"
        by blast
      then have "(\<Sum>i = 0..(max j k). X i x) 
      = (\<Sum>i = 0..(min j k). X i x) + (\<Sum>i = Suc (min j k)..(max j k). X i x)"
        using \<open>{0..(max j k)} = {0..(min j k)}\<union>{Suc (min j k)..(max j k)}\<close>
        by (simp add: sum.union_disjoint)
      then have "(\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)
      = (\<Sum>i = Suc (min j k)..(max j k). X i x)"
        by argo}
    then show "\<And>j k x. \<bar>(\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)\<bar>
      = \<bar>\<Sum>i = Suc (min j k)..(max j k). X i x\<bar>"
      by presburger
  qed
  have "\<forall>\<delta>>0. (\<lambda>n. prob (\<Union>j\<in>{n..}. \<Union>k\<in>{n..}. 
      {x \<in> space M. \<delta> \<le> \<bar>(\<Sum>i = 0..j. X i x) - (\<Sum>i = 0..k. X i x)\<bar>}))
    = (\<lambda>n. prob (\<Union>j\<in>{n..}. \<Union>k\<in>{n..}. {x\<in>space M. \<bar>\<Sum>i = (Suc (min j k))..(max j k). X i x\<bar> \<ge> \<delta>}))"
  proof -
    {fix j k :: nat and x :: 'a
      have "\<bar>(\<Sum>i = 0..j. X i x) - (\<Sum>i = 0..k. X i x)\<bar> 
        = \<bar>(\<Sum>i = 0..max j k. X i x) - (\<Sum>i = 0..min j k. X i x)\<bar>"
        by linarith
      then have "\<bar>(\<Sum>i = 0..j. X i x) - (\<Sum>i = 0..k. X i x)\<bar> 
        = \<bar>\<Sum>i = Suc (min j k)..(max j k). X i x\<bar>"
        using \<open>\<And>j k x. \<bar>(\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)\<bar>
          = \<bar>\<Sum>i = Suc (min j k)..(max j k). X i x\<bar>\<close>
        by presburger}
    then show ?thesis
      by presburger
  qed      
  have "\<forall>\<delta>>0. (\<lambda>m. prob (\<Union>k\<in>{0..}. 
      {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<delta>}))
    = (\<lambda>m. prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>\<Sum>i = (Suc m)..(Suc m) + k. X i x\<bar> \<ge> \<delta>}))"
  proof -
    {fix m k :: nat and x :: 'a
      have "min m (m+1+k) = m \<and> max m (m+1+k) = (Suc m) + k"
        by force
      then have "\<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> 
        = \<bar>\<Sum>i = (Suc m)..(Suc m) + k. X i x\<bar>"
        using \<open>\<And>j k x. \<bar>(\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)\<bar>
          = \<bar>\<Sum>i = Suc (min j k)..(max j k). X i x\<bar>\<close> [where ?j="m" and ?k="m+1+k" and ?x="x"]
        by auto}
    then show "\<forall>\<delta>>0. (\<lambda>m. prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) 
        - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<delta>}))
      = (\<lambda>m. prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>\<Sum>i = (Suc m)..(Suc m) + k. X i x\<bar> \<ge> \<delta>}))"
      by presburger
  qed
  {fix \<epsilon> :: real 
    assume "\<epsilon>>0" 
    {fix x :: 'a and m :: nat 
      assume "x\<in>space M"
      assume "\<forall>k. (\<bar>(\<Sum>i\<in>{Suc m..(Suc m)+k}. X i x)\<bar> < \<epsilon>)"
      {fix j k :: nat
        assume "j\<ge>m \<and> k\<ge>m"
        then have "\<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>"
        proof (cases "min j k > m")
          case False
          then show ?thesis
          proof (cases "j=k")
            case True
            then show ?thesis
              using \<open>\<epsilon>>0\<close>
              by simp
          next
            case False
            then have "min j k = m \<and> (\<exists>l. (Suc m)+l = max j k)"
              using \<open>j\<ge>m \<and> k\<ge>m\<close> \<open>\<not>(min j k > m)\<close>
              by presburger
            then show ?thesis
              using \<open>\<forall>k. (\<bar>(\<Sum>i\<in>{Suc m..(Suc m)+k}. X i x)\<bar> < \<epsilon>)\<close> \<open>0 < \<epsilon>\<close> add_less_same_cancel1 
                linorder_le_less_linear mult_2 order_le_less_trans order_less_imp_not_less
              by metis
          qed
        next
          case True
          then show ?thesis
          proof (cases "j=k")
            case True
            then show ?thesis
              using \<open>\<epsilon>>0\<close>
              by simp
          next
            case False
            then have "max j k > m"
              using \<open>min j k > m\<close>
              by force
            then have "{Suc m..(max j k)} = {Suc m..(min j k)} \<union> {Suc (min j k)..(max j k)}
              \<and> {Suc m..(min j k)}\<inter>{Suc (min j k)..(max j k)}={} \<and> finite {Suc m..(min j k)}
              \<and> finite {Suc (min j k)..(max j k)}"
              using True
              by fastforce
            then have "(\<Sum>i\<in>{Suc m..(max j k)}. X i x) = (\<Sum>i\<in>{Suc m..(min j k)}. X i x) 
              + (\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x)"          
              by (metis sum.union_disjoint)
            then have "(\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x)
              = (\<Sum>i\<in>{Suc m..(max j k)}. X i x) - (\<Sum>i\<in>{Suc m..(min j k)}. X i x)"
              by argo
            then have "\<exists>l p. max j k = (Suc m)+l \<and> (min j k) = (Suc m)+p"
              using \<open>max j k > m\<close> \<open>min j k > m\<close>
              by presburger
            then show ?thesis
              using \<open>\<forall>k. (\<bar>(\<Sum>i\<in>{Suc m..(Suc m)+k}. X i x)\<bar> < \<epsilon>)\<close> \<open>max j k > m\<close>
                \<open>(\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x)
              = (\<Sum>i\<in>{Suc m..(max j k)}. X i x) - (\<Sum>i\<in>{Suc m..(min j k)}. X i x)\<close>
              by (smt (verit, del_insts))
          qed
        qed}
      then have "\<forall>j\<ge>m. \<forall>k\<ge>m. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>"
        by blast}
    then have "\<forall>m. \<forall>x\<in>{x\<in>space M. \<forall>k. (\<bar>(\<Sum>i\<in>{Suc m..(Suc m)+k}. X i x)\<bar> < \<epsilon>)}. 
      \<forall>j\<ge>m. \<forall>k\<ge>m. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>"
      by blast
    then have "\<forall>m. \<forall>x\<in>(\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>}).
      \<forall>j\<ge>m. \<forall>k\<ge>m. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>"
      by blast
    then have "\<forall>m. \<forall>x\<in>(\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>}).
      x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})"
      by force
    then have ss:"\<forall>m. (\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>}) 
      \<subseteq>(\<Inter>j\<in>{m..}. (\<Inter>k\<in>{m..}. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>}))"
      by auto
    have "\<And>m. space M - (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})
      = (\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>})"
    proof -
      have "\<forall>m. \<forall>x\<in>(\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>}). 
        x\<in>space M \<and> (\<forall>k. \<bar>\<Sum>i\<in>{Suc m..Suc m+k}. X i x\<bar> < \<epsilon>)"
      by fast
      then have "\<forall>m. \<forall>x\<in>(\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>}). 
        x\<in>space M \<and> \<not>(\<exists>k. \<bar>\<Sum>i\<in>{Suc m..Suc m+k}. X i x\<bar> \<ge> \<epsilon>)"
        by (smt (verit, del_insts))
      then have "\<And>x m. x\<in>space M \<and> x\<in>(\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>}) 
        \<Longrightarrow> x\<notin>(\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})"
        by blast
      then show "\<And>m. space M - (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})
        = (\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>})"
        by auto
    qed
    then have kcomp:"\<And>m. space M - (\<Inter>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> < \<epsilon>})
        = (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})"
      by blast
    have jkcomp:"\<And>m. space M - (\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
          {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
        = (\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})"
    proof -
      {fix m :: nat
        {fix x :: 'a
          {assume "x\<in>space M"
            have 0:"(\<forall>j\<ge>m. \<forall>k\<ge>m. \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>)
              \<or> (\<exists>j k. j\<ge>m \<and> k\<ge>m \<and> \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>)"
              by fastforce
            then have 1:"\<not>((\<forall>j\<ge>m. \<forall>k\<ge>m. \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>)
              \<and> (\<exists>j k. j\<ge>m \<and> k\<ge>m \<and> \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>))"
              using leD
              by metis
            then have 2:"x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<or> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc(min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})"
              using 0 \<open>x \<in> space M\<close> 
              by blast
            then have "\<not>(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<and> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))"
              using 1
              by blast
            then have "(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<or> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
              \<and> \<not>(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<and> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))"
              using 2 
              by blast}
          then have oneway:"x\<in>space M 
            \<Longrightarrow> (x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<or> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
              \<and> \<not>(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<and> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))"
            by presburger
          {assume "(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<or> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
              \<and> \<not>(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<and> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))"
            then have "x\<in>space M"
              by blast}
          then have "x\<in>space M = (x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<or> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
              \<and> \<not>(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<and> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))"
            using oneway
            by blast}
        then have "\<forall>x. x\<in>space M = (x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<or> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
              \<and> \<not>(x\<in>(\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
              \<and> x\<in>(\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. 
                {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))"
          by blast
        then have "space M - (\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
            {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
          = (\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})"
          using setsforequiv
          by meson}
      then show "\<And>m. space M - (\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
          {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> < 2 * \<epsilon>})
        = (\<Union>j\<in>{m..}. \<Union>k\<in>{m..}. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})"
        by presburger
    qed
    then have "\<forall>m. (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
      \<subseteq>(\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})"
      using kcomp ss 
      by (metis (no_types, lifting) Diff_iff 
          \<open>\<forall>m. \<forall>x\<in>\<Inter>k\<in>{0..}. {x \<in> space M. \<bar>\<Sum>i = Suc m..Suc m + k. X i x\<bar> < \<epsilon>}. 
          x \<in> (\<Inter>j\<in>{m..}. \<Inter>k\<in>{m..}. 
          {x \<in> space M. \<bar>\<Sum>i = Suc (min j k)..max j k. X i x\<bar> < 2 * \<epsilon>})\<close> subsetI)}
  then have "\<forall>m. \<forall>\<epsilon>>0. (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
      \<subseteq>(\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})"
    by presburger
  then have "\<forall>m. \<forall>\<epsilon>>0. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
      \<le> prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})"
  proof -
    have "\<forall>j k. (\<lambda>x. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar>) \<in> borel_measurable M "
      using assms(2) borel_measurable_abs borel_measurable_sum
      by metis
    then have "\<And>j k. \<forall>\<epsilon>>0. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>} \<in> events"
      using borel_measurable_iff_ge
      by fast
    then have "\<forall>m. \<forall>\<epsilon>>0. (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
      {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})) \<in> events"
    proof -
      have "\<forall>(\<epsilon>::real)>0. 2 * \<epsilon> > 0"
        by simp
      then show ?thesis
        using \<open>\<And>j k. \<forall>\<epsilon>>0. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>} \<in> events\<close>
        by fast
    qed
    then have "\<forall>m. \<forall>\<epsilon>>0. (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
      {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})) \<in> events"
      by presburger
    have "\<forall>m. \<forall>\<epsilon>>0. (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>}) \<in> events"
    proof -
      {fix m k :: nat
        have "min m (Suc m+k) = m \<and> max m (Suc m+k) = Suc m+k"
          by simp
        then have "\<forall>\<epsilon>>0. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc m..Suc m+k}. X i x\<bar> \<ge> \<epsilon>} \<in> events"
          using \<open>\<And>j k. \<forall>\<epsilon>>0. {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>} \<in> events\<close>
            [where ?j="m" and ?k="Suc m+k"]
          by presburger}
      then show ?thesis
        by blast
    qed
    then show ?thesis
      using \<open>\<forall>m. \<forall>\<epsilon>>0. (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
      \<subseteq>(\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})\<close>
      \<open>\<forall>m. \<forall>\<epsilon>>0. (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>})) \<in> events\<close>
      using finite_measure_mono 
      by presburger
  qed
  then have "\<forall>\<epsilon>>0. \<forall>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
      \<le> prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<epsilon>})"
  proof -
    {fix m :: nat
      have "\<forall>\<delta>>0. prob (\<Union>k\<in>{0..}. 
        {x \<in> space M. \<delta> \<le> \<bar>(\<Sum>i = 0..m + 1 + k. X i x) - (\<Sum>i = 0..m. X i x)\<bar>}) 
      = prob (\<Union>k\<in>{0..}. {x \<in> space M. \<delta> \<le> \<bar>\<Sum>i = Suc m..Suc m + k. X i x\<bar>})"
        using \<open>\<forall>\<delta>>0. (\<lambda>m. prob (\<Union>k\<in>{0..}. 
            {x \<in> space M. \<delta> \<le> \<bar>(\<Sum>i = 0..m + 1 + k. X i x) - (\<Sum>i = 0..m. X i x)\<bar>})) 
          = (\<lambda>m. prob (\<Union>k\<in>{0..}. {x \<in> space M. \<delta> \<le> \<bar>\<Sum>i = Suc m..Suc m + k. X i x\<bar>}))\<close>
        by meson}
    then show ?thesis
      using \<open>\<forall>m. \<forall>\<epsilon>>0. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
      \<le> prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i\<in>{Suc m..Suc m+k}. X i x)\<bar> \<ge> \<epsilon>})\<close>
      by presburger
  qed
  have "(\<lambda>n. 0) \<longlonglongrightarrow> 0"
    by simp
  {fix \<epsilon> :: real
    assume "\<epsilon>>0"
    then have "\<epsilon>/2>0"
      by simp
    have "\<And>m. (\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>}))) m \<ge> (\<lambda>n. 0) m"
      by simp
    have "\<And>m. (\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>}))) m
      \<le> (\<lambda>m. prob (\<Union>k\<in>{0..}. 
        {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<epsilon>/2})) m"
      using \<open>\<forall>\<epsilon>>0. \<forall>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
          {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> 2 * \<epsilon>}))
        \<le> prob (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<epsilon>})\<close> 
        \<open>\<epsilon>/2>0\<close>
      by fastforce
    then have "(\<lambda>m. prob (\<Union>k\<in>{0..}. 
      {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<epsilon>/2})) \<longlonglongrightarrow> 0"
      using assms(1) \<open>\<epsilon>/2>0\<close>
      by blast
    then have "(\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
      {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>}))) \<longlonglongrightarrow> 0"
      using \<open>\<And>m. (\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
          {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>}))) m
        \<le> (\<lambda>m. prob (\<Union>k\<in>{0..}. 
          {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<epsilon>/2})) m\<close>
        \<open>\<And>m. (\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
          {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>}))) m \<ge> 0\<close> \<open>(\<lambda>n. 0) \<longlonglongrightarrow> 0\<close> 
        tendsto_sandwich [where 
          ?g="\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
            {x\<in>space M. \<bar>\<Sum>i\<in>{Suc (min j k)..(max j k)}. X i x\<bar> \<ge> \<epsilon>}))"
          and ?h="\<lambda>m. prob (\<Union>k\<in>{0..}. 
            {x\<in>space M. \<bar>(\<Sum>i = 0..m+1+k. X i x) - (\<Sum>i = 0..m. X i x)\<bar> \<ge> \<epsilon>/2})"
          and ?f="\<lambda>n. 0" and ?c="0"] 
      by fastforce
    then have "(\<lambda>m. prob (\<Union>j\<in>{m..}. (\<Union>k\<in>{m..}. 
        {x\<in>space M. \<bar>(\<Sum>i = 0..j. X i x) - (\<Sum>i = 0..k. X i x)\<bar> \<ge> \<epsilon>}))) \<longlonglongrightarrow> 0"
      using \<open>\<forall>\<delta>>0. (\<lambda>n. prob (\<Union>j\<in>{n..}. \<Union>k\<in>{n..}. 
          {x \<in> space M. \<delta> \<le> \<bar>(\<Sum>i = 0..j. X i x) - (\<Sum>i = 0..k. X i x)\<bar>}))
        = (\<lambda>n. prob (\<Union>j\<in>{n..}. \<Union>k\<in>{n..}. 
          {x\<in>space M. \<bar>\<Sum>i = (Suc (min j k))..(max j k). X i x\<bar> \<ge> \<delta>}))\<close> \<open>\<epsilon>>0\<close>
      by presburger}
  then show ?thesis
    by blast
qed

lemma convlims:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "convergent f" "convergent g" "\<forall>n. f n \<le> g n"
  shows "lim f \<le> lim g"
proof -
  obtain F G where 1:"g \<longlonglongrightarrow> G \<and> f \<longlonglongrightarrow> F"
    using assms(1,2) convergentD
    by blast
  then have "F\<le>G"
    using assms lim_mono 
    by blast
  then show ?thesis
    using 1 limI
    by blast
qed

lemma convergent_div_const:
  fixes f :: "nat \<Rightarrow> real" and c :: real
  assumes "convergent f" 
  shows "convergent (\<lambda>n. f n / c)"
proof -
  have "convergent (\<lambda>n. 1/c)"
    using convergent_const
    by blast
  then show ?thesis
    using assms convergent_mult
    by fastforce
qed

lemma mini_squeeze_lemma:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "\<forall>n. f n \<ge> 0" "\<forall>n. f n \<le> g n" "g \<longlonglongrightarrow> 0"
  shows "f \<longlonglongrightarrow> 0"
  using LIMSEQ_squeeze assms summable_LIMSEQ_zero summable_zero
  by (smt (verit, del_insts))

lemma suminf_exist_split3:
  fixes f :: "nat \<Rightarrow> real"
  assumes "summable f"
  shows "(\<lambda>m. (\<Sum>i. f (i+(m+1)))) \<longlonglongrightarrow> 0"
  using assms suminf_exist_split2 LIMSEQ_ignore_initial_segment 
  by blast

text\<open>Ash, 6.2.1, more general as no requirement on independent random variables\<close>
theorem (in prob_space) rv_convergence_crit:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes X2sum: "summable (\<lambda>n. expectation (\<lambda>x. (X n x)^2))"
    and Xexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M X borel) (X (Suc n)) x = 0"
    and Xexp0:"expectation (X 0) = 0"
    and Xpint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (I!i) x))"
  shows "AE x in M. summable (\<lambda>n. X n x)"
proof -
  have Xpintm:"\<forall>I m. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (m+1+I!i) x))"
    using Xpint 
    by fastforce
  have Xint1:"\<forall>n. integrable M (X n)"
    using Xpint integrable_mults 
    by blast
  have Xint1m:"\<forall>n m. integrable M (X (m+1+n))"
    using Xpint integrable_mults 
    by blast
  have Xmes:"\<forall>n. X n \<in> borel_measurable M"
    using Xint1
    by blast
  have Xmesm:"\<forall>n m. X (m+1+n) \<in> borel_measurable M"
    using Xint1m
    by blast
  then have Xexpm:"\<forall>n m. AE x in M. real_cond_exp M (filtration_sequence n M (\<lambda>i. X (m+1+i)) borel)
    ((\<lambda>i. X (m+1+i)) (Suc n)) x = 0"
    using real_cond_exp_filtration_shift Xint1 Xexp
    by blast
  let ?F="\<lambda>n. filtration_sequence n M X borel"
  have XFmes:"\<forall>n. \<forall>m\<ge>n. X n \<in> borel_measurable (?F m)"
    using filtration_sequence_measurable Xmes 
    by blast
  have SAF:"\<forall>n. subalgebra M (?F n)"
    using Xmes filtration_sequence_filtration(2) 
    by blast
  then have SFAF:"\<forall>n. sigma_finite_subalgebra M (?F n)"
    unfolding sigma_finite_subalgebra_def
    using prob_space_axioms prob_space_imp_sigma_finite prob_space_restr_to_subalg
    by blast
  have "\<forall>n. expectation (X n) = 0"
  proof -
    {fix n :: nat
      have "AE x in M. real_cond_exp M (?F n) (X (Suc n)) x = 0"
        using Xexp 
        by blast
      then have "expectation (X (Suc n)) = 0"
        using Xint1 SFAF sigma_finite_subalgebra.real_cond_exp_int(2) integral_eq_zero_AE 
        by metis}
    then have "\<forall>n>0. expectation (X n) = 0"
      using gr0_implies_Suc by auto
    then show ?thesis
      using Xexp0 gr0I
      by metis
  qed
  then have "\<forall>n. variance (X n) = expectation (\<lambda>x. (X n x - 0)^2)"
    by presburger
  then have "\<forall>n. variance (X n) = expectation (\<lambda>x. (X n x)^2)"
    by auto
  then have "summable (\<lambda>n. variance (X n))"
    using X2sum 
    by presburger
  have "\<And>j k x. (\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)
    = (\<Sum>i = Suc (min j k)..(max j k). X i x)"
  proof -
    {fix j k :: nat and x :: 'a
      have "{0..(max j k)} = {0..(min j k)}\<union>{Suc (min j k)..(max j k)}"
      proof (cases "max j k = min j k")
        case True
        then show ?thesis 
          by simp
      next
        case False
        then show ?thesis
          by fastforce
      qed
      have "finite {0..(min j k)} \<and> finite {Suc (min j k)..(max j k)}"
        by blast
      then have "(\<Sum>i = 0..(max j k). X i x) 
      = (\<Sum>i = 0..(min j k). X i x) + (\<Sum>i = Suc (min j k)..(max j k). X i x)"
        using \<open>{0..(max j k)} = {0..(min j k)}\<union>{Suc (min j k)..(max j k)}\<close>
        by (simp add: sum.union_disjoint)
      then have "(\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)
      = (\<Sum>i = Suc (min j k)..(max j k). X i x)"
        by argo}
    then show "\<And>j k x. (\<Sum>i = 0..(max j k). X i x) - (\<Sum>i = 0..(min j k). X i x)
    = (\<Sum>i = Suc (min j k)..(max j k). X i x)"
      by blast
  qed
  let ?S = "\<lambda>n. (\<lambda>x. (\<Sum>i\<in>{0..n}. X i x))"
  have Smes:"\<forall>n. ?S n \<in> borel_measurable M"
    using Xmes borel_measurable_sum
    by metis
  have "\<And>n::nat. {..n}={0..n}"
    by fastforce
  then have "\<forall>x. summable (\<lambda>n. X n x) = convergent (\<lambda>n. ?S n x)"
    using summable_iff_convergent'
    by auto
  then have "\<forall>x. summable (\<lambda>n. X n x) = Cauchy (\<lambda>n. ?S n x)"
    using Cauchy_convergent_iff
    by blast
  then have "(AE x in M. summable (\<lambda>n. X n x)) 
    = (\<forall>\<delta>>0. (\<lambda>n. measure M (\<Union>j\<in>{n..}. (\<Union>k\<in>{n..}. {x\<in>space M. \<bar>?S j x - ?S k x\<bar> \<ge> \<delta>}))) \<longlonglongrightarrow> 0)"
    using Cauchy_meas_seq Smes 
    by presburger
  then have prst1:"(\<forall>\<delta>>0. (\<lambda>m. measure M (\<Union>k\<in>{0..}. 
      {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})) \<longlonglongrightarrow> 0) \<Longrightarrow> (AE x in M. summable (\<lambda>n. X n x))"
    using equiv Xmes
    by presburger
  have S1:"\<And>x n k. \<bar>?S (n+1+k) x - ?S n x\<bar> = \<bar>\<Sum>i\<in>{n+1..n+1+k}. X i x\<bar>"
  proof -
    {fix k :: nat
      have "\<And>n x. ?S (n+1+k) x - ?S n x = (\<Sum>i\<in>{n+1..n+1+k}. X i x)"
      proof (induct k)
        case 0
        then show ?case by auto
      next
        case (Suc m)
        then show ?case by auto
      qed}
    then show "\<And>x n k. \<bar>?S (n+1+k) x - ?S n x\<bar> = \<bar>\<Sum>i\<in>{n+1..n+1+k}. X i x\<bar>"
      by presburger
  qed
  then have prst2:"\<forall>\<delta>>0. (\<lambda>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})) 
      = (\<lambda>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))"
    using S1 
    by presburger
  have "\<And>j k. (\<lambda>x. \<Sum>i = j..k. X i x) \<in> borel_measurable M"
    using Xmes borel_measurable_sum
    by metis
  then have "\<And>j k. (\<lambda>x. \<bar>\<Sum>i = j..k. X i x\<bar>) \<in> borel_measurable M"
    using borel_measurable_abs
    by blast
  then have "\<And>\<delta> j k. {x\<in>space M. \<bar>\<Sum>i = j..k. X i x\<bar> \<ge> \<delta>} \<in> events"
    by force
  then have "\<And>\<delta> j. range (\<lambda>k. {x\<in>space M. \<bar>\<Sum>i = j+1..j+1+k. X i x\<bar> \<ge> \<delta>}) \<subseteq> events"
    by blast
  {fix m :: nat and \<delta> :: real
    assume "\<delta>>0"
    then have "measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}) 
      = lim (\<lambda>n. measure M (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))"
      using prob_UNION \<open>\<And>\<delta> j. range (\<lambda>k. {x\<in>space M. \<bar>\<Sum>i = j+1..j+1+k. X i x\<bar> \<ge> \<delta>}) \<subseteq> events\<close>
      by presburger}
  then have prst3:"\<forall>\<delta>>0. (\<lambda>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})) 
      = (\<lambda>m. lim (\<lambda>n. measure M (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})))"
    using prst2 
    by presburger
  have "\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
    = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>}"
  proof -
    {fix \<delta> :: real and m n :: nat 
      assume "\<delta>>0"
      {fix x :: 'a
        have fin:"finite' {0..n}"
          by simp
        {assume "x\<in>(\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})"
          then obtain k where k_defn:"x\<in>space M \<and> k\<in>{0..n} \<and> \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>"
            by fastforce
          then have "x\<in>space M \<and> Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>"
          proof -
            have "\<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<le> Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n})"
              using k_defn 
              by simp
            then show ?thesis
              using k_defn 
              by linarith
          qed
          then have "x\<in>{x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>}"
            by blast}
        then have oneway:"(x\<in>(\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))
          \<Longrightarrow> (x\<in>{x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>})"
          by argo
        {assume "x\<in>{x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>}"
          then have 2:"x\<in>space M \<and> Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>"
            by blast
          then have "\<exists>k\<in>{0..n}. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) 
            = \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>"
            using Max_in image_iff image_is_empty fin finite_imageI
            by (metis (no_types, lifting))
          then have "(x\<in>(\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))"
            using 2 
            by force}
        then have "(x\<in>(\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))
          = (x\<in>{x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>})"
          using oneway 
          by argo}}
    then have "\<And>m n x. \<forall>\<delta>>0. (x\<in>(\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))
          = (x\<in>{x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>})"
      by blast
    then show "\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
    = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>}"
      by blast
  qed
  then have "\<And>m. \<forall>\<delta>>0. convergent (\<lambda>n. prob (\<Union>k\<in>{0..n}. 
      {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))"
    using prob_UNION(2) 
      \<open>\<And>j \<delta>. range (\<lambda>k. {x \<in> space M. \<delta> \<le> \<bar>\<Sum>i = j + 1..j + 1 + k. X i x\<bar>}) \<subseteq> events\<close>
    by meson
  have "\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
      = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}"
  proof -
    {fix m :: nat
      have Xmint:"\<And>i. integrable M (\<lambda>x. X (m+1+i) x)"
        using Xint1
        by blast
      then have 5:"\<And>n. \<forall>\<delta>>0. {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}
        = {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}"
      proof -
        {fix x :: 'a and k :: nat
          have "(\<Sum>i\<in>{m+1..m+1+k}. X i x) = (\<Sum>i\<in>{0..k}. X (m+1+i) x)"
          proof (induction k)
            case 0 then show ?case by simp
          next
            case (Suc l)          
            then show ?case by simp
          qed}
        then show "\<And>n. \<forall>\<delta>>0. {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}
        = {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}"
          by presburger
      qed}
    then have "\<And>m n. \<forall>\<delta>>0. {x \<in> space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)} =
        {x \<in> space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}"
      by blast
    then show "\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
      = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}"
      using \<open>\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
    = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>}\<close>
      by presburger
  qed
  then have cmax:"\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. prob 
    {x \<in> space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m + 1 + i) x\<bar>)})"
    using \<open>\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
      = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}\<close>
      \<open>\<And>m. \<forall>\<delta>>0. convergent (\<lambda>n. prob (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>}))\<close>
    by presburger
  then have prst4:"\<forall>\<delta>>0. (\<lambda>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})) 
      = (\<lambda>m. lim (\<lambda>n. measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}))"
    using prst3 \<open>\<And>m n. \<forall>\<delta>>0. (\<Union>k\<in>{0..n}. {x\<in>space M. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar> \<ge> \<delta>})
    = {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{m+1..m+1+k}. X i x\<bar>) ` {0..n}) \<ge> \<delta>}\<close>
    by presburger
  then have prst5:"\<forall>\<delta>>0. (\<lambda>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})) 
      = (\<lambda>m. lim (\<lambda>n. measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}))"
  proof -
    {fix m :: nat
      have Xmint:"\<And>i. integrable M (\<lambda>x. X (m+1+i) x)"
        using Xint1
        by blast
      then have 5:"\<And>n. \<forall>\<delta>>0. measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}
        = measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}"
      proof -
        {fix x :: 'a and k :: nat
          have "(\<Sum>i\<in>{m+1..m+1+k}. X i x) = (\<Sum>i\<in>{0..k}. X (m+1+i) x)"
          proof (induction k)
            case 0 then show ?case by simp
          next
            case (Suc l)          
            then show ?case by simp
          qed}
        then show "\<And>n. \<forall>\<delta>>0. measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}
        = measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}"
          by presburger
      qed}
    then have x:"\<And>m. \<forall>\<delta>>0. \<forall>n. measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}
        = measure M {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}"
      by blast
    then have "\<forall>\<delta>>0. (\<lambda>m. lim (\<lambda>n. measure M 
          {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m+1+i) x\<bar>)}))
        = (\<lambda>m. lim (\<lambda>n. prob {x\<in>space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = m+1..m+1+k. X i x\<bar>)}))"
      using x
      by presburger
    then show ?thesis
      using prst4
      by (metis (mono_tags, lifting))
  qed
  {fix m n :: nat and \<delta> :: real
    assume "\<delta>>0"
    have 6:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. \<Prod>i\<in>{0..<length I}. X (m+1+(I!i)) x)"
      using Xpint 
      by fastforce
    have "\<forall>n. (\<lambda>i x. X (m+1+i) x) n \<in> borel_measurable 
      (filtration_sequence n M (\<lambda>i x. X (m+1+i) x) borel)"
      using filtration_sequence_measurable Xmes le_refl
      by metis
    then have "prob {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}
      \<le> (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)"
      using \<open>\<delta>>0\<close> Xexpm 6 Xint1m kolmogorov_inequality [where ?f="\<lambda>i x. X (m+1+i) x" 
          and ?g="\<lambda>i x. X (m+1+i) x" and ?m="n" and ?\<epsilon>="\<delta>"] 
      by presburger}
  then have "\<forall>\<delta>>0. \<forall>n m. prob {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}
    \<le> (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)"
    by blast
  {fix x :: 'a and k m :: nat
    have "(\<Sum>i\<in>{m+1..m+1+k}. expectation (\<lambda>x. (X i x)^2)) 
      = (\<Sum>i\<in>{0..k}. expectation (\<lambda>x. (X (m+1+i) x)^2))"
    proof (induction k)
      case 0 then show ?case by simp
    next
      case (Suc l)          
      then show ?case by simp
    qed}
  then have "\<forall>\<delta> n m x. (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2))
    = (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2))"
    by presburger
  then have prsta:"\<forall>\<delta>>0. \<forall>n m. prob {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}
    \<le> (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2)) / (\<delta>^2)"
      using \<open>\<forall>\<delta>>0. \<forall>n m. prob {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>}
        \<le> (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)\<close>
      by presburger
  have "\<And>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)))"
  proof -
    {fix m :: nat
      {fix n :: nat
        have "n+(m+1) = m+1+n \<and> 0+(m+1) = m+1 \<and> (\<forall>i. i+(m+1) = m+1+i)"
          by simp
        then have "(\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (i+(m+1)) x)^2)) 
          = (\<Sum>i\<in>{0+(m+1)..n+(m+1)}. expectation (\<lambda>x. (X i x)^2))"
          using sum.shift_bounds_cl_nat_ivl [where ?g="\<lambda>i. expectation (\<lambda>x. (X i x)^2)" and ?m="0" 
              and ?n="n" and ?k="m+1"]
          by presburger
        then have "(\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) 
          = (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2))"
        proof -
          have "\<And>i. expectation (\<lambda>x. (X (m+1+i) x)^2) = expectation (\<lambda>x. (X (i+(m+1)) x)^2)"
            by (simp add: add.commute)
          then have "(\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) 
            = (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (i+(m+1)) x)^2))"
            by presburger
          have "{m+1..m+1+n} = {0+(m+1)..n+(m+1)}"
            by force
          then have "(\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2)) 
            = (\<Sum>i\<in>{0+(m+1)..n+(m+1)}. expectation (\<lambda>x. (X i x)^2))"
            by presburger
          then show ?thesis
            using \<open>(\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) 
              = (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (i+(m+1)) x)^2))\<close>
              \<open>(\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (i+(m+1)) x)^2)) 
                = (\<Sum>i\<in>{0+(m+1)..n+(m+1)}. expectation (\<lambda>x. (X i x)^2))\<close>
            by presburger
        qed}
      then have "\<forall>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) 
        = (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2))"
        by blast
      then have "convergent (\<lambda>n. (\<Sum>i\<in>{..n}. expectation (\<lambda>x. (X i x)^2)))"
        using X2sum summable_iff_convergent'
        by blast
      then have "convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X i x)^2)))"
      proof -
        have "\<And>n::nat. {0..n}={..n}"
          by fastforce
        then show ?thesis
          using \<open>convergent (\<lambda>n. (\<Sum>i\<in>{..n}. expectation (\<lambda>x. (X i x)^2)))\<close>
          by presburger
      qed
      then have "convergent (\<lambda>n. (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2)))"
      proof -
        have "(\<lambda>n. (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2))) 
          = (\<lambda>i. (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X i x)^2))) (i+(m+1)))"
          by (simp add: add.commute)
        then have "convergent (\<lambda>i. (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X i x)^2))) (i+(m+1)))"
          using \<open>convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X i x)^2)))\<close>
            convergent_ignore_initial_segment 
            [where ?f="\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X i x)^2))" and ?m="m+1"]
          by presburger
        then show ?thesis
          using \<open>(\<lambda>n. (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2))) 
            = (\<lambda>i. (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X i x)^2))) (i+(m+1)))\<close>
          by presburger
      qed
      then have "convergent (\<lambda>n. (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2)))"
      proof -
        have "\<And>n. {0..m}\<union>{m+1..m+1+n} = {0..m+1+n} \<and> finite {0..m} 
          \<and> finite {m+1..m+1+n} \<and> {0..m}\<inter>{m+1..m+1+n}={}"
          by fastforce
        then have "\<And>n. (\<Sum>i\<in>{0..m}. expectation (\<lambda>x. (X i x)^2)) 
          + (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2))
          = (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2))"
          using sum.union_disjoint 
          by metis
        then have "\<And>n. (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2))
          = (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2)) - (\<Sum>i\<in>{0..m}. 
            expectation (\<lambda>x. (X i x)^2))"
          using add.commute eq_diff_eq 
          by metis
        then have "(\<lambda>n. (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2)))
          = (\<lambda>n. (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2)) - (\<Sum>i\<in>{0..m}. 
            expectation (\<lambda>x. (X i x)^2)))"
          by presburger
        then show ?thesis
          using \<open>convergent (\<lambda>n. (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2)))\<close>
            convergent_add_const_right_iff 
            [where ?f="\<lambda>n. (\<Sum>i\<in>{0..m+1+n}. expectation (\<lambda>x. (X i x)^2))"
              and ?c="-(\<Sum>i\<in>{0..m}. expectation (\<lambda>x. (X i x)^2))"]
          by simp
      qed}
    then show "\<And>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)))"
      using \<open>\<forall>\<delta> n m x. (\<Sum>i\<in>{m+1..m+1+n}. expectation (\<lambda>x. (X i x)^2))
    = (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2))\<close>
      by simp
  qed
  then have "\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))"
    using convergent_div_const
    by presburger
  have "\<forall>\<delta>>0. \<forall>n m. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)
    = (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))"
    using sum_divide_distrib 
    by blast
  then have "\<forall>\<delta>>0. \<forall>m. (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))
    = (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))"
    by presburger
  then have "\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))"
    using \<open>\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))\<close>
    by presburger
  have "\<forall>\<delta>>0. \<forall>m. lim (\<lambda>n. prob {x\<in>space M. Max ((\<lambda>k. \<bar>\<Sum>i\<in>{0..k}. X (m+1+i) x\<bar>) ` {0..n}) \<ge> \<delta>})
        \<le> lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))"
    using cmax prsta 
      \<open>\<And>n m \<delta>. 0 < \<delta> \<Longrightarrow> prob {x \<in> space M. \<delta> \<le> (MAX k\<in>{0..n}. \<bar>\<Sum>i = 0..k. X (m + 1 + i) x\<bar>)} 
        \<le> (\<Sum>i = 0..n. expectation (\<lambda>x. (X (m + 1 + i) x)\<^sup>2)) / \<delta>\<^sup>2\<close> convlims 
      \<open>\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))\<close>
      \<open>\<forall>\<delta>>0. \<forall>m. (\<lambda>n. (\<Sum>i\<in>{0..n}. expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))
        = (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))\<close>
    by (metis (mono_tags, lifting))
  then have "\<forall>\<delta>>0. \<forall>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})
        \<le> lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))"
    using prst5
    by (smt (verit))
  have "\<forall>\<delta>>0. \<forall>m. summable (\<lambda>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))"
    using \<open>\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))\<close>
      sums_def' summable_def convergent_def
    by fast
  have "\<forall>\<delta>>0. \<forall>m. lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))
        = (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))"
  proof -
    {fix \<delta> :: real and m :: nat
      assume "\<delta>>0"
      then have "(\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))
        \<longlonglongrightarrow> lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))"
        using lim_conv 
          \<open>\<forall>\<delta>>0. \<forall>m. convergent (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))\<close>
        by presburger
      have "(\<lambda>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))
        sums lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))"
        using sums_def' sums_summable 
          \<open>(\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))
        \<longlonglongrightarrow> lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))\<close>
        by blast
      then have "lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))
          = (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))"
        using \<open>\<forall>\<delta>>0. \<forall>m. summable (\<lambda>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))\<close>
         \<open>(\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))
          \<longlonglongrightarrow> lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))\<close>
        by (metis sums_iff)}
    then show ?thesis
      by presburger
  qed
  then have "\<forall>\<delta>>0. \<forall>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})
        \<le> (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))"
    using \<open>\<forall>\<delta>>0. \<forall>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})
        \<le> lim (\<lambda>n. (\<Sum>i\<in>{0..n}. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)))\<close>
    by presburger
  then have "\<forall>\<delta>>0. (\<lambda>m. (\<Sum>i. (expectation (\<lambda>x. (X (i+(m+1)) x)^2)) / (\<delta>^2))) \<longlonglongrightarrow> 0"
    using X2sum summable_divide suminf_exist_split3
    by blast
  then have "\<forall>\<delta>>0. (\<lambda>m. (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))) \<longlonglongrightarrow> 0"
  proof -
    have "\<forall>\<delta>>0. \<forall>m. \<forall>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2)
      = (expectation (\<lambda>x. (X (i+(m+1)) x)^2)) / (\<delta>^2)"
      using add.commute 
      by metis
    then have "\<forall>\<delta>>0. \<forall>m. (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))
      = (\<Sum>i. (expectation (\<lambda>x. (X (i+(m+1)) x)^2)) / (\<delta>^2))"
      by presburger
    then show ?thesis
      using \<open>\<forall>\<delta>>0. (\<lambda>m. (\<Sum>i. (expectation (\<lambda>x. (X (i+(m+1)) x)^2)) / (\<delta>^2))) \<longlonglongrightarrow> 0\<close>
      by presburger
  qed
  then have "\<forall>\<delta>>0. (\<lambda>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>}))
      \<longlonglongrightarrow> 0"
    using \<open>\<forall>\<delta>>0. \<forall>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})
        \<le> (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))\<close>
  proof -
    have "\<forall>\<delta>>0. \<forall>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>}) \<ge> 0"
      by simp
    then show ?thesis
      using \<open>\<forall>\<delta>>0. \<forall>m. measure M (\<Union>k\<in>{0..}. {x\<in>space M. \<bar>?S (m+1+k) x - ?S m x\<bar> \<ge> \<delta>})
        \<le> (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))\<close> mini_squeeze_lemma
        \<open>\<forall>\<delta>>0. (\<lambda>m. (\<Sum>i. (expectation (\<lambda>x. (X (m+1+i) x)^2)) / (\<delta>^2))) \<longlonglongrightarrow> 0\<close>
      by meson
  qed
  then show ?thesis
    using prst1 
    by argo
qed

lemma borel_measurable_list_prod:
  fixes I :: "nat list" and f :: "nat \<Rightarrow> 'a \<Rightarrow> real" and M :: "'a measure"
  assumes "\<forall>n. f n \<in> borel_measurable M" "length I > 0"
  shows "(\<lambda>x. (\<Prod>i\<in>{0..<length I}. f (I!i) x)) \<in> borel_measurable M"
proof (insert assms, induct I)
  case Nil
  then show ?case 
    using assms 
    by blast
next
  case (Cons x xs)
  then show ?case
  proof (cases "xs=[]")
    case True
    then show ?thesis
      using assms
      by simp
  next
    case False
    then show ?thesis
      using assms borel_measurable_prod
      by metis
  qed
qed

lemma (in prob_space) expectation_diff_const:
  fixes c :: real and R :: "'a \<Rightarrow> real"
  assumes "integrable M R"
  shows "expectation (\<lambda>x. R x - c) = expectation R - c"
proof -
  have "measure M (space M) = 1"
    by (simp add: prob_space)
  then have "expectation (\<lambda>x. c) = c"
    by auto
  then show "expectation (\<lambda>x. R x - c) = expectation R - c"
    using \<open>integrable M R\<close> Bochner_Integration.integral_diff [where ?f="R" and ?g="\<lambda>x. c"]
    by force
qed

subsection\<open>Dvoretzky stochastic approximation theorem\<close>
theorem (in prob_space) Dvoretzky_stochastic_approximation:
  fixes X T Y :: "nat \<Rightarrow> 'a \<Rightarrow> real"
    and \<alpha> \<beta> \<gamma> :: "nat \<Rightarrow> real"
  assumes \<alpha>nn:"\<forall>n. \<alpha> n \<ge> 0" 
    and \<beta>nn:"\<forall>n. \<beta> n \<ge> 0" 
    and \<gamma>nn:"\<forall>n. \<gamma> n \<ge> 0" 
    and \<alpha>tt0:"\<alpha> \<longlonglongrightarrow> 0" 
    and \<beta>sum:"summable \<beta>" 
    and \<gamma>div:"\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. \<gamma> i) > \<epsilon>"
    and TadX:"\<forall>n. T n \<in> borel_measurable (filtration_sequence n M X borel)"
    and YadX:"\<forall>n. Y n \<in> borel_measurable (filtration_sequence n M X borel)"
    and Xmes:"\<forall>n. X n \<in> measurable M borel"
    and Ypint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. Y (I!i) x))"
    and Xsucdep:"\<forall>n. (\<lambda>x. X (Suc n) x) = (\<lambda>x. T n x + Y n x)"
    and Yexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0"
    and Yexp0:"expectation (Y 0) = 0"
    and Y2sum:"summable (\<lambda>n. expectation (\<lambda>x. (Y n x) ^ 2))"
    and T:"\<forall>n x. \<bar>T n x\<bar> \<le> max (\<alpha> n) ((1 + \<beta> n) * \<bar>X n x\<bar> - \<gamma> n)"
  shows "AE x in M. (\<lambda>n. X n x) \<longlonglongrightarrow> 0"
proof -
  let ?F = "\<lambda>n. filtration_sequence n M X borel"
  have XrvF:"\<forall>n. X n \<in> borel_measurable (?F n)"
    using Xmes filtration_sequence_measurable integrable_mults
    by blast
  have "\<forall>n. T n \<in> borel_measurable M"
    using TadX filtration_sequence_filtration(2) Xmes measurable_from_subalg
    by metis
  then have sTmes:"\<forall>n. (\<lambda>x. sgn (T n x)) \<in> borel_measurable M"
    using borel_measurable_sgn measurable_compose_rev 
    by blast
  then have sTmes_mult:"\<forall>n m. (\<lambda>x. sgn (T n x) * sgn (T m x)) \<in> borel_measurable M"
    using borel_measurable_times
    by blast
  have Yint:"\<forall>n. integrable M (Y n)" 
    using Ypint integrable_mults
    by blast
  have Y2int:"\<forall>n. integrable M (\<lambda>x. (Y n x)^2)"
    using Ypint integrable_mults
    by blast
  have SAF:"\<forall>n. subalgebra M (?F n)"
    using filtration_sequence_filtration(2) Xmes
    by blast
  have "\<And>x. \<forall>n. (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2)) n \<ge> 0"
    by simp
  then obtain a'' :: "nat \<Rightarrow> real" where a''_defn:"(\<forall>\<epsilon>. eventually (\<lambda>n. \<epsilon> < a'' n) sequentially) 
    \<and> (\<forall>n. 0 < a'' n) \<and> summable (\<lambda>n. (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2)) n * a'' n)"
    using Y2sum duboisreymond_test_real_nn
    by meson
  then obtain a' :: "nat \<Rightarrow> real" where a'_defn:"\<And>n. a' n = sqrt (1 / (a'' n))"
    by simp
  then have "(\<forall>n. 0 < a' n)"
    using a''_defn 
    by simp
  then have "\<forall>n. (a' n) ^ 2 = 1 / a'' n"
    using a'_defn less_eq_real_def
    by force
  then have "summable (\<lambda>n. (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2)) n / (a' n) ^ 2)"
    using a''_defn 
    by auto
  have "a' \<longlonglongrightarrow> 0"
  proof -
    {fix \<epsilon> :: real
      assume "\<epsilon>>0"
      then obtain N where N_defn:"\<forall>n\<ge>N. a'' n > 1 / (\<epsilon>^2)"
        using a''_defn eventually_sequentially 
        by meson
      have "(\<epsilon>^2)>0"
        using \<open>\<epsilon>>0\<close>
        by simp
      have "\<forall>n\<ge>N. 0 < a'' n"
        using a''_defn 
        by simp
      then have "\<forall>n\<ge>N. 1 / a'' n < (\<epsilon>^2)"
        using \<open>(\<epsilon>^2)>0\<close> N_defn divide_less_eq divide_divide_eq_left 
          divide_divide_eq_right divide_less_eq_1_pos division_ring_divide_zero
        by (smt (verit, ccfv_SIG))
      then have "\<forall>n\<ge>N. a' n < \<epsilon>"
        using a'_defn \<open>0<\<epsilon>\<close> less_eq_real_def real_sqrt_less_mono real_sqrt_pow2 real_sqrt_power
        by metis
      then have "\<forall>n\<ge>N. \<parallel>a' n\<parallel> < \<epsilon>"
        using \<open>\<forall>n\<ge>N. a'' n > 0\<close> a'_defn 
        by auto
      then have "\<exists>N. \<forall>n\<ge>N. \<parallel>a' n\<parallel> < \<epsilon>"
        by blast}
    then show ?thesis
      using LIMSEQ_iff 
      by force
  qed
  then obtain a where a_defn:"a = (\<lambda>n. max (a' n) (\<alpha> n))"
    by blast
  then have "\<forall>n. a n > 0"
    using \<open>\<forall>n. a' n > 0\<close> \<open>\<forall>n. \<alpha> n \<ge> 0\<close>
    by (smt (verit))
  then have "\<forall>n. (a n) ^ 2 \<ge> (a' n) ^ 2"
    using \<open>\<forall>n. a' n > 0\<close> \<open>\<forall>n. \<alpha> n \<ge> 0\<close> less_eq_real_def max.bounded_iff power_mono a_defn
    by metis
  then have "\<forall>n. (expectation (\<lambda>x. (Y n x)\<^sup>2)) / (a' n) ^ 2 \<ge> expectation (\<lambda>x. (Y n x)\<^sup>2) / (a n) ^ 2"
    using \<open>\<forall>n. a n > 0\<close> \<open>\<forall>n. a' n > 0\<close> \<open>\<forall>n. 0 \<le> expectation (\<lambda>x. (Y n x)\<^sup>2)\<close> frac_le zero_less_power 
    by blast
  then have "summable (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2) / (a n) ^ 2)"
    using \<open>summable (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2) / (a' n) ^ 2)\<close> divergence_comparison_test 
      divide_nonneg_nonneg zero_le_power2 \<open>\<forall>n. 0 \<le> expectation (\<lambda>x. (Y n x)\<^sup>2)\<close>
    by (metis (no_types, lifting))
  have "a \<longlonglongrightarrow> 0"
    using \<open>a' \<longlonglongrightarrow> 0\<close> \<open>\<alpha> \<longlonglongrightarrow> 0\<close> a_defn LIMSEQ_max
    by presburger
  have Ta:"\<forall>n x. \<bar>T n x\<bar> \<le> max (a n) ((1 + \<beta> n) * \<bar>X n x\<bar> - \<gamma> n)"
    using T a_defn
    by (smt (verit))
  let ?Z = "\<lambda>n x. sgn (T n x) * Y n x"
  have Zrv:"\<forall>n. ?Z n \<in> measurable (?F n) borel"
  proof -
    { fix nn :: nat
      have "\<And>f n. (\<lambda>r. ereal (f r)) \<notin> borel_measurable borel \<or> (\<lambda>a. f (T n a)) 
          \<in> borel_measurable (?F n)"
        using borel_measurable_erealD TadX
        by blast
      then have "(\<lambda>a. sgn (T nn a) * Y nn a) \<in> borel_measurable (?F nn)"
        using YadX borel_measurable_ereal borel_measurable_inner borel_measurable_sgn inner_real_def
        by (metis (no_types))}
    then show ?thesis
      by meson
  qed
  then have ZMrv:"\<forall>n. ?Z n \<in> measurable M borel"
    using SAF measurable_from_subalg 
    by blast
  then have Z2Mrv:"\<forall>n. (\<lambda>x. (?Z n x)^2) \<in> measurable M borel"
    using borel_measurable_power 
    by blast
  have YMrv:"\<forall>n. Y n \<in> borel_measurable M"
    using SAF YadX measurable_from_subalg
    by blast
  then have Y2Mrv:"\<forall>n. (\<lambda>x. (Y n x)^2) \<in> measurable M borel"
    using borel_measurable_power 
    by blast
  have sTrv:"\<forall>n. (\<lambda>x. sgn (T n x)) \<in> borel_measurable (?F n)"
    using TadX borel_measurable_sgn measurable_compose 
    by blast
  then have sTMrv:"\<forall>n. (\<lambda>x. sgn (T n x)) \<in> borel_measurable M"
    using SAF measurable_from_subalg 
    by blast
  have "\<forall>x. \<forall>n. norm (?Z n x) \<le> norm (Y n x)"
    using abs_le_1_red 
    by auto
  have TposZ:"\<forall>x n. T n x > 0 \<longrightarrow> norm (?Z n x) = norm (Y n x)"
    by simp
  have TposZ2:"\<forall>x n. T n x > 0 \<longrightarrow> ?Z n x = Y n x"
    by simp
  have Zpint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x))"
  proof -
    {fix I :: "nat list"
      assume "length I > 0"
      then have YI:"integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. Y (I!i) x))"
        using Ypint
        by blast
      then have YB:"(\<lambda>x. (\<Prod>i\<in>{0..<length I}. Y (I!i) x)) \<in> borel_measurable M"
        by blast
      have sITmes:"(\<lambda>x. (\<Prod>i\<in>{0..<length I}. sgn (T (I!i) x))) \<in> borel_measurable M"
        using \<open>length I > 0\<close> sTMrv borel_measurable_list_prod [where ?f="\<lambda>n x. sgn (T n x)" 
            and ?M="M" and ?I="I"]
        by presburger
      have "\<forall>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x) =
        (\<Prod>i\<in>{0..<length I}. sgn (T (I!i) x)) * (\<Prod>i\<in>{0..<length I}. Y (I!i) x)"
        by (simp add: prod.distrib)
      then have ZImes:"(\<lambda>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x)) \<in> borel_measurable M"
        using sITmes YB borel_measurable_times
        by simp
      then have "\<forall>x. \<forall>i\<in>{0..<length I}. norm (?Z (I!i) x) \<le> norm (Y (I!i) x)"
        using \<open>length I > 0\<close> \<open>\<forall>x. \<forall>n. norm (?Z n x) \<le> norm (Y n x)\<close> 
        by fast
      then have "\<forall>x. (\<Prod>i\<in>{0..<length I}. norm (?Z (I!i) x)) 
        \<le> (\<Prod>i\<in>{0..<length I}. norm (Y (I!i) x))"
        by (meson norm_ge_zero prod_mono)
      then have "\<forall>x. norm (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x) \<le> norm (\<Prod>i\<in>{0..<length I}. Y (I!i) x)"
        using prod_norm
        by (metis (mono_tags, lifting) prod.cong)
      then have "AE x in M. norm (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x) 
        \<le> norm (\<Prod>i\<in>{0..<length I}. Y (I!i) x)"
        by blast
      then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x))"
        using YI ZImes Bochner_Integration.integrable_bound [where ?M="M" 
            and ?f="\<lambda>x. \<Prod>i\<in>{0..<length I}. Y (I!i) x" and ?g="\<lambda>x. \<Prod>i\<in>{0..<length I}. ?Z (I!i) x"]
        by blast}
    then show ?thesis
      by presburger
  qed
  then have Zint:"\<forall>n. integrable M (?Z n)"
    using integrable_mults(1) [where ?f="?Z"]
    by argo
  then have Z2int:"\<forall>n. integrable M (\<lambda>x. (?Z n x)^2)"
    using Zpint integrable_mults(3) [where ?f="?Z"]
    by argo
  have SFAF:"\<forall>n. sigma_finite_subalgebra M (?F n)"
    unfolding sigma_finite_subalgebra_def 
    using SAF prob_space_axioms prob_space_imp_subprob_space prob_space_restr_to_subalg 
      subprob_space_imp_sigma_finite integrable_iff_bounded
    by blast
  have "\<forall>n. expectation (Y n) = 0"
    using Yexp Yint SFAF sigma_finite_subalgebra.real_cond_exp_int(2) integral_eq_zero_AE 
    by metis
  have Zexp:"\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x 
    = sgn (T n x) * real_cond_exp M (?F n) (Y n) x"
    using SFAF sTrv YMrv Zint sigma_finite_subalgebra.real_cond_exp_mult 
    by blast
  then have "\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x = sgn (T n x) * 0"
  proof -
    {fix n :: nat
      have "AE x in M. real_cond_exp M (?F n) (?Z n) x 
        = sgn (T n x) * real_cond_exp M (?F n) (Y n) x"
        using Zexp 
        by blast
      then have "AE x in M. real_cond_exp M (?F n) (?Z n) x = sgn (T n x) * 0"
        using Yexp
        by force}
    then show ?thesis
      by blast
  qed
  then have "\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x = 0"
    by simp
  then have "expectation (?Z 0) = 0"
    using sigma_finite_subalgebra.real_cond_exp_int(2) SFAF integral_eq_zero_AE Zint
    by metis
  then have "\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z (Suc n)) x = 0"
  proof -
    have "filtration (space M) ?F"
      using Xmes filtration_sequence_filtration(1)
      by blast
    then have "\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (?F n) (?Z k) x = 0"
      using Zint \<open>\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x = 0\<close> 
        real_cond_exp_Suc_r_imp_AE_geq_tst SFAF
      by meson
    then have "\<forall>n. Suc n \<ge> n"
      by linarith
    then show ?thesis
      using \<open>\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (?F n) (?Z k) x = 0\<close>
      by blast
  qed
  have "\<forall>n x. abs (?Z n x) \<le> abs (Y n x)"
    using abs_le_1_red
    by simp
  then have 0:"\<forall>n x. (?Z n x)^2 \<le> (Y n x)^2"
    using abs_le_square_iff 
    by blast
  {fix n :: nat
  have "(\<And>x. x \<in> space M \<Longrightarrow> (\<lambda>x. (?Z n x)^2) x \<ge> 0 \<and> (\<lambda>x. (Y n x)^2) x \<ge> 0)"
    by auto
  then have 1:"expectation (\<lambda>x. (?Z n x)^2) \<ge> 0 \<and> expectation (\<lambda>x. (Y n x)^2) \<ge> 0"
    using Z2int Y2int Bochner_Integration.integral_nonneg
    by simp
  have "(\<And>x. x \<in> space M \<Longrightarrow> (\<lambda>x. (?Z n x)^2) x \<le> (\<lambda>x. (Y n x)^2) x)"
    using 0 
    by blast
  then have "expectation (\<lambda>x. (?Z n x)^2) \<le> expectation (\<lambda>x. (Y n x)^2)"
      and "expectation (\<lambda>x. (?Z n x)^2) \<ge> 0 \<and> expectation (\<lambda>x. (Y n x)^2) \<ge> 0"
    using integral_mono Z2int Y2int 1
    by blast+}
  then have "\<forall>n. expectation (\<lambda>x. (?Z n x)^2) \<le> expectation (\<lambda>x. (Y n x)^2)"
    and "\<forall>n. expectation (\<lambda>x. (?Z n x)^2) \<ge> 0 \<and> expectation (\<lambda>x. (Y n x)^2) \<ge> 0"
    by blast+
  then have "summable (\<lambda>n. expectation (\<lambda>x. (?Z n x)^2))"
    using Y2sum divergence_comparison_test
    by (metis (no_types, lifting))
  have "\<forall>n. subalgebra (?F n) (filtration_sequence n M ?Z borel)"
    using advar_subalg
    by (smt (verit, ccfv_threshold) Xmes ZMrv Zrv filtration_sequence_filtration(1))
  {fix n :: nat
    have "subalgebra M (filtration_sequence n M ?Z borel)"
      by (simp add: ZMrv filtration_sequence_filtration(2))
    then have "sigma_finite_subalgebra M (filtration_sequence n M ?Z borel)"
      unfolding sigma_finite_subalgebra_def 
      using prob_space_axioms prob_space_imp_subprob_space prob_space_restr_to_subalg 
        subprob_space_imp_sigma_finite integrable_iff_bounded
      by blast
    then have "AE x in M. real_cond_exp M
                  (filtration_sequence n M
                    (\<lambda>n x. sgn (T n x) * Y n x) borel)
                  (real_cond_exp M (filtration_sequence n M X borel)
                    (\<lambda>x. sgn (T (Suc n) x) * Y (Suc n) x))
                  x =
                 real_cond_exp M
                  (filtration_sequence n M
                    (\<lambda>n x. sgn (T n x) * Y n x) borel)
                  (\<lambda>x. sgn (T (Suc n) x) * Y (Suc n) x) x"
      using sigma_finite_subalgebra.real_cond_exp_nested_subalg [where ?M="M" 
          and ?F="filtration_sequence n M ?Z borel" and ?G="?F n" and ?f="?Z (Suc n)"]
        \<open>\<forall>n. subalgebra (?F n) (filtration_sequence n M ?Z borel)\<close> SAF Zint 
      by presburger
    then have "AE x in M. real_cond_exp M (filtration_sequence n M ?Z borel) (?Z (Suc n)) x = 0"
      using \<open>\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z (Suc n)) x = 0\<close>
      using SFAF Zint \<open>\<forall>n. subalgebra (filtration_sequence n M X borel) 
        (filtration_sequence n M (\<lambda>n x. sgn (T n x) * Y n x) borel)\<close> 
        \<open>sigma_finite_subalgebra M (filtration_sequence n M (\<lambda>n x. sgn (T n x) * Y n x) borel)\<close> 
        prob_space.real_cond_exp_subalg_0 prob_space_axioms sigma_finite_subalgebra.subalg 
      by blast}
  then have "\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M ?Z borel) (?Z (Suc n)) x = 0"
    by blast
  then have "AE x in M. summable (\<lambda>n. ?Z n x)"
    using Zpint \<open>summable (\<lambda>n. expectation (\<lambda>x. (?Z n x)^2))\<close> \<open>expectation (?Z 0) = 0\<close>
      rv_convergence_crit [where ?X="?Z"]
    by presburger
  have "AE x in M. (eventually (\<lambda>n. norm (Y n x) \<le> a n) sequentially)"
  proof -
    {fix n :: nat
      have "integrable M (\<lambda>x. \<bar>Y n x\<bar>)"
        using Yint
        by simp
      then have "(\<lambda>x. \<bar>Y n x\<bar>) \<in> borel_measurable M"
        by fast
      then have "{x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M"
        by force
      then have "emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
        using prob_space emeasure_real ennreal_less_top infinity_ennreal_def
        by metis
      have "prob {x \<in> space M. a n \<le> \<bar>Y n x - expectation (Y n)\<bar>} 
        \<le> expectation (\<lambda>x. (Y n x - expectation (Y n))\<^sup>2) / (a n)\<^sup>2"
        using Chebyshev_inequality [where ?f="Y n" and ?a="a n"] Y2int YMrv \<open>\<forall>n. 0 < a n\<close> 
        by blast
      then have "prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
        using \<open>\<forall>n. expectation (Y n) = 0\<close> \<open>{x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M\<close>
          \<open>emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>\<close>
        by auto}
    then have "\<And>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
      by fast
    then have "summable (\<lambda>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>})"
    proof -
      have "\<And>n. norm (prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}) = prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}"
        by fastforce
      then show ?thesis
        using \<open>summable (\<lambda>n. expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2)\<close>
          \<open>\<And>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>\<close>
          summable_comparison_test
        by (metis (mono_tags, lifting))
    qed
    then have "AE x in M. eventually (\<lambda>n. x \<in> space M - {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}) sequentially"
      using \<open>\<And>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>\<close> borel_cantelli_AE1 
        [where ?A="\<lambda>n. {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}" and ?M="M"]
      by presburger
    then have "AE x in M. eventually (\<lambda>n. x \<in> {x \<in> space M. \<not>(a n \<le> \<bar>Y n x\<bar>)}) sequentially"
      by force
    then have "AE x in M. eventually (\<lambda>n. x \<in> {x \<in> space M. a n > \<bar>Y n x\<bar>}) sequentially"
    proof -
      have "\<And>n x. (a n > \<bar>Y n x\<bar>) = (\<not>(a n \<le> \<bar>Y n x\<bar>))"
        by argo
      then show ?thesis
        using \<open>AE x in M. eventually (\<lambda>n. x \<in> {x \<in> space M. \<not>(a n \<le> \<bar>Y n x\<bar>)}) sequentially\<close>
        by presburger
    qed
    then have "AE x in M. eventually (\<lambda>n. a n > \<bar>Y n x\<bar>) sequentially"
      by fastforce
    then have "AE x in M. eventually (\<lambda>n. \<bar>Y n x\<bar> \<le> a n) sequentially"
      using eventually_mono
      by fastforce
    then have "AE x in M. eventually (\<lambda>n. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar>) sequentially"
      using \<open>\<forall>n x. \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar>\<close> \<open>AE x in M. eventually (\<lambda>n. a n > \<bar>Y n x\<bar>) sequentially\<close>
      by fastforce
    then show ?thesis
    proof -
      {fix n :: nat
        have "\<forall>x. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar> \<longrightarrow> a n \<ge> \<bar>?Z n x\<bar>"
          by linarith}
      then have "AE x in M. \<forall>n. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar> \<longrightarrow> a n \<ge> \<bar>?Z n x\<bar>"
        by blast
      then show ?thesis
        using \<open>AE x in M. eventually (\<lambda>n. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar>) sequentially\<close>
          eventually_mono [where ?F="sequentially"]
        by force
    qed
  qed
  then have "\<forall>x n. norm (Y n x) \<le> a n \<and> (norm (T n x) \<le> a n) \<longrightarrow> norm (X (Suc n) x) \<le> 2 * a n"
    using Xsucdep 
    by auto
  have "\<forall>x n. norm (Y n x) \<le> a n \<and> norm (T n x) > a n 
    \<longrightarrow> norm (?Z n x) < norm (T n x) \<and> norm (?Z n x) = norm (Y n x)"
    using abs_mult_sgn linordered_idom_class.abs_sgn mult.commute mult.left_commute 
      mult_less_cancel_right mult_nonpos_nonpos mult_pos_neg2 norm_ge_zero norm_mult real_norm_mult 
      sgn_greater sgn_mult_abs
    by (smt (verit))
  then have "\<forall>x n. norm (Y n x) \<le> a n \<and> norm (T n x) > a n 
    \<longrightarrow> norm (X (Suc n) x) = norm (T n x) + ?Z n x"
    using TposZ2 mult_nonpos_nonpos mult_pos_neg2 real_norm_def sgn_less Xsucdep
    by (smt (verit, best))
  {fix x :: 'a and n :: nat
    assume ass1:"norm (Y n x) \<le> a n" 
    have "norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)"
    proof (cases "norm (T n x) \<le> a n")
      case True
      then show ?thesis
        using \<open>\<forall>x n. norm (Y n x) \<le> a n \<and> (norm (T n x) \<le> a n) \<longrightarrow> norm (X (Suc n) x) \<le> 2 * a n\<close> 
          ass1
        by fastforce
    next
      case False
      then show ?thesis
        using \<open>\<forall>x n. norm (Y n x) \<le> a n \<and> norm (T n x) > a n 
          \<longrightarrow> norm (X (Suc n) x) = norm (T n x) + ?Z n x\<close> ass1
        by fastforce
    qed}
  then have "\<forall>x n. norm (Y n x) \<le> a n 
    \<longrightarrow> norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)"
    by presburger
  {fix x :: 'a and n :: nat
    assume "norm (Y n x) \<le> a n"
    then have "?Z n x \<le> a n" 
      using \<open>\<forall>n x. \<bar>sgn (T n x) * Y n x\<bar> \<le> \<bar>Y n x\<bar>\<close> real_norm_def
      by (smt (verit, best))
    then have "norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)"
      using \<open>\<forall>x n. norm (Y n x) \<le> a n 
        \<longrightarrow> norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)\<close>
        \<open>norm (Y n x) \<le> a n\<close>
      by presburger
    then have "norm (T n x) \<le> max (a n) ((1 + \<beta> n) * \<bar>X n x\<bar> - \<gamma> n)"
      using Ta real_norm_def 
      by presburger
    then have "norm (X (Suc n) x) \<le> max (2 * a n) ((1 + \<beta> n) * \<bar>X n x\<bar> + ?Z n x - \<gamma> n)"
      using \<open>norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)\<close> \<open>?Z n x \<le> a n\<close>
      by argo}
  then have "\<forall>x n. norm (Y n x) \<le> a n 
    \<longrightarrow> norm (X (Suc n) x) \<le> max (2 * a n) ((1 + \<beta> n) * \<bar>X n x\<bar> + ?Z n x - \<gamma> n)"
    by presburger
  then have "\<forall>x n. norm (Y n x) \<le> a n 
    \<longrightarrow> \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n)"
    by simp
  then have "AE x in M. 
    eventually (\<lambda>n. \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n)) 
  sequentially"
    using eventually_mono [where ?F="sequentially"] 
      \<open>AE x in M. eventually (\<lambda>n. norm (Y n x) \<le> a n) sequentially\<close>
    by force
  then have "AE x in M. 
    \<exists>N. \<forall>n\<ge>N. \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n)"
    using eventually_sequentially
    by fastforce
  then have "AE x in M. 
    \<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n)"
    using eventually_mono
    by (smt (verit, ccfv_threshold) nat_less_le)
  then have "AE x in M. summable (\<lambda>n. ?Z n x) \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
    \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n))"
    using \<open>AE x in M. summable (\<lambda>n. ?Z n x)\<close> 
    by fast
  {fix x :: 'a
    assume "summable (\<lambda>n. ?Z n x) \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
      \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + sgn (T n x) * Y n x - \<gamma> n))"
    have "\<forall>n. norm (X n x) \<ge> 0"
      by simp
    have "\<forall>n. 2 * a n \<ge> 0"
      using \<open>\<forall>n. 0 < a n\<close>
      by (smt (verit))
    have "(\<lambda>n. 2 * a n) \<longlonglongrightarrow> 0"
      using \<open>(\<lambda>n. a n) \<longlonglongrightarrow> 0\<close>
      by auto
    then have "(\<lambda>n. \<parallel>X n x\<parallel>) \<longlonglongrightarrow> 0"
      using assms(2,3,5,6) \<open>\<forall>n. 2 * a n \<ge> 0\<close> \<open>\<forall>n. norm (X n x) \<ge> 0\<close>
        \<open>summable (\<lambda>n. ?Z n x) \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
          \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + sgn (T n x) * Y n x - \<gamma> n))\<close>
        prep_for_Dvoretzky [where ?a="\<lambda>n. 2 * a n" and ?b="\<beta>" and ?c="\<gamma>" 
          and \<xi>="\<lambda>n. norm (X n x)" and \<delta>="\<lambda>n. ?Z n x"]
      by presburger}
  then have "(\<And>x. summable (\<lambda>n. ?Z n x) \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
      \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n))
      \<Longrightarrow> (\<lambda>n. \<parallel>X n x\<parallel>) \<longlonglongrightarrow> 0)"
    by blast
  then have "AE x in M. (\<lambda>n. \<parallel>X n x\<parallel>) \<longlonglongrightarrow> 0"
    using \<open>AE x in M. summable (\<lambda>n. ?Z n x) 
      \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n))\<close>
      eventually_mono
    by auto
  then show ?thesis
    using tendsto_rabs_zero_cancel
    by fastforce
qed

lemma (in finite_measure) bounded_integrable_real:
  fixes X :: "'a \<Rightarrow> real"
  assumes "X \<in> borel_measurable M" "bounded (range X)"
  shows "integrable M X"
proof -
  have "\<exists>C. \<forall>x. norm (X x) \<le> C"
    using assms bounded_iff rangeI
    by metis
  then show ?thesis
    using integrable_const_bound assms(1) 
    by blast
qed

lemma bounded_mult_real:
  fixes X Y :: "'a \<Rightarrow> real"
  assumes "bounded (range X)" "bounded (range Y)"
  shows "bounded (range (\<lambda>x. X x * Y x))"
proof -
  obtain C C' :: real where "(\<forall>x. abs (X x) \<le> C) \<and> (\<forall>x. abs (Y x) \<le> C')"
    using assms bounded_real rangeI 
    by metis+
  then have "\<forall>x. abs ((\<lambda>x. X x * Y x) x) \<le> (C * C')"
    using abs_ge_zero abs_mult dual_order.trans mult_mono
    by (metis (mono_tags, opaque_lifting))
  then show ?thesis
    using bounded_real rangeI
    by auto
qed

lemma (in finite_measure) seq_bounded_integrable_real:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes "\<forall>n. bounded (range (X n))"
    "\<forall>n. (X n) \<in> borel_measurable M"
  shows "\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (I!i) x))"
proof -
  have "\<forall>n. integrable M (X n)"
    using bounded_integrable_real assms
    by blast
  {fix I :: "nat list"
    assume "length I > 0"
    then obtain y ys where I_defn:"I = rev (y#(rev ys))"
      using list.exhaust length_greater_0_conv rev_swap length_rev
      by metis
    have "bounded (range (\<lambda>x. (\<Prod>i\<in>{0..<length (rev (y#(rev ys)))}. X (rev (y#(rev ys))!i) x)))
      \<and> (\<lambda>x. (\<Prod>i\<in>{0..<length (rev (y#(rev ys)))}. X (rev (y#(rev ys))!i) x)) \<in> borel_measurable M"
    proof (induction ys)
      case Nil
      then show ?case 
        using assms 
        by simp
    next
      case (Cons a as)
      have 0:"bounded (range (\<lambda>x. X a x)) \<and> X a \<in> borel_measurable M"
        using assms
        by auto
      have 1:"rev (y#(rev (a#as))) = a#(rev (y#(rev as)))"
        by auto
      have 2:"length (rev (y#(rev as)))>0" and 22:"length (a#(rev (y#(rev as))))>0"
        by blast+
      then have "\<forall>x. (\<Prod>i\<in>{0..<length (rev (y#(rev (a#as))))}. X ((rev (y#(rev (a#as))))!i) x)
                  = (\<Prod>i\<in>{0..<length (a#(rev (y#(rev as))))}. X ((a#(rev (y#(rev as))))!i) x)"
        using 1
        by presburger
      then have 3:"\<forall>x. (\<Prod>i\<in>{0..<length (rev (y#(rev (a#as))))}. X ((rev (y#(rev (a#as))))!i) x)
                  = (\<Prod>i\<in>{0..length (a#(rev (y#(rev as))))-1}. X ((a#(rev (y#(rev as))))!i) x)"
        using 22
        by (metis atLeastLessThanSuc_atLeastAtMost diff_Suc_1 less_imp_Suc_add)
      {fix x :: 'a
      have "(\<Prod>i = 0..length (a # rev (y # rev as)) - 1. X ((a # rev (y # rev as)) ! i) x) =
            prod ((!) (map (\<lambda>i. X i x) (a # rev (y # rev as))))
              {0..length (map (\<lambda>i. X i x) (a # rev (y # rev as))) - 1}"
        using 3 prod_real_list [where ?A="a#(rev (y#(rev as)))" and ?f="\<lambda>i. X i x"]
        by blast
      then have "(\<Prod>i = 0..length (a # rev (y # rev as)) - 1. X ((a # rev (y # rev as)) ! i) x) =
            prod ((!) (map (\<lambda>i. X i x) (a # rev (y # rev as))))
              {0..length (map (\<lambda>i. X i x) (rev (y # rev as)))}"
        by simp
      then have "(\<Prod>i = 0..length (a # rev (y # rev as)) - 1. X ((a # rev (y # rev as)) ! i) x) =
            X a x * prod ((!) (map (\<lambda>i. X i x) (rev (y # rev as))))
              {0..length (map (\<lambda>i. X i x) (rev (y # rev as)))-1}"
        using 2 prod_mult_Cons
        by (metis (no_types, lifting) length_greater_0_conv list.simps(9) map_is_Nil_conv)
      then have "(\<Prod>i = 0..length (a#rev (y#rev as))-1. X ((a#rev (y#rev as))!i) x) =
            X a x * (\<Prod>i = 0..length (rev (y#rev as))-1. X ((rev (y#rev as))!i) x)"
        using 2 prod_real_list
        by (metis (mono_tags, lifting) prod.cong)
      then have "(\<Prod>i = 0..length (a#rev (y#rev as))-1. X ((a#rev (y#rev as))!i) x) =
            X a x * (\<Prod>i = 0..<length (rev (y#rev as)). X ((rev (y#rev as))!i) x)"
        using atLeastLessThanSuc_atLeastAtMost diff_Suc_1 less_imp_Suc_add 2
        by metis}
    then have "\<forall>x. (\<Prod>i\<in>{0..<length (rev (y#(rev (a#as))))}. X ((rev (y#(rev (a#as))))!i) x)
          = X a x * (\<Prod>i\<in>{0..<length (rev (y#rev as))}. X ((rev (y#(rev as)))!i) x)"
      using 3 
      by presburger
    then have 4:"(\<lambda>x. (\<Prod>i\<in>{0..<length (rev (y#(rev (a#as))))}. X ((rev (y#(rev (a#as))))!i) x))
          = (\<lambda>x. (\<lambda>z. X a z) x * (\<lambda>z. (\<Prod>i\<in>{0..<length (rev (y#rev as))}. 
              X ((rev (y#(rev as)))!i) z)) x)"
      by blast
    then have 5:"bounded (range (\<lambda>x. (\<Prod>i\<in>{0..<length (rev (y#(rev (a#as))))}. 
              X ((rev (y#(rev (a#as))))!i) x)))"
      using 0 Cons bounded_mult_real [where ?X="X a" 
          and ?Y="\<lambda>x. (\<Prod>i\<in>{0..<length (rev (y#rev as))}. X ((rev (y#(rev as)))!i) x)"]
      by presburger
    then have "(\<lambda>x. (\<Prod>i\<in>{0..<length (rev (y#(rev (a#as))))}. 
              X ((rev (y#(rev (a#as))))!i) x)) \<in> borel_measurable M"
      using 0 4 Cons borel_measurable_times
      by auto
    then show ?case
      using 5
      by blast
  qed
  then have "bounded (range (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (I!i) x)))
      \<and> (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (I!i) x)) \<in> borel_measurable M"
    using I_defn
    by blast}
  then have "\<forall>I. length I > 0 \<longrightarrow> bounded (range (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (I!i) x))) 
      \<and> (\<lambda>x. (\<Prod>i\<in>{0..<length I}. X (I!i) x)) \<in> borel_measurable M"
    by blast
  then show ?thesis
    using bounded_integrable_real
    by blast
qed

lemma (in prob_space) AE_exists:
  assumes "AE x in M. P x"
  shows "\<exists>x\<in>space M. P x"
  using assms AE_contr 
  by fastforce

lemma AE_seq:
  fixes P :: "nat \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<forall>n. AE x in M. P n x"
  shows "AE x in M. \<forall>n. P n x"
proof -
  have "\<forall>n. \<exists>N. {x\<in>space M. \<not>P n x} \<subseteq> N \<and> emeasure M N = 0 \<and> N \<in> sets M"
    using assms AE_E
    by metis
  then obtain N :: "nat \<Rightarrow> 'a set" where 
    "\<forall>n. {x\<in>space M. \<not>P n x} \<subseteq> N n \<and> emeasure M (N n) = 0 \<and> N n \<in> sets M"
    by metis
  then have N_defn:"\<forall>n. {x\<in>space M. \<not>P n x} \<subseteq> N n \<and> emeasure M (N n) = 0 \<and> N n \<in> sets M"
    by blast
  then obtain N' where N'_defn:"N' = (\<Union>n. N n)"
    by presburger
  then have 1:"emeasure M N' = 0"
    using N_defn
    by (simp add: emeasure_UN_eq_0 image_subset_iff)
  then have 2:"N' \<in> sets M"
    using N_defn N'_defn
    by (simp add: countable_Un_Int(1))
  then have "\<forall>n. {x\<in>space M. \<not>P n x} \<subseteq> N'"
    using N_defn N'_defn
    by blast
  then have "{x\<in>space M. \<not>(\<forall>n. P n x)} \<subseteq> N'"
    by auto
  then have "{x\<in>space M. \<not>(\<forall>n. P n x)} \<subseteq> N' \<and> emeasure M N' = 0 \<and> N' \<in> sets M"
    using 1 2 
    by blast
  then show ?thesis
    using AE_I
    by metis
qed

lemma (in prob_space) AE_prob:
  assumes "AE x in M. P x"
  shows "\<exists>U\<in>sets M. prob U = 1 \<and> (\<forall>x\<in>U. P x) \<and> (AE x in M. x\<in>U)"
  using assms AE_E_prob mem_Collect_eq subset_iff AE_prob_1
  by (smt (verit, ccfv_SIG))

subsection\<open>Extension of Dvoretzky's stochastic approximation theorem where we replace
sequences with random variables\<close>
theorem (in prob_space) Dvoretzky_stochastic_approximation_extension:
  fixes X T Y \<alpha> \<beta> \<gamma> :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes \<alpha>nn:"\<forall>n x. \<alpha> n x \<ge> 0"
    and \<beta>nn:"\<forall>n x. \<beta> n x \<ge> 0" 
    and \<gamma>nn:"\<forall>n x. \<gamma> n x \<ge> 0"
    and \<alpha>att:"\<forall>U\<in>sets M. prob U = 1 \<longrightarrow> (\<exists>x\<in>U. \<forall>n. \<alpha> n x = Sup (\<alpha> n ` U))"
    and \<alpha>bound:"\<forall>n. bounded (range (\<alpha> n))"
    and \<beta>bound:"\<forall>n. bounded (range (\<beta> n))"
    and \<gamma>bound:"\<forall>n. bounded (range (\<gamma> n))"
    and \<alpha>tt0:"AE x in M. (\<lambda>n. \<alpha> n x) \<longlonglongrightarrow> 0" 
    and \<beta>sum:"AE x in M. summable (\<lambda>n. \<beta> n x)"
    and \<gamma>div:"AE x in M. \<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. \<gamma> i x) > \<epsilon>"
    and TadX:"\<forall>n. T n \<in> borel_measurable (filtration_sequence n M X borel)"
    and YadX:"\<forall>n. Y n \<in> borel_measurable (filtration_sequence n M X borel)"
    and \<alpha>adX:"\<forall>n. \<alpha> n \<in> borel_measurable (filtration_sequence n M X borel)"
    and \<beta>adX:"\<forall>n. \<beta> n \<in> borel_measurable (filtration_sequence n M X borel)"
    and \<gamma>adX:"\<forall>n. \<gamma> n \<in> borel_measurable (filtration_sequence n M X borel)"
    and Xmes:"\<forall>n. X n \<in> measurable M borel"
    and Ypint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. Y (I!i) x))"
    and Xsucdep:"\<forall>n. (\<lambda>x. X (Suc n) x) = (\<lambda>x. T n x + Y n x)"
    and Yexp:"\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0"
    and Yexp0:"expectation (Y 0) = 0"
    and Y2sum:"summable (\<lambda>n. expectation (\<lambda>x. (Y n x) ^ 2))"
    and T:"AE x in M. \<forall>n. \<bar>T n x\<bar> \<le> max (\<alpha> n x) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x)"
  shows "AE x in M. (\<lambda>n. X n x) \<longlonglongrightarrow> 0"
proof -
  have Yexp2:"AE x in M. \<forall>n. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0"
    using Yexp AE_seq 
      [where ?M="M" and ?P="\<lambda>n x. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0"]
    by blast
  have \<alpha>mes:"\<forall>n. \<alpha> n \<in> borel_measurable M"
    by (meson Xmes \<alpha>adX filtration_sequence_filtration(2) measurable_from_subalg)
  have \<beta>mes:"\<forall>n. \<beta> n \<in> borel_measurable M"
    by (meson Xmes \<beta>adX filtration_sequence_filtration(2) measurable_from_subalg)
  have \<gamma>mes:"\<forall>n. \<gamma> n \<in> borel_measurable M"
    by (meson Xmes \<gamma>adX filtration_sequence_filtration(2) measurable_from_subalg)
  have \<alpha>pint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. \<alpha> (I!i) x))"
    using seq_bounded_integrable_real \<alpha>mes \<alpha>bound
    by blast
  have \<beta>pint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. \<beta> (I!i) x))"
    using seq_bounded_integrable_real \<beta>mes \<beta>bound
    by blast
  have \<gamma>pint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. \<gamma> (I!i) x))"
    using seq_bounded_integrable_real \<gamma>mes \<gamma>bound
    by blast
  have \<alpha>int:"\<forall>n. integrable M (\<alpha> n)"
    using \<alpha>pint integrable_mults
    by blast
  have AEmost:"AE x in M. (\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. \<gamma> i x) > \<epsilon>) 
    \<and> summable (\<lambda>n. \<beta> n x) 
    \<and> (\<lambda>n. \<alpha> n x) \<longlonglongrightarrow> 0 
    \<and> (\<forall>n. \<bar>T n x\<bar> \<le> max (\<alpha> n x) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x))"
    using \<alpha>tt0 T \<beta>sum \<gamma>div
    by force
  let ?F = "\<lambda>n. filtration_sequence n M X borel"
  have XrvF:"\<forall>n. X n \<in> borel_measurable (?F n)"
    using Xmes filtration_sequence_measurable integrable_mults
    by blast
  have "\<forall>n. T n \<in> borel_measurable M"
    using TadX filtration_sequence_filtration(2) Xmes measurable_from_subalg
    by metis
  then have sTmes:"\<forall>n. (\<lambda>x. sgn (T n x)) \<in> borel_measurable M"
    using borel_measurable_sgn measurable_compose_rev 
    by blast
  then have sTmes_mult:"\<forall>n m. (\<lambda>x. sgn (T n x) * sgn (T m x)) \<in> borel_measurable M"
    using borel_measurable_times
    by blast
  have Yint:"\<forall>n. integrable M (Y n)" 
    using Ypint integrable_mults
    by blast
  have Y2int:"\<forall>n. integrable M (\<lambda>x. (Y n x)^2)"
    using Ypint integrable_mults
    by blast
  have SAF:"\<forall>n. subalgebra M (?F n)"
    using filtration_sequence_filtration(2) Xmes
    by blast
  have "\<And>x. \<forall>n. (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2)) n \<ge> 0"
    by simp
  then obtain a'' :: "nat \<Rightarrow> real" where a''_defn:"(\<forall>\<epsilon>. eventually (\<lambda>n. \<epsilon> < a'' n) sequentially) 
    \<and> (\<forall>n. 0 < a'' n) \<and> summable (\<lambda>n. (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2)) n * a'' n)"
    using Y2sum duboisreymond_test_real_nn
    by meson
  then obtain a' :: "nat \<Rightarrow> real" where a'_defn:"\<And>n. a' n = sqrt (1 / (a'' n))"
    by simp
  then have "(\<forall>n. 0 < a' n)"
    using a''_defn 
    by simp
  then have "\<forall>n. (a' n) ^ 2 = 1 / a'' n"
    using a'_defn less_eq_real_def
    by force
  then have "summable (\<lambda>n. (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2)) n / (a' n) ^ 2)"
    using a''_defn 
    by auto
  have "a' \<longlonglongrightarrow> 0"
  proof -
    {fix \<epsilon> :: real
      assume "\<epsilon>>0"
      then obtain N where N_defn:"\<forall>n\<ge>N. a'' n > 1 / (\<epsilon>^2)"
        using a''_defn eventually_sequentially 
        by meson
      have "(\<epsilon>^2)>0"
        using \<open>\<epsilon>>0\<close>
        by simp
      have "\<forall>n\<ge>N. 0 < a'' n"
        using a''_defn 
        by simp
      then have "\<forall>n\<ge>N. 1 / a'' n < (\<epsilon>^2)"
        using \<open>(\<epsilon>^2)>0\<close> N_defn divide_less_eq divide_divide_eq_left 
          divide_divide_eq_right divide_less_eq_1_pos division_ring_divide_zero
        by (smt (verit, ccfv_SIG))
      then have "\<forall>n\<ge>N. a' n < \<epsilon>"
        using a'_defn \<open>0<\<epsilon>\<close> less_eq_real_def real_sqrt_less_mono real_sqrt_pow2 real_sqrt_power
        by metis
      then have "\<forall>n\<ge>N. \<parallel>a' n\<parallel> < \<epsilon>"
        using \<open>\<forall>n\<ge>N. a'' n > 0\<close> a'_defn 
        by auto
      then have "\<exists>N. \<forall>n\<ge>N. \<parallel>a' n\<parallel> < \<epsilon>"
        by blast}
    then show ?thesis
      using LIMSEQ_iff 
      by force
  qed
  then have "a' \<longlonglongrightarrow> 0"
    by blast
  then have AEall:"AE x in M. (\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. \<gamma> i x) > \<epsilon>) 
    \<and> summable (\<lambda>n. \<beta> n x) 
    \<and> (\<lambda>n. \<alpha> n x) \<longlonglongrightarrow> 0 
    \<and> (\<forall>n. \<bar>T n x\<bar> \<le> max (\<alpha> n x) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x))
    \<and> (\<forall>n. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0)"
    using AEmost Yexp2
    by force
  then obtain U where U_defn:"(\<forall>x\<in>U. (\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. \<gamma> i x) > \<epsilon>) 
    \<and> summable (\<lambda>n. \<beta> n x) 
    \<and> (\<lambda>n. \<alpha> n x) \<longlonglongrightarrow> 0 
    \<and> (\<forall>n. \<bar>T n x\<bar> \<le> max (\<alpha> n x) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x))
    \<and> (\<forall>n. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0))
    \<and> U \<in> events
    \<and> prob U = 1
    \<and> (AE x in M. x\<in>U)"
    using AE_prob [where ?P="\<lambda>x. (\<forall>\<epsilon>. \<exists>N. \<forall>n\<ge>N. (\<Sum>i\<le>n. \<gamma> i x) > \<epsilon>) 
    \<and> summable (\<lambda>n. \<beta> n x) 
    \<and> (\<lambda>n. \<alpha> n x) \<longlonglongrightarrow> 0 
    \<and> (\<forall>n. \<bar>T n x\<bar> \<le> max (\<alpha> n x) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x))
    \<and> (\<forall>n. real_cond_exp M (filtration_sequence n M X borel) (Y n) x = 0)"]
    by blast
  then have "U \<noteq> {} \<and> prob U = 1"
    by fastforce
  then obtain xu where "xu \<in> U \<and> (\<forall>n. \<alpha> n xu = Sup (\<alpha> n ` U))"
    using \<alpha>att U_defn
    by blast
  then have "xu \<in> U"
    by blast
  then have "\<forall>x\<in>U. \<forall>n. \<alpha> n xu \<ge> \<alpha> n x"
    using \<open>xu \<in> U \<and> (\<forall>n. \<alpha> n xu = Sup (\<alpha> n ` U))\<close>
    by (metis \<alpha>bound bounded_has_Sup(1) bounded_subset emptyE imageI image_mono subset_UNIV)
  then have "\<forall>x\<in>U. (\<forall>m. \<bar>T m x\<bar> \<le> max (\<alpha> m xu) ((1 + \<beta> m x) * \<bar>X m x\<bar> - \<gamma> m x))"
  proof -
    {fix x :: 'a
      assume "x\<in>U"
      {fix m :: nat
        have 0:"\<bar>T m x\<bar> \<le> max (\<alpha> m x) ((1 + \<beta> m x) * \<bar>X m x\<bar> - \<gamma> m x)"
          using U_defn \<open>x\<in>U\<close>
          by blast
        have "\<alpha> m xu \<ge> \<alpha> m x"
          using \<open>\<forall>x\<in>U. \<forall>n. \<alpha> n xu \<ge> \<alpha> n x\<close> \<open>x\<in>U\<close>
          by blast
        then have "max (\<alpha> m xu) ((1 + \<beta> m x) * \<bar>X m x\<bar> - \<gamma> m x) 
          \<ge> max (\<alpha> m x) ((1 + \<beta> m x) * \<bar>X m x\<bar> - \<gamma> m x)"
          by linarith
        then have "\<bar>T m x\<bar> \<le> max (\<alpha> m xu) ((1 + \<beta> m x) * \<bar>X m x\<bar> - \<gamma> m x)"
          using 0
          by linarith}}
    then show ?thesis
      by blast
  qed
  then have xu_defn:"(\<lambda>n. \<alpha> n xu) \<longlonglongrightarrow> 0
      \<and> (\<forall>x\<in>U. (\<forall>m. \<bar>T m x\<bar> \<le> max (\<alpha> m xu) ((1 + \<beta> m x) * \<bar>X m x\<bar> - \<gamma> m x)))
      \<and> xu\<in>U
      \<and> (\<forall>x\<in>U. \<forall>n. \<alpha> n xu \<ge> \<alpha> n x)"
    using U_defn \<open>xu \<in> U\<close> \<open>\<forall>x\<in>U. \<forall>n. \<alpha> n xu \<ge> \<alpha> n x\<close>
    by blast
  have a'mes:"\<forall>n. (\<lambda>x. a' n) \<in> borel_measurable M"
    by simp
  obtain a where a_defn:"a = (\<lambda>n. max (a' n) (\<alpha> n xu))"
    by fast
  then have "\<forall>n. a n > 0"
    using \<open>\<forall>n. a' n > 0\<close> \<open>\<forall>n x. \<alpha> n x \<ge> 0\<close> a_defn
    by (smt (verit))
  then have "\<forall>n. (a n) ^ 2 \<ge> (a' n) ^ 2"
    using \<open>\<forall>n. a' n > 0\<close> \<open>\<forall>n x. \<alpha> n x \<ge> 0\<close> less_eq_real_def max.bounded_iff power_mono a_defn
    by metis
  then have "\<forall>n. (expectation (\<lambda>x. (Y n x)\<^sup>2)) / (a' n) ^ 2 \<ge> expectation (\<lambda>x. (Y n x)\<^sup>2) / (a n) ^ 2"
    using \<open>\<forall>n. a n > 0\<close> \<open>\<forall>n. a' n > 0\<close> \<open>\<forall>n. 0 \<le> expectation (\<lambda>x. (Y n x)\<^sup>2)\<close> frac_le zero_less_power 
    by blast
  then have "\<forall>x. summable (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2) / (a n) ^ 2)"
    using \<open>summable (\<lambda>n. expectation (\<lambda>x. (Y n x)\<^sup>2) / (a' n) ^ 2)\<close> divergence_comparison_test 
      divide_nonneg_nonneg zero_le_power2 \<open>\<forall>n. 0 \<le> expectation (\<lambda>x. (Y n x)\<^sup>2)\<close>
    by (metis (no_types, lifting))
  have "(\<lambda>n. a n) \<longlonglongrightarrow> 0"
    using \<open>a' \<longlonglongrightarrow> 0\<close> a_defn LIMSEQ_max \<alpha>tt0 xu_defn
    by blast
  have "\<forall>x\<in>U. \<forall>n. \<bar>T n x\<bar> \<le> max (\<alpha> n x) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x) 
    \<longrightarrow> \<bar>T n x\<bar> \<le> max (a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x)"
    using a_defn xu_defn max.assoc max.coboundedI2 T
    by (metis (mono_tags, lifting))
  then have Ta:"\<forall>x\<in>U. \<forall>n. \<bar>T n x\<bar> \<le> max (a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x)"
    using U_defn
    by fast
  let ?Z = "\<lambda>n x. sgn (T n x) * Y n x"
  have Zrv:"\<forall>n. ?Z n \<in> measurable (?F n) borel"
  proof -
    { fix nn :: nat
      have "\<And>f n. (\<lambda>r. ereal (f r)) \<notin> borel_measurable borel \<or> (\<lambda>a. f (T n a)) 
          \<in> borel_measurable (?F n)"
        using borel_measurable_erealD TadX
        by blast
      then have "(\<lambda>a. sgn (T nn a) * Y nn a) \<in> borel_measurable (?F nn)"
        using YadX borel_measurable_ereal borel_measurable_inner borel_measurable_sgn inner_real_def
        by (metis (no_types))}
    then show ?thesis
      by meson
  qed
  then have ZMrv:"\<forall>n. ?Z n \<in> measurable M borel"
    using SAF measurable_from_subalg 
    by blast
  then have Z2Mrv:"\<forall>n. (\<lambda>x. (?Z n x)^2) \<in> measurable M borel"
    using borel_measurable_power 
    by blast
  have YMrv:"\<forall>n. Y n \<in> borel_measurable M"
    using SAF YadX measurable_from_subalg
    by blast
  then have Y2Mrv:"\<forall>n. (\<lambda>x. (Y n x)^2) \<in> measurable M borel"
    using borel_measurable_power 
    by blast
  have sTrv:"\<forall>n. (\<lambda>x. sgn (T n x)) \<in> borel_measurable (?F n)"
    using TadX borel_measurable_sgn measurable_compose 
    by blast
  then have sTMrv:"\<forall>n. (\<lambda>x. sgn (T n x)) \<in> borel_measurable M"
    using SAF measurable_from_subalg 
    by blast
  have "\<forall>x. \<forall>n. norm (?Z n x) \<le> norm (Y n x)"
    using abs_le_1_red 
    by auto
  have TposZ:"\<forall>x n. T n x > 0 \<longrightarrow> norm (?Z n x) = norm (Y n x)"
    by simp
  have TposZ2:"\<forall>x n. T n x > 0 \<longrightarrow> ?Z n x = Y n x"
    by simp
  have Zpint:"\<forall>I. length I > 0 \<longrightarrow> integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x))"
  proof -
    {fix I :: "nat list"
      assume "length I > 0"
      then have YI:"integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. Y (I!i) x))"
        using Ypint
        by blast
      then have YB:"(\<lambda>x. (\<Prod>i\<in>{0..<length I}. Y (I!i) x)) \<in> borel_measurable M"
        by blast
      have sITmes:"(\<lambda>x. (\<Prod>i\<in>{0..<length I}. sgn (T (I!i) x))) \<in> borel_measurable M"
        using \<open>length I > 0\<close> sTMrv borel_measurable_list_prod 
          [where ?f="\<lambda>n x. sgn (T n x)" and ?M="M" and ?I="I"]
        by presburger
      have "\<forall>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x) =
        (\<Prod>i\<in>{0..<length I}. sgn (T (I!i) x)) * (\<Prod>i\<in>{0..<length I}. Y (I!i) x)"
        by (simp add: prod.distrib)
      then have ZImes:"(\<lambda>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x)) \<in> borel_measurable M"
        using sITmes YB borel_measurable_times
        by simp
      then have "\<forall>x. \<forall>i\<in>{0..<length I}. norm (?Z (I!i) x) \<le> norm (Y (I!i) x)"
        using \<open>length I > 0\<close> \<open>\<forall>x. \<forall>n. norm (?Z n x) \<le> norm (Y n x)\<close> 
        by fast
      then have "\<forall>x. (\<Prod>i\<in>{0..<length I}. norm (?Z (I!i) x)) 
        \<le> (\<Prod>i\<in>{0..<length I}. norm (Y (I!i) x))"
        by (meson norm_ge_zero prod_mono)
      then have "\<forall>x. norm (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x) 
        \<le> norm (\<Prod>i\<in>{0..<length I}. Y (I!i) x)"
        using prod_norm
        by (metis (mono_tags, lifting) prod.cong)
      then have "AE x in M. norm (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x) 
        \<le> norm (\<Prod>i\<in>{0..<length I}. Y (I!i) x)"
        by blast
      then have "integrable M (\<lambda>x. (\<Prod>i\<in>{0..<length I}. ?Z (I!i) x))"
        using YI ZImes Bochner_Integration.integrable_bound [where ?M="M" 
            and ?f="\<lambda>x. \<Prod>i\<in>{0..<length I}. Y (I!i) x" and ?g="\<lambda>x. \<Prod>i\<in>{0..<length I}. ?Z (I!i) x"]
        by blast}
    then show ?thesis
      by presburger
  qed
  then have Zint:"\<forall>n. integrable M (?Z n)"
    using integrable_mults(1) [where ?f="?Z"]
    by argo
  then have Z2int:"\<forall>n. integrable M (\<lambda>x. (?Z n x)^2)"
    using Zpint integrable_mults(3) [where ?f="?Z"]
    by argo
  have SFAF:"\<forall>n. sigma_finite_subalgebra M (?F n)"
    unfolding sigma_finite_subalgebra_def 
    using SAF prob_space_axioms prob_space_imp_subprob_space prob_space_restr_to_subalg 
      subprob_space_imp_sigma_finite integrable_iff_bounded
    by blast
  have "\<forall>n. expectation (Y n) = 0"
  proof -
    {fix n :: nat
      have "expectation (Y n) = 0"
        using Yexp Yint SFAF sigma_finite_subalgebra.real_cond_exp_int(2) integral_eq_zero_AE 
        by metis}
    then have "\<forall>n>0. expectation (Y n) = 0"
      using gr0_implies_Suc by auto
    then show ?thesis
      using Yexp0 gr0I
      by metis
  qed
  have Zexp:"\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x 
    = sgn (T n x) * real_cond_exp M (?F n) (Y n) x"
    using SFAF sTrv YMrv Zint sigma_finite_subalgebra.real_cond_exp_mult 
    by blast
  then have "\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x = sgn (T n x) * 0"
  proof -
    {fix n :: nat
      have "AE x in M. real_cond_exp M (?F n) (?Z n) x 
        = sgn (T n x) * real_cond_exp M (?F n) (Y n) x"
        using Zexp 
        by blast
      then have "AE x in M. real_cond_exp M (?F n) (?Z n) x = sgn (T n x) * 0"
        using Yexp
        by force}
    then show ?thesis
      by blast
  qed
  then have "\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x = 0"
    by simp
  then have "expectation (?Z 0) = 0"
    using sigma_finite_subalgebra.real_cond_exp_int(2) SFAF integral_eq_zero_AE Zint
    by metis
  then have "\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z (Suc n)) x = 0"
  proof -
    have "filtration (space M) ?F"
      using Xmes filtration_sequence_filtration(1)
      by blast
    then have "\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (?F n) (?Z k) x = 0"
      using Zint \<open>\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z n) x = 0\<close> 
        real_cond_exp_Suc_r_imp_AE_geq_tst SFAF
      by meson
    then have "\<forall>n. Suc n \<ge> n"
      by linarith
    then show ?thesis
      using \<open>\<forall>n. \<forall>k\<ge>n. AE x in M. real_cond_exp M (?F n) (?Z k) x = 0\<close>
      by blast
  qed
  have "\<forall>n x. abs (?Z n x) \<le> abs (Y n x)"
    using abs_le_1_red
    by simp
  then have 0:"\<forall>n x. (?Z n x)^2 \<le> (Y n x)^2"
    using abs_le_square_iff 
    by blast
  {fix n :: nat
  have "(\<And>x. x \<in> space M \<Longrightarrow> (\<lambda>x. (?Z n x)^2) x \<ge> 0 \<and> (\<lambda>x. (Y n x)^2) x \<ge> 0)"
    by auto
  then have 1:"expectation (\<lambda>x. (?Z n x)^2) \<ge> 0 \<and> expectation (\<lambda>x. (Y n x)^2) \<ge> 0"
    using Z2int Y2int Bochner_Integration.integral_nonneg
    by simp
  have "(\<And>x. x \<in> space M \<Longrightarrow> (\<lambda>x. (?Z n x)^2) x \<le> (\<lambda>x. (Y n x)^2) x)"
    using 0 
    by blast
  then have "expectation (\<lambda>x. (?Z n x)^2) \<le> expectation (\<lambda>x. (Y n x)^2)"
      and "expectation (\<lambda>x. (?Z n x)^2) \<ge> 0 \<and> expectation (\<lambda>x. (Y n x)^2) \<ge> 0"
    using integral_mono Z2int Y2int 1
    by blast+}
  then have "\<forall>n. expectation (\<lambda>x. (?Z n x)^2) \<le> expectation (\<lambda>x. (Y n x)^2)"
    and "\<forall>n. expectation (\<lambda>x. (?Z n x)^2) \<ge> 0 \<and> expectation (\<lambda>x. (Y n x)^2) \<ge> 0"
    by blast+
  then have "summable (\<lambda>n. expectation (\<lambda>x. (?Z n x)^2))"
    using Y2sum divergence_comparison_test
    by (metis (no_types, lifting))
  have "\<forall>n. subalgebra (?F n) (filtration_sequence n M ?Z borel)"
    using advar_subalg
    by (smt (verit, ccfv_threshold) Xmes ZMrv Zrv filtration_sequence_filtration(1))
  {fix n :: nat
    have "subalgebra M (filtration_sequence n M ?Z borel)"
      by (simp add: ZMrv filtration_sequence_filtration(2))
    then have "sigma_finite_subalgebra M (filtration_sequence n M ?Z borel)"
      unfolding sigma_finite_subalgebra_def 
      using prob_space_axioms prob_space_imp_subprob_space prob_space_restr_to_subalg 
        subprob_space_imp_sigma_finite integrable_iff_bounded
      by blast
    then have "AE x in M. real_cond_exp M
                  (filtration_sequence n M
                    (\<lambda>n x. sgn (T n x) * Y n x) borel)
                  (real_cond_exp M (filtration_sequence n M X borel)
                    (\<lambda>x. sgn (T (Suc n) x) * Y (Suc n) x))
                  x =
                 real_cond_exp M
                  (filtration_sequence n M
                    (\<lambda>n x. sgn (T n x) * Y n x) borel)
                  (\<lambda>x. sgn (T (Suc n) x) * Y (Suc n) x) x"
      using sigma_finite_subalgebra.real_cond_exp_nested_subalg [where ?M="M" 
          and ?F="filtration_sequence n M ?Z borel" and ?G="?F n" and ?f="?Z (Suc n)"]
        \<open>\<forall>n. subalgebra (?F n) (filtration_sequence n M ?Z borel)\<close> SAF Zint 
      by presburger
    then have "AE x in M. real_cond_exp M (filtration_sequence n M ?Z borel) (?Z (Suc n)) x = 0"
      using \<open>\<forall>n. AE x in M. real_cond_exp M (?F n) (?Z (Suc n)) x = 0\<close>
        SFAF Zint prob_space.real_cond_exp_subalg_0 prob_space_axioms sigma_finite_subalgebra.subalg
        \<open>\<forall>n. subalgebra (filtration_sequence n M X borel) 
          (filtration_sequence n M (\<lambda>n x. sgn (T n x) * Y n x) borel)\<close> 
        \<open>sigma_finite_subalgebra M (filtration_sequence n M (\<lambda>n x. sgn (T n x) * Y n x) borel)\<close>  
      by blast}
  then have "\<forall>n. AE x in M. real_cond_exp M (filtration_sequence n M ?Z borel) (?Z (Suc n)) x = 0"
    by blast
  then have "AE x in M. summable (\<lambda>n. ?Z n x)"
    using Zpint \<open>summable (\<lambda>n. expectation (\<lambda>x. (?Z n x)^2))\<close> \<open>expectation (?Z 0) = 0\<close>
      rv_convergence_crit [where ?X="?Z"]
    by presburger
  have "AE x in M. (eventually (\<lambda>n. norm (Y n x) \<le> a n) sequentially)"
  proof -
    {fix n :: nat
      have "integrable M (\<lambda>x. \<bar>Y n x\<bar>)"
        using Yint
        by simp
      then have "(\<lambda>x. \<bar>Y n x\<bar>) \<in> borel_measurable M"
        by fast
      then have "{x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M"
        by simp 
      then have "emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
        using prob_space emeasure_real ennreal_less_top infinity_ennreal_def
        by metis
      have "prob {x \<in> space M. a n \<le> \<bar>Y n x - expectation (Y n)\<bar>} 
        \<le> expectation (\<lambda>x. (Y n x - expectation (Y n))\<^sup>2) / (a n)\<^sup>2"
        using Chebyshev_inequality [where ?f="Y n" and ?a="a n"] Y2int YMrv \<open>\<forall>n. 0 < a n\<close> 
        by blast
      then have "prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
        using \<open>\<forall>n. expectation (Y n) = 0\<close> \<open>{x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M\<close>
          \<open>emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>\<close>
        by auto
      then have "\<forall>x1. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
          \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
          \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
        by blast}
    then have "\<And>n x1. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>"
      by fast
    then have "\<And>x1. summable (\<lambda>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>})"
    proof -
      {fix x1 :: 'a
        have "\<And>n. norm (prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}) = prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}"
          by fastforce
        then have "summable (\<lambda>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>})"
          using \<open>\<forall>x1. summable (\<lambda>n. expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2)\<close>
            \<open>\<And>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
          \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
          \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>\<close>
            summable_comparison_test
          by (metis (mono_tags, lifting))}
      then show "\<And>x1. summable (\<lambda>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>})"
        by blast
    qed
    have "\<And>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>" 
        "summable (\<lambda>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>})"
        using \<open>\<And>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<le> expectation (\<lambda>x. (Y n x)^2) / (a n)\<^sup>2
        \<and> {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} \<in> sets M
        \<and> emeasure M {x \<in> space M. a n \<le> \<bar>Y n x\<bar>} < \<infinity>\<close>
        \<open>summable (\<lambda>n. prob {x \<in> space M. a n \<le> \<bar>Y n x\<bar>})\<close>
        by blast+
      then have "AE x in M. eventually (\<lambda>n. x \<in> space M - {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}) 
        sequentially"
        using borel_cantelli_AE1 
          [where ?A="\<lambda>n. {x \<in> space M. a n \<le> \<bar>Y n x\<bar>}" and ?M="M"]
        by presburger
      then have "AE x in M. eventually (\<lambda>n. x \<in> {x \<in> space M. \<not>(a n \<le> \<bar>Y n x\<bar>)}) sequentially"
        by force
      then have "AE x in M. eventually (\<lambda>n. x \<in> {x \<in> space M. a n > \<bar>Y n x\<bar>}) sequentially"
      proof -
        have "\<And>n x. (a n > \<bar>Y n x\<bar>) = (\<not>(a n \<le> \<bar>Y n x\<bar>))"
          by argo
        then show ?thesis
          using \<open>AE x in M. eventually (\<lambda>n. x \<in> {x \<in> space M. \<not>(a n \<le> \<bar>Y n x\<bar>)}) sequentially\<close>
          by presburger
      qed
      then have "AE x in M. eventually (\<lambda>n. a n > \<bar>Y n x\<bar>) sequentially"
        by fastforce
      then have "AE x in M. eventually (\<lambda>n. \<bar>Y n x\<bar> \<le> a n) sequentially"
        using eventually_mono
        by fastforce
      then have "AE x in M. eventually (\<lambda>n. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar>) sequentially"
        using \<open>\<forall>n x. \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar>\<close> \<open>AE x in M. eventually (\<lambda>n. a n > \<bar>Y n x\<bar>) sequentially\<close>
        by fastforce
      then have "AE x in M. (eventually (\<lambda>n. norm (Y n x) \<le> a n) sequentially)"
      proof -
        {fix n :: nat
          have "\<forall>x. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar> \<longrightarrow> a n \<ge> \<bar>?Z n x\<bar>"
            by linarith}
        then have "AE x in M. \<forall>n. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar> \<longrightarrow> a n \<ge> \<bar>?Z n x\<bar>"
          by blast
        then show ?thesis
          using \<open>AE x in M. eventually (\<lambda>n. a n \<ge> \<bar>Y n x\<bar> \<and> \<bar>?Z n x\<bar> \<le> \<bar>Y n x\<bar>) sequentially\<close>
            eventually_mono [where ?F="sequentially"]
          by force
      qed
    then show "AE x in M. \<forall>\<^sub>F n in sequentially. \<parallel>Y n x\<parallel> \<le> a n"
      by blast
  qed
  then have "\<forall>x n. norm (Y n x) \<le> a n \<and> (norm (T n x) \<le> a n) \<longrightarrow> norm (X (Suc n) x) \<le> 2 * a n"
    using Xsucdep 
    by auto
  have "\<forall>x n. norm (Y n x) \<le> a n \<and> norm (T n x) > a n 
    \<longrightarrow> norm (?Z n x) < norm (T n x) \<and> norm (?Z n x) = norm (Y n x)"
    using abs_mult_sgn linordered_idom_class.abs_sgn mult.commute mult.left_commute 
      mult_less_cancel_right mult_nonpos_nonpos mult_pos_neg2 norm_ge_zero norm_mult real_norm_mult 
      sgn_greater sgn_mult_abs
    by (smt (verit))
  then have "\<forall>x n. norm (Y n x) \<le> a n 
    \<and> norm (T n x) > a n \<longrightarrow> norm (X (Suc n) x) = norm (T n x) + ?Z n x"
    using TposZ2 mult_nonpos_nonpos mult_pos_neg2 real_norm_def sgn_less Xsucdep
    by (smt (verit, best))
  {fix x :: 'a and n :: nat
    assume ass1:"norm (Y n x) \<le> a n" 
    have "norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)"
    proof (cases "norm (T n x) \<le> a n")
      case True
      then show ?thesis
        using \<open>\<forall>x n. norm (Y n x) \<le> a n 
          \<and> (norm (T n x) \<le> a n) \<longrightarrow> norm (X (Suc n) x) \<le> 2 * a n\<close> ass1
        by fastforce
    next
      case False
      then show ?thesis
        using \<open>\<forall>x n. norm (Y n x) \<le> a n 
          \<and> norm (T n x) > a n \<longrightarrow> norm (X (Suc n) x) = norm (T n x) + ?Z n x\<close> ass1
        by fastforce
    qed}
  then have "\<forall>x n. norm (Y n x) \<le> a n 
    \<longrightarrow> norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)"
    by presburger
  {fix x :: 'a and n :: nat
    assume "norm (Y n x) \<le> a n" "\<bar>T n x\<bar> \<le> max (a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x)"
    then have "?Z n x \<le> a n" 
      using \<open>\<forall>n x. \<bar>sgn (T n x) * Y n x\<bar> \<le> \<bar>Y n x\<bar>\<close> real_norm_def
      by (smt (verit, best))
    then have "norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)"
      using \<open>\<forall>x n. norm (Y n x) \<le> a n 
        \<longrightarrow> norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)\<close>
        \<open>norm (Y n x) \<le> a n\<close>
      by presburger
    then have "norm (T n x) \<le> max (a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x)"
      using real_norm_def \<open>\<bar>T n x\<bar> \<le> max (a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> - \<gamma> n x)\<close>
      by presburger
    then have "norm (X (Suc n) x) \<le> max (2 * a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> + ?Z n x - \<gamma> n x)"
      using \<open>norm (X (Suc n) x) \<le> max (2 * a n) (norm (T n x) + ?Z n x)\<close> \<open>?Z n x \<le> a n\<close>
      by argo}
  then have "AE x in M. \<forall>n. norm (Y n x) \<le> a n 
      \<longrightarrow> norm (X (Suc n) x) \<le> max (2 * a n) ((1 + \<beta> n x) * \<bar>X n x\<bar> + ?Z n x - \<gamma> n x)"
    using Ta U_defn
    by fast
  then have "AE x in M. \<forall>n. norm (Y n x) \<le> a n 
      \<longrightarrow> \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x)"
    by simp
  then have "AE x in M. eventually (\<lambda>n. \<parallel>X (Suc n) x\<parallel> 
      \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x)) sequentially"
    using eventually_mono [where ?F="sequentially"] 
      \<open>AE x in M. eventually (\<lambda>n. norm (Y n x) \<le> a n) sequentially\<close>
    by force
  then have "AE x in M. \<exists>N. \<forall>n\<ge>N. \<parallel>X (Suc n) x\<parallel> 
    \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x)"
    using eventually_sequentially
    by fastforce
  then have "AE x in M. \<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
    \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x)"
    using eventually_mono
    by (smt (verit, ccfv_threshold) nat_less_le)
  then have "AE x in M. summable (\<lambda>n. ?Z n x) 
    \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x))"
    using \<open>AE x in M. summable (\<lambda>n. ?Z n x)\<close> 
    by fast
  {fix x :: 'a
    assume "x\<in>U \<and> summable (\<lambda>n. ?Z n x) \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
      \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + sgn (T n x) * Y n x - \<gamma> n x))"
    have "\<forall>n. norm (X n x) \<ge> 0"
      by simp
    have "\<forall>n. 2 * a n \<ge> 0"
      using \<open>\<forall>n. 0 < a n\<close>
      by (smt (verit))
    have "(\<lambda>n. 2 * a n) \<longlonglongrightarrow> 0"
      using \<open>(\<lambda>n. a n) \<longlonglongrightarrow> 0\<close>
      by auto
    then have "(\<lambda>n. \<parallel>X n x\<parallel>) \<longlonglongrightarrow> 0"
      using assms(2,3,5,6) \<open>\<forall>n. 2 * a n \<ge> 0\<close> \<open>\<forall>n. norm (X n x) \<ge> 0\<close> U_defn
        \<open>x\<in>U \<and> summable (\<lambda>n. ?Z n x) 
        \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
          \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + sgn (T n x) * Y n x - \<gamma> n x))\<close>
        prep_for_Dvoretzky [where ?a="\<lambda>n. 2 * a n" and ?b="\<lambda>n. \<beta> n x" and ?c="\<lambda>n. \<gamma> n x" 
          and \<xi>="\<lambda>n. norm (X n x)" and \<delta>="\<lambda>n. ?Z n x"]
      by presburger}
  then have "(\<And>x. x\<in>U \<and> summable (\<lambda>n. ?Z n x) \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> 
      \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x))
      \<Longrightarrow> (\<lambda>n. \<parallel>X n x\<parallel>) \<longlonglongrightarrow> 0)"
    by blast
  then have "AE x in M. (\<lambda>n. \<parallel>X n x\<parallel>) \<longlonglongrightarrow> 0"
    using U_defn \<open>AE x in M. summable (\<lambda>n. ?Z n x) 
      \<and> (\<exists>N. \<forall>n>N. \<parallel>X (Suc n) x\<parallel> \<le> max (2 * a n) ((1 + \<beta> n x) * \<parallel>X n x\<parallel> + ?Z n x - \<gamma> n x))\<close>
      eventually_mono
    by auto
  then show ?thesis
    using tendsto_rabs_zero_cancel
    by fastforce
qed

end
