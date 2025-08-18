theory Dirichlet_Test
imports
  Summation_By_Parts
begin

subsection\<open>Dirichlet test\<close>
theorem dirichlet_test:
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

end