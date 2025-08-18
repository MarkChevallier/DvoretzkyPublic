theory Divergence_Comparison_Test
  imports Complex_Main

begin

subsection \<open>Divergence comparison test\<close>

theorem divergence_comparison_test:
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

end