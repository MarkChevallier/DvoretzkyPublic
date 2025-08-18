theory Summation_By_Parts
imports "HOL-Analysis.Analysis"
begin

notation norm ("\<parallel>_\<parallel>")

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
theorem summation_by_parts:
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

theorem summation_by_parts_real:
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

end