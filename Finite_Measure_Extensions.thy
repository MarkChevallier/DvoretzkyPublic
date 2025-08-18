(* Author: Mark Chevallier *)

theory Finite_Measure_Extensions
  imports 
    "Lp.Lp"

begin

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

lemma (in finite_measure) integrable_second_moment:
  fixes X Y :: "'a \<Rightarrow> real"
  assumes "X \<in> borel_measurable M" "Y \<in> borel_measurable M"
    "integrable M (\<lambda>x. (X x)^2)" "integrable M (\<lambda>x. (Y x)^2)"
  shows "integrable M (\<lambda>x. (X x) * (Y x))"
  using assms Holder_inequality(1) [where ?p="2" and ?q="2" and ?f="X" and ?g="Y" and ?M="M"]
  by auto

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

end