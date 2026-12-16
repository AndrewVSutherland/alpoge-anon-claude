import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

private lemma finsuppEqInl {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma valueEqZero_696 {p m N : ℕ} (I : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    mapDomainEqDegree p I (i, k) = 0 := by
  unfold mapDomainEqDegree
  rw [finsuppEqInl]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have hvImpl : I v = 0 := by
      by_contra hNeInProof
      have := hsupp v (Finsupp.mem_support_iff.2 hNeInProof)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [hvImpl]
  · simp

private lemma succPosBound {p m N : ℕ} (I : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    mapDomainEqDegree p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : elimInr (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold mapDomainEqDegree
  rw [finsuppEqInl, finsuppEqInl, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma univLeSub_2 (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma pLeAdd {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (mulLeAdd : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (coeffInProof_52 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with hSdef
  set SubmoduleIndepCondition := univ.filter fun r : Fin N => i < r with univFilter_74
  set idealMvPolynomial_2 := S.filter fun r => r < i with filterInProof_58
  have hiS : i ∈ S := by simp [S, hi]
  have hTrueAnd : i ∉ SubmoduleIndepCondition := by simp [SubmoduleIndepCondition]
  have hUnivEqMul : S.erase i = idealMvPolynomial_2 ∪ SubmoduleIndepCondition := by
    ext r
    simp only [S, idealMvPolynomial_2, SubmoduleIndepCondition, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨hNeInProof, hr⟩
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint idealMvPolynomial_2 SubmoduleIndepCondition := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [idealMvPolynomial_2, SubmoduleIndepCondition, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have hSumIdentity_26 : ∑ k, t i k = t i i + ∑ k ∈ SubmoduleIndepCondition, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [SubmoduleIndepCondition, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [SubmoduleIndepCondition, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have hSumIdentity_24 : ∀ r ∈ SubmoduleIndepCondition, ∑ k, t r k = ∑ k ∈ SubmoduleIndepCondition, t r k := by
    intro r hr
    simp only [SubmoduleIndepCondition, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [SubmoduleIndepCondition, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ SubmoduleIndepCondition, t i k + ∑ r ∈ SubmoduleIndepCondition, ∑ k, t r k ≤ SubmoduleIndepCondition.card * P := by
    rw [sum_congr rfl hSumIdentity_24]
    calc ∑ k ∈ SubmoduleIndepCondition, t i k + ∑ r ∈ SubmoduleIndepCondition, ∑ k ∈ SubmoduleIndepCondition, t r k
        = ∑ r ∈ insert i SubmoduleIndepCondition, ∑ k ∈ SubmoduleIndepCondition, t r k := by rw [sum_insert hTrueAnd]
      _ ≤ ∑ r, ∑ k ∈ SubmoduleIndepCondition, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ SubmoduleIndepCondition, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ SubmoduleIndepCondition, P := sum_le_sum fun k _ => hcol k
      _ = SubmoduleIndepCondition.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ idealMvPolynomial_2, ∑ k, t r k ≤ idealMvPolynomial_2.card * P := by
    calc ∑ r ∈ idealMvPolynomial_2, ∑ k, t r k ≤ ∑ _r ∈ idealMvPolynomial_2, P := sum_le_sum fun r _ => mulLeAdd r
      _ = idealMvPolynomial_2.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ idealMvPolynomial_2, ∑ k, t r k + ∑ r ∈ SubmoduleIndepCondition, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, hUnivEqMul, sum_union hdisj]
  have hcard : idealMvPolynomial_2.card + SubmoduleIndepCondition.card + 1 ≤ N - j := by
    have h1 := univLeSub_2 N j
    have h2 := card_erase_add_one hiS
    rw [hUnivEqMul, card_union_of_disjoint hdisj] at h2
    rw [← hSdef] at h1
    omega
  have hmul : (idealMvPolynomial_2.card + SubmoduleIndepCondition.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, hSumIdentity_26] at coeffInProof_52
  nlinarith

theorem hsuppKey : PrimeSupportCondition_3 := by
  intro p _ m N j T y I hsupp hW mulLeAdd hcol coeffInProof_52 i hi
  have key : T * p ^ m ≤ mapDomainEqDegree p I (i, i) + y * p ^ m :=
    pLeAdd (fun r k => mapDomainEqDegree p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => valueEqZero_696 I hsupp h) mulLeAdd hcol (by rw [← mul_assoc]; exact coeffInProof_52) i hi
  have hd := succPosBound (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end Arithmetic.FixedDegree
