import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.CoeffEqSingle
import P.PointedCurveHeights.PointedCurveNormalForms.HCSubsetAdjoin

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.CoeffSingleSameCoeffSingleOfNeTheory

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeffIdentity_150 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem coeffEqZero_77 {C : MvPolynomialPolynomialConstBallData R g} (hE : C.ValuationSubringMvPolynomial) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [MvPolynomialPolynomialConstBallData.c] using this

private theorem isUnitInProof_11 {k : ℕ} (finsuppSingle_53 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) finsuppSingle_53

theorem mulEqTop (hS : NormedAddCommGroupInnerProduct_4) {D D' : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : R))
    (hD : D.IsAdmissibleImpl) (hE : D.ValuationSubringMvPolynomial) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.IsAdmissibleSubsemiringDepCondition_2 D.cardLeDistBound β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.cardLeDistBound) :
    (2 * g - h.1 < n → D'.existsMvPolynomialAeval_2 h.1 = D.existsMvPolynomialAeval_2 h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.existsMvPolynomialAeval_2 h.1 = (2 * g : ℕ) * D.existsMvPolynomialAeval_2 h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨hSeq_2, hValueEqZero_35, hOrderDistinct, Φ, ⟨hΦ, hring⟩, hfnImpl⟩ := hD'
  have hValuationIdentity_65 : IsUnit ((2 * g : ℕ) : R) :=
    isUnitInProof_11 finsuppSingle_53 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have hkeyImpl : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) hfnImpl
    simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, map_add, map_sum, mapMulAlgEquivEq, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have hvan : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (coeffIdentity_150 hΦ (-(h'.1 : ℤ)) _ (coeffEqZero_77 hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with hs_defImpl
  have hstepImpl : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := coeffIdentity_150 hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (CoeffSingleZeroMulIsPWOSupportTheory.coeffEqSingle Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [hkeyImpl, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [hvan h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← hs_defImpl] at this
          push_cast at this ⊢
          linear_combination -this
        exact (hValuationIdentity_65.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have hSumMemRange := hstepImpl n hn le_rfl
  have htop : D.top ∈ D.cardLeDistBound := by
    have hNeInProof : D.cardLeDistBound.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, hieqImpl⟩ := Finset.exists_mem_eq_sup D.cardLeDistBound hNeInProof id
    unfold MvPolynomialPolynomialConstBallData.top
    rw [hieqImpl]
    exact hi
  have hle : ∀ i ∈ D.cardLeDistBound, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have htop' : D'.top = D.top := by unfold MvPolynomialPolynomialConstBallData.top; rw [hOrderDistinct]
  have hh2Impl := h.2
  set J := D.top + 2 * g - h.1 with idealSpan_50
  have hHahnSeries_10 : J ∉ D.cardLeDistBound := fun hJImpl => by have := hle J hJImpl; omega
  have hEImpl : D'.ValuationSubringMvPolynomial := NthStrictMonoOfPredTheory.hCSubsetAdjoin hS hD hE hValueEqZero_35 hOrderDistinct ⟨hΦ, hring⟩
  have hByIdentity_17 : Φ (D.f J) ∈ D'.ring := by
    rw [← hring]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have loopInProof : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.mvPolynomialEqCoeff J hHahnSeries_10 J hHahnSeries_10
    simpa using this
  obtain ⟨hCoeffIdentity_106, hAddEqZero_10⟩ := coeffIdentity_150 hΦ (-(J : ℤ)) (D.f J) (coeffEqZero_77 hE J)
  rw [loopInProof] at hAddEqZero_10
  have hδ := CoeffSingleZeroMulIsPWOSupportTheory.coeffEqSingle Φ hΦ n (by exact_mod_cast hn) hSumMemRange (-(J : ℤ)) (D.f J) (coeffEqZero_77 hE J)
  simp only [← hs_defImpl] at hδ
  have hexpImpl : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.existsMvPolynomialAeval_2 h.1 := by
    intro hw
    have hb := ((hS.genusInProof R g D' hValueEqZero_35).1 (Φ (D.f J))).mp hByIdentity_17
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [hCoeffIdentity_106 _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [hAddEqZero_10, one_mul]
      simp only [MvPolynomialPolynomialConstBallData.existsMvPolynomialAeval_2, htop']
      rfl
    · intro l hl hLamEqDivEqMulInv
      have hLamEqLeSelfPow_2 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.cardLeDistBound
      · rw [hValueEqZero_35.zero l (hOrderDistinct ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [coeffEqZero_77 hEImpl l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.mvPolynomialEqCoeff J hHahnSeries_10 l hlg]
      simp [show l ≠ J by omega]
    · intro hInlIdentity_7
      simp at hInlIdentity_7
  have hCoeffIdentity_34 : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.existsMvPolynomialAeval_2 h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, MvPolynomialPolynomialConstBallData.existsMvPolynomialAeval_2]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← hexpImpl (by omega), hCoeffIdentity_34, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (CoeffSingleZeroMulIsPWOSupportTheory.coeffEqSingle Φ hΦ n (by exact_mod_cast hn) hSumMemRange _ _ hy).2
    rw [hkeyImpl, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (coeffIdentity_150 hΦ _ _ (coeffEqZero_77 hE h.1)).2,         hD.mvPolynomialEqCoeff h.1 hh h.1 hh]
        simp
      · intro h' _ hNeInProof
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => hNeInProof (Fin.ext e)
          have := h'.2
          rw [hvan h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← hs_defImpl] at hc
    push_cast at hc ⊢
    linear_combination hc
  have hJn : J = D.top + n := by omega
  rw [← hexpImpl (by omega), hCoeffIdentity_34, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, loopInProof, ← ha, hJn]
  push_cast
  ring

end Arithmetic.MilnorWood.GenusImpl.NormalForms.CoeffSingleSameCoeffSingleOfNeTheory
