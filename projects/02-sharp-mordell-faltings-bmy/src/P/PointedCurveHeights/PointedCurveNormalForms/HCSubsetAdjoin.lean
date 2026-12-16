import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.NthStrictMonoOfPredTheory

variable {R : Type} [CommRing R] {g : ℕ}

theorem coeffEqZero_38 {C : MvPolynomialPolynomialConstBallData R g} (hE : C.ValuationSubringMvPolynomial) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [MvPolynomialPolynomialConstBallData.c] using this

theorem coeffCondition_3 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) {j : ℕ} (hj : j ∉ C.cardLeDistBound) :
    CoeffCondition_2 j (C.f j) :=
  ⟨by simpa using hC.mvPolynomialEqCoeff j hj j hj, fun _ hm => coeffEqZero_38 hE j hm⟩

theorem coeffIdentity_150 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem ofPredNotMemInfinite (C : MvPolynomialPolynomialConstBallData R g) : (Set.ofPred (· ∉ C.cardLeDistBound)).Infinite := by
  have : Set.ofPred (· ∉ C.cardLeDistBound) = ((C.cardLeDistBound : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.cardLeDistBound.finite_toSet.infinite_compl

theorem isUnitInProof_108 {C : MvPolynomialPolynomialConstBallData R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) (hΦ : CoeffCondition_4 1 Φ) :
    IsUnit (C.matrixNth Φ C.cardLeDistBound) := by
  have hinf := ofPredNotMemInfinite C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold MvPolynomialPolynomialConstBallData.matrixNth
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := coeffCondition_3 hC hE (hmem a)
    rw [(coeffIdentity_150 hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := coeffCondition_3 hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (coeffIdentity_150 hΦ hm.2).1 _ (by omega)

theorem existsRangeHunit (hS : NormedAddCommGroupInnerProduct_4) {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : R))
    (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) :
    ∃ C', C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C' := by
  have h2g : 2 * g ∉ C.cardLeDistBound := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) finsuppSingle_53
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, coeffEqZero_38 hE h (by have := h.isLt; omega), smul_zero]
  have hm := coeffCondition_3 hC hE h2g
  have hmonImpl : CoeffCondition_2 (2 * g) (C.instMulIdentityCard b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, hSingleIdentity⟩, -⟩ := hS.root R (2 * g) (C.instMulIdentityCard b) (by omega) hunit hmonImpl
  have hcell : CardCondition_8 g C.cardLeDistBound := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', hOrderDistinct, hiso⟩ := (hS.move R g C 1 Φ C.cardLeDistBound hC hΦ hcell).mp (isUnitInProof_108 hC hE hΦ)
  exact ⟨C', hb, hC', hOrderDistinct, Φ, hiso, hSingleIdentity⟩

private theorem coeffEqZero_123 {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem hCSubsetAdjoin (hS : NormedAddCommGroupInnerProduct_4) {C C' : MvPolynomialPolynomialConstBallData R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial)
    (hC' : C'.IsAdmissibleImpl) (hOrderDistinct : C'.cardLeDistBound = C.cardLeDistBound) (hΦ : C.subsemiringDep C' 1 Φ) : C'.ValuationSubringMvPolynomial := by
  intro j w hw
  by_cases hj : j ∈ C'.cardLeDistBound
  · simp [MvPolynomialPolynomialConstBallData.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have hHahnSeries_12 : Φ z = C'.f j := hzf
  have hexpImpl := ((hS.genusInProof R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.cardLeDistBound
    · rw [hexpImpl]
      refine coeffEqZero_123 fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [coeffEqZero_38 hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (coeffIdentity_150 hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [hHahnSeries_12, hC'.mvPolynomialEqCoeff j hj k (by rwa [hOrderDistinct])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← hHahnSeries_12]
  exact (coeffIdentity_150 hΦ.1 key).1 _ (by omega)

end Arithmetic.MilnorWood.GenusImpl.NormalForms.NthStrictMonoOfPredTheory
