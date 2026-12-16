import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.ProdUnivIffFinsumZeroTheory

open Arithmetic.MilnorWood.GenusImpl

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeffIdentity_157 (y z : R⸨X⸩) (a b : ℤ) (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have hya : ∀ m, y.coeff m ≠ 0 → a ≤ m := fun m hm => by
    by_contra h; exact hm (hy m (lt_of_not_ge h))
  have hzb : ∀ m, z.coeff m ≠ 0 → b ≤ m := fun m hm => by
    by_contra h; exact hm (hz m (lt_of_not_ge h))
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ijImpl hij => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have h1 := hya _ hij.1
    have h2 := hzb _ hij.2.1
    omega
  · rw [HahnSeries.coeff_mul]
    by_cases hab : y.coeff a * z.coeff b = 0
    · rw [hab]
      refine Finset.sum_eq_zero fun ijImpl hij => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
      have h1 := hya _ hij.1
      have h2 := hzb _ hij.2.1
      have e1 : ijImpl.1 = a := by omega
      have e2 : ijImpl.2 = b := by omega
      rw [e1, e2, hab]
    · rw [Finset.sum_eq_single (a, b)]
      · intro ijImpl hij hNeInProof
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
        have h1 := hya _ hij.1
        have h2 := hzb _ hij.2.1
        exact absurd (Prod.ext (by omega) (by omega)) hNeInProof
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, trivial⟩

private theorem laurentSeriesEqCoeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]


private theorem coeffEqZero_38 {C : MvPolynomialPolynomialConstBallData R g} (hE : C.ValuationSubringMvPolynomial) (l : ℕ) {m : ℤ} (hm : m < -(l : ℤ)) :
    (C.f l).coeff m = 0 := by
  have := hE l (m + l) (by omega)
  simpa [MvPolynomialPolynomialConstBallData.c] using this

private theorem coneInProof_10 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hg : 0 < g) : C.top ∈ C.cardLeDistBound := by
  have hNeInProof : C.cardLeDistBound.Nonempty := Finset.card_pos.mp (by rw [hC.card]; exact hg)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup C.cardLeDistBound hNeInProof id
  rw [MvPolynomialPolynomialConstBallData.top, he]
  exact hi

private theorem coeffLeTop {C : MvPolynomialPolynomialConstBallData R g} {i : ℕ} (hi : i ∈ C.cardLeDistBound) : i ≤ C.top :=
  Finset.le_sup (f := id) hi

private theorem topIdentity_82 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) {h h' : ℕ} (hh : h < 2 * g) :
    (∀ m < (h : ℤ) - h' - C.top, (single (2 * g + 1 : ℤ) 1 * C.f h' *
      LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff m = 0) ∧
    (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
      ((h : ℤ) - h' - C.top) = -(((C.top + 2 * g - h : ℕ) : ℤ) : R) * (C.f h').coeff (-(h' : ℤ)) := by
  set J := C.top + 2 * g - h with hJImpl
  have hJz : (J : ℤ) = C.top + 2 * g - h := by rw [hJImpl]; push_cast [show h ≤ C.top + 2 * g by omega]; ring
  have hHahnSeries_10 : J ∉ C.cardLeDistBound := fun hmem => by have := coeffLeTop hmem; omega
  have hs : ∀ m < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
    simp [ne_of_lt hm]
  have hf : ∀ m < -(h' : ℤ), (C.f h').coeff m = 0 := fun m hm => coeffEqZero_38 hE h' hm
  have hd : ∀ m < -(J : ℤ) - 1, (LaurentSeries.derivative R (C.f J)).coeff m = 0 := fun m hm => by
    rw [laurentSeriesEqCoeff, coeffEqZero_38 hE J (by omega), mul_zero]
  have hd0Impl : (LaurentSeries.derivative R (C.f J)).coeff (-(J : ℤ) - 1) = -((J : ℤ) : R) := by
    rw [laurentSeriesEqCoeff, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, hC.mvPolynomialEqCoeff J hHahnSeries_10 J hHahnSeries_10]
    simp
  obtain ⟨h1, h1Impl⟩ := coeffIdentity_157 _ _ _ _ hs hf
  obtain ⟨h2, h2'⟩ := coeffIdentity_157 _ _ _ _ h1 hd
  have he : (2 * g + 1 : ℤ) + -(h' : ℤ) + (-(J : ℤ) - 1) = (h : ℤ) - h' - C.top := by omega
  rw [he] at h2 h2'
  refine ⟨h2, ?_⟩
  rw [h2', h1Impl, hd0Impl]
  simp
  ring

private theorem conjIdentityEqSingle {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) (hg : 0 < g) {h h' : ℕ}
    (hh : h < 2 * g) (hle : h' ≤ h) :
    C.conjIdentity C.top (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) =
      (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
        (-(C.top : ℤ)) := by
  rw [MvPolynomialPolynomialConstBallData.conjIdentity, sub_eq_self]
  refine (finsum_congr fun l => ?_).trans finsum_zero
  rcases lt_trichotomy l C.top with hl | hl | hl
  · rw [coeffEqZero_38 hE l (by omega), mul_zero]
  · rw [hl, hC.zero _ (coneInProof_10 hC hg)]
    simp
  · rw [(topIdentity_82 hC hE hh).1 _ (by omega), zero_mul]

theorem isUnitInProof_54 {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) :
    IsUnit C.arithmeticEqMvPolynomial := by
  rw [MvPolynomialPolynomialConstBallData.arithmeticEqMvPolynomial, Matrix.det_of_isUpperTriangular]
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [Matrix.of_apply, conjIdentityEqSingle hC hE hg i.1.2 le_rfl]
    have h2 := (topIdentity_82 (C := C) (h' := i.1.1) hC hE i.1.2).2
    rw [show (i.1.1 : ℤ) - i.1.1 - C.top = -(C.top : ℤ) by ring] at h2
    rw [h2, hC.mvPolynomialEqCoeff _ i.2 _ i.2]
    simp only [↓reduceIte, mul_one, Int.cast_natCast]
    refine IsUnit.neg (isUnit_of_dvd_unit ?_ finsuppSingle_53)
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
      have := coeffLeTop (coneInProof_10 hC hg); have := hC.range _ (coneInProof_10 hC hg)
      calc C.top + 2 * g - i.1.1 ≤ 4 * g + 2 := by omega
        _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))
  · intro i j hij
    change j < i at hij
    rw [Matrix.of_apply, conjIdentityEqSingle hC hE hg i.1.2 (le_of_lt hij)]
    exact (topIdentity_82 hC hE i.1.2).1 _ (by have : (j.1.1 : ℤ) < i.1.1 := (by exact_mod_cast hij); omega)

end Arithmetic.MilnorWood.GenusImpl.NormalForms.ProdUnivIffFinsumZeroTheory
