import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.ModelRedGradeData
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def injectiveEqAlgebraMap (C : MvPolynomialPolynomialConstBallData R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : MvPolynomialPolynomialConstBallData R g :=
  ⟨C.cardLeDistBound, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem inrIdentity_13 (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem coeffIdentity_235 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((injectiveEqAlgebraMap C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [injectiveEqAlgebraMap, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, inrIdentity_13]

theorem coeffIdentityHcoeff (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.OrderTacticData μ (injectiveEqAlgebraMap C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [MvPolynomialPolynomialConstBallData.c, coeffIdentity_235 hcoeff, add_sub_cancel]

private theorem supportGtCoeff (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem isAdmissibleInProof_12 (hC : C.IsAdmissibleImpl) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (injectiveEqAlgebraMap C μ Φ).IsAdmissibleImpl := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (injectiveEqAlgebraMap C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (injectiveEqAlgebraMap C μ Φ).f l := by
        simp only [injectiveEqAlgebraMap, smul_smul, inrIdentity_13, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mapMulAlgEquivEq]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [injectiveEqAlgebraMap, hC.one]
  · simp [injectiveEqAlgebraMap, hC.zero j hj]
  · rw [coeffIdentity_235 hcoeff, hC.mvPolynomialEqCoeff j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (injectiveEqAlgebraMap C μ Φ).f i * (injectiveEqAlgebraMap C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [injectiveEqAlgebraMap, map_mul, algebraMapIdentity_7]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem algHomMapAdjoinEq : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (injectiveEqAlgebraMap C μ Φ).ring := by
  rw [MvPolynomialPolynomialConstBallData.ring, AlgHom.map_adjoin, MvPolynomialPolynomialConstBallData.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (injectiveEqAlgebraMap C μ Φ).f l := by
      simp only [injectiveEqAlgebraMap, smul_smul, inrIdentity_13, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact aMembership_4 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact aMembership_4 _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem hcoeffMulZero (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.ValuationSubringMvPolynomial) :
    (injectiveEqAlgebraMap C μ Φ).ValuationSubringMvPolynomial := by
  intro j w hw
  rw [(coeffIdentityHcoeff hcoeff).2, h j w hw, mul_zero]

theorem singleIdentity_103 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem singleIdentityHcoeff (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.SubMatrixLowRelEqCases) :
    (injectiveEqAlgebraMap C μ Φ).SubMatrixLowRelEqCases := by
  refine ⟨?_, fun k hk hKLeG => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, singleIdentity_103 hcoeff, smul_smul, inrIdentity_13]
    simp
  · change ((injectiveEqAlgebraMap C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [coeffIdentity_235 hcoeff, h.2 k hk hKLeG, mul_zero]

theorem laurentSeriesIdentity_14 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem conjIdentityIdentity_8 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (injectiveEqAlgebraMap C μ Φ).conjIdentity i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.conjIdentity i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((injectiveEqAlgebraMap C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, coeffIdentity_235 hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [inrIdentity_13, inrIdentity_13]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold MvPolynomialPolynomialConstBallData.conjIdentity
  rw [finsum_congr key, ← mul_finsum' _ _ (supportGtCoeff Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, inrIdentity_13, ← sub_eq_add_neg]
  ring

theorem singleIdentity_153 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (injectiveEqAlgebraMap C μ Φ).f h' * LaurentSeries.derivative R ((injectiveEqAlgebraMap C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [singleIdentity_103 hcoeff, smul_smul, inrIdentity_13, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [injectiveEqAlgebraMap, map_smul, laurentSeriesIdentity_14 hcoeff, map_mul]
  simp only [algebraMapIdentity_7, map_mul]
  ring

theorem unfoldMatrixEq_7 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (injectiveEqAlgebraMap C μ Φ).arithmeticEqMvPolynomial = C.arithmeticEqMvPolynomial := by
  unfold MvPolynomialPolynomialConstBallData.arithmeticEqMvPolynomial
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardLeDistBound} => C.conjIdentity C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardLeDistBound} => (injectiveEqAlgebraMap C μ Φ).conjIdentity
      (injectiveEqAlgebraMap C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (injectiveEqAlgebraMap C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((injectiveEqAlgebraMap C μ Φ).f ((injectiveEqAlgebraMap C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (injectiveEqAlgebraMap C μ Φ).top = C.top from rfl]
    rw [singleIdentity_153 hcoeff, conjIdentityIdentity_8 hcoeff, ← mul_assoc, inrIdentity_13, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardLeDistBound} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [inrIdentity_13, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem wittVectorIdentity_14 (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : MvPolynomialPolynomialConstBallData R g, C'.IsAdmissibleImpl ∧ C.OrderTacticData μ C' ∧ C.subsemiringDep C' μ Φ ∧ C'.arithmeticEqMvPolynomial = C.arithmeticEqMvPolynomial ∧ (C.SubMatrixLowRelEqCases → C'.SubMatrixLowRelEqCases) ∧
      (C.ValuationSubringMvPolynomial → C'.ValuationSubringMvPolynomial) :=
  ⟨injectiveEqAlgebraMap C μ Φ, isAdmissibleInProof_12 hC hcoeff, coeffIdentityHcoeff hcoeff, ⟨hΦ, algHomMapAdjoinEq⟩, unfoldMatrixEq_7 hcoeff,
    singleIdentityHcoeff hcoeff, hcoeffMulZero hcoeff⟩

end Arithmetic.MilnorWood.GenusImpl.ModelRedGradeData
