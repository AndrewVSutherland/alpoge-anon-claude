import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod

open Polynomial IntermediateField

noncomputable section

namespace IsUnitAbsMulHeightTheory

theorem logCondition_25 : LogCondition_24 := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem affineHeightNonneg {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeightImpl x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem submonoidEndIdentity_14 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (submonoidEnd_2 : WeierstrassCurve.VariableChange F), submonoidEnd_2 • E = weierstrassCurveSubmodule l := by
  have hD3EqAdd : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [hD3EqAdd]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have hd2Impl : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, he2Impl⟩ := IsAlgClosed.exists_root _ (by rw [hd2Impl]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he2Impl
  obtain ⟨e3Impl, hExpIdentity_2⟩ : ∃ e3Impl : F, e3Impl = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have ha2Impl : E.a₂ = -(e1 + e2 + e3Impl) - E.a₁ ^ 2 / 4 := by rw [hExpIdentity_2]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * e3Impl + e2 * e3Impl) - E.a₁ * E.a₃ / 2 := by
    rw [hExpIdentity_2]; linear_combination he2Impl
  have hLtSuccIffIdentity : E.a₆ = -(e1 * e2 * e3Impl) - E.a₃ ^ 2 / 4 := by
    rw [hExpIdentity_2]; linear_combination he1 - e1 * he2Impl
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - e3Impl) * (e2 - e3Impl)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha2Impl, ha4, hLtSuccIffIdentity]
    ring
  have hValueNonneg_26 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply hValueNonneg_26
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have hExpEqBy : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst hExpEqBy
  refine ⟨(e3Impl - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, weierstrassCurveSubmodule]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, weierstrassCurveSubmodule, arrIdentity, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2Impl]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, weierstrassCurveSubmodule]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, weierstrassCurveSubmodule, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2Impl, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, weierstrassCurveSubmodule, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2Impl, ha4, hLtSuccIffIdentity]
    field_simp
    ring

theorem addBound_69 (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ logInProof_39 d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with hAlgebraMapEqEval
  have cardInProof_132 : (d : ℝ) ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have hX : 1 ≤ X := le_trans hd' cardInProof_132
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have hPowIdentity_471 : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have differentiableOnEqExp : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have hXLeExp : 1 ≤ X * u := by nlinarith
  have hAle : A ≤ 1011960000 * (X * u) := by
    have b1Impl : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have b2Impl : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left b1Impl (by positivity)
    have b3Impl : (d : ℝ) * u ≤ X * u := by nlinarith
    have b4Impl : X ≤ X * u := by nlinarith
    have pointSubmoduleLePow : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [hAlgebraMapEqEval]; ring
    linarith
  have hell : ((logInProof_39 d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((logInProof_39 d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold logInProof_39
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le hAle (by positivity)
    nlinarith
  have hLogBound : (N : ℝ) ≤ ((logInProof_39 d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [hPowIdentity_471]; exact le_trans hLogBound (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := hPowIdentity_471.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem existsAlgebraicClosure_3 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, SubmonoidEndWeierstrassCurve W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, submonoidEnd_2, h⟩ := submonoidEndIdentity_14 (W.baseChange (AlgebraicClosure K))
  exact ⟨l, submonoidEnd_2, h⟩

end IsUnitAbsMulHeightTheory

theorem logCondition_19 : LogCondition_24 := IsUnitAbsMulHeightTheory.logCondition_25

theorem finrankPos_3 : MatrixTranslateIsSymmPhaseCases := by
  intro hIE hAlgebraMapIdentity_8 _ K _ _ W _ N hcmImpl hscImpl
  obtain ⟨l, hValueNeZero_21⟩ := IsUnitAbsMulHeightTheory.existsAlgebraicClosure_3 W
  exact IsUnitAbsMulHeightTheory.addBound_69 _ _ _ _ Module.finrank_pos (IsUnitAbsMulHeightTheory.affineHeightNonneg _)
    (hAlgebraMapIdentity_8 K W l hValueNeZero_21) (hIE K W N l hValueNeZero_21 hcmImpl hscImpl)

end

end IsogenyEstimates.TranscendenceMethod
