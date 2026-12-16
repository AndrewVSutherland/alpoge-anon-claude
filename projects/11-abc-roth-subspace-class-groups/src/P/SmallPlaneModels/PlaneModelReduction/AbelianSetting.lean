import P.SmallPlaneModels.PlaneModelReduction.OverModel
import P.SmallPlaneModels.PlaneModelReduction.ValuationIdentityDistinct

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

private theorem powIdentity_385 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Derivation AlgebraicNumbers Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem powIdentity_415 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (D : Derivation AlgebraicNumbers Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := powIdentity_385 D hz hD n
  have h2 := powIdentity_385 D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem abelianSetting_2 : AlgebraicNumbersPlaceCondition := by
  intro Ω _ _ C v b e j w hvImpl hw
  have : AlgebraicFunctionFields.V.submoduleInProof_4 AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω := v
  have hPv : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := ExplicitBounds.FunctionFieldDifferentials.derivationRatFunc AlgebraicNumbers z
  have hzs := ExplicitBounds.FunctionFieldDifferentials.transcendentalIsSeparable P
  have hDz : D z = 1 := ExplicitBounds.FunctionFieldDifferentials.oneIdentity_3 hzs
  have hz0Impl : z ≠ 0 := P.withZeroIdentity.2.2
  have hValuationEqOne_3 : v.1 z = exp (-1 : ℤ) := P.withZeroIdentity.1
  have hPowEqExp_4 : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, hValuationEqOne_3, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap AlgebraicNumbers Ω b with gramSchmidtNormedInProof
  set c := C.d z
  have carrierInProof_16 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [ExplicitBounds.FunctionFieldDifferentials.dIdentity hzs C.d]
    rfl
  have hDx : D x = D C.t := by
    rw [gramSchmidtNormedInProof, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [hDx, ← carrierInProof_16, C.hOneIdentity_4]
  have hvx : v.1 x = exp (-(e : ℤ)) := hvImpl.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have hValuationIdentityIdentity_11 : P.valuationIdentity x = e := by
    rw [AlgebraicFunctionFields.V.valuationSubringInProof.valuationIdentity, hPv, hvx, log_exp, neg_neg]
  have hn : ((P.valuationIdentity x : ℤ) : AlgebraicNumbers) ≠ 0 := by
    rw [hValuationIdentityIdentity_11]; exact_mod_cast hvImpl.1.ne'
  obtain ⟨hDx0, hValuationIdentityIdentity_10⟩ := ExplicitBounds.FunctionFieldDifferentials.valuationIdentityDistinct_2 P hx0 hn
  have hExpIdentity_61 : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← hPv, P.subtypeIdentity hDx0, hValuationIdentityIdentity_10, hValuationIdentityIdentity_11, neg_sub]
  obtain ⟨w₁, hHgoal_3, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, hPowEqExp_4, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ hz0Impl, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, hHgoal_2, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, hPowEqExp_4, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ hz0Impl, neg_add_cancel, zpow_zero, mul_one]
  have hOneBoundIdentity_3 : v.1 (D w₁) ≤ 1 := ExplicitBounds.FunctionFieldDifferentials.oneBound_10 P hHgoal_3.le
  have hOneBoundIdentity_4 : v.1 (D x₁) ≤ 1 := ExplicitBounds.FunctionFieldDifferentials.oneBound_10 P hHgoal_2.le
  set E := (e : Ω) * x * D w - j * w * D x with polynomialAeval_29
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := powIdentity_415 D hz0Impl hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [polynomialAeval_29, hww, hxx, this]

  have hdescInProof_2 : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, hPowEqExp_4, hPowEqExp_4, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, hHgoal_2, mul_one, ← map_natCast (algebraMap AlgebraicNumbers Ω)]
      exact mul_le_one' (AlgebraicFunctionFields.V.algebraMapLeOne P _) hOneBoundIdentity_3
    · rw [map_mul, map_mul, hHgoal_3, mul_one, ← map_intCast (algebraMap AlgebraicNumbers Ω)]
      exact mul_le_one' (AlgebraicFunctionFields.V.algebraMapLeOne P _) hOneBoundIdentity_4
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [carrierInProof_16, polynomialAeval_29]
    linear_combination (↑e * x * D w) * hc
  have hprodImpl : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← hExpIdentity_61, ← map_mul, hgoal]
    exact hdescInProof_2
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans hprodImpl
  rw [← exp_add, exp_le_exp] at this
  omega

end ExplicitBounds.PlaneModelReduction
