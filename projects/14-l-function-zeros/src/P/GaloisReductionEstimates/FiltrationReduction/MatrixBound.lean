module
public import P.GaloisReductionEstimates.FiltrationReduction.ZModGtSub
public import P.GaloisReductionEstimates.FiltrationReduction.SumBoundLe
public import P.GaloisReductionEstimates.FiltrationReduction.ToFLeSubmonoidEnd
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem mulBoundInProof_89 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) : (Z.zModGtSub c k a₀).ringHomEqSupport ≤ c.ringHomEqSupport / ((k : ℝ) * a₀) := by
  rw [Z.mulIdentity_553]
  exact div_le_div_of_nonneg_right (Z.sumBoundLe c) (by positivity)

theorem toFLeSubmonoidEnd_2 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStepWithin y n) {w : R.F}
    (hw : dist w (Z.resInProof y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.ValuationLamCondition c x q ≤ Or) :
    (c.matrixLimUnder (toF g) y n - Or - 6 * radius (Z.submonoidEndHaveIPrime c)) / ((k : ℝ) * a₀) ≤ submonoidEnd.isIntegralToSubring x w (Z.zModGtSub c k a₀) := by
  have h1 := Z.toFLeSubmonoidEnd_3 c hg hgx hy hq
  have h2 := submonoidEnd.subLeDist (ξ := Z.submonoidEndHaveIPrime c) (s := x) (z := Z.resInProof y) (z' := w)
  have h3 : dist (Z.resInProof y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := RadialMetricAction.valueNonneg (Z.submonoidEndHaveIPrime c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.submonoidEndIdentity_11]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem toFLeSubmonoidEnd_4 (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStepWithin y n) {w : R.F}
    (hw : dist w (Z.resInProof y) ≤ 3) :
    (c.matrixLimUnder (toF g) y n - c.ringHomEqSupport - 6 * radius (Z.submonoidEndHaveIPrime c)) / ((k : ℝ) * a₀) ≤
      submonoidEnd.isIntegralToSubring x w (Z.zModGtSub c k a₀) - (Z.zModGtSub c k a₀).ringHomEqSupport := by
  have hb := Z.sumBound_42 c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.toFLeSubmonoidEnd_3 c hg hgx hy (le_refl (2 * n))
  have h2 := submonoidEnd.subLeDist (ξ := Z.submonoidEndHaveIPrime c) (s := x) (z := Z.resInProof y) (z' := w)
  have h3 : dist (Z.resInProof y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := RadialMetricAction.valueNonneg (Z.submonoidEndHaveIPrime c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.submonoidEndIdentity_11, Z.mulIdentity_553, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem matrixBound_95 {m : ℕ} (D : BinaryForms.Data M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, conePairing (D.z v) y) / ((k : ℝ) * a₀) ≤ conePairing (Z.zModGtSub D.saturatedFiltration k a₀) (submonoidEnd.coeffEqSupport (haveIPrime_2 P) (Z.resInProof y)) := by
  have h := Z.matrixBound_126 D y
  rw [zModGtSub, RadialMetricAction.matrixIdentity_4, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
