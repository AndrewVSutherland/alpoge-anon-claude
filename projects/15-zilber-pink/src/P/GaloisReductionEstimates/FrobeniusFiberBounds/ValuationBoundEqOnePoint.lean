module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem updateIdentity_3 (a b : ℕ) (s : OnePoint K) :
    (Frobenius.ofPerfectRing K p).up (a + b) s = (Frobenius.ofPerfectRing K p).up a ((Frobenius.ofPerfectRing K p).up b s) := by
  unfold Frobenius.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem onePointIdentity_2 (s : OnePoint K) : (Frobenius.ofPerfectRing K p).up 0 s = s := by
  simp [Frobenius.up]

theorem valuationBoundEqP : (Frobenius.ofPerfectRing K p).q = p := by
  rfl

variable (j : ℕ)

theorem submonoidEndValuationBound_6 (ξ : MonotoneCharZeroCondition p M) :
    ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ).matrixInProof_16 = ((Frobenius.ofPerfectRing K p).q : ENNReal) ^ j * ξ.matrixInProof_16 := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (submonoidEnd.matrixIdentity_252 ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem submonoidEndValuationBound_3 {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) : ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ).MatrixSubmonoidEndCondition := by
  simp only [submonoidEnd.MatrixSubmonoidEndCondition] at hξ ⊢
  rw [submonoidEndValuationBound_6]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem pullIdentity_2 {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) : ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ).ringHomEqSupport = ((Frobenius.ofPerfectRing K p).q : ℝ) ^ j * ξ.ringHomEqSupport := by
  simp only [submonoidEnd.ringHomEqSupport]
  rw [submonoidEndValuationBound_6, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem pullIdentity_3 (ξ : MonotoneCharZeroCondition p M) (s : OnePoint K) : ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ).ringHomBound s = ξ.ringHomBound ((Frobenius.ofPerfectRing K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, submonoidEnd.valuationBoundIdentity_15, ← updateIdentity_3, show 1 + j = j + 1 from add_comm 1 j]

theorem submonoidEndGe (ξ : MonotoneCharZeroCondition p M) (s : OnePoint K) (z : M.F) :
    submonoidEnd.isIntegralToSubring s ((((Frobenius.ofPerfectRing K p).q ^ j : ℕ) : ℝ≥0) • z) ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ) =
      ((Frobenius.ofPerfectRing K p).q : ℝ) ^ j * submonoidEnd.isIntegralToSubring ((Frobenius.ofPerfectRing K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((Frobenius.ofPerfectRing K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((Frobenius.ofPerfectRing K p).q : ℝ≥0) • ((((Frobenius.ofPerfectRing K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (submonoidEnd.matrixIdentity_252 ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ) ξ s
      ((((Frobenius.ofPerfectRing K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← updateIdentity_3]
    ring

theorem submonoidEndIdentity_30 (y : M.F) : submonoidEnd.valuationBound_3 (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) y) = submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) y := by
  apply submonoidEnd.submonoidEndStepEq
  intro s
  rw [submonoidEnd.valuationBoundIdentity_15, submonoidEnd.zIdentity_3, submonoidEnd.zIdentity_3]

theorem matrixSubmonoidEnd_2 (ξ : MonotoneCharZeroCondition p M) (y : M.F) : conePairing ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ) (submonoidEnd.coeffEqSupport _ y) = conePairing ξ (submonoidEnd.coeffEqSupport _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (submonoidEnd.matrixIdentity_252 ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) y)
      OnePoint.infty 0).1
    rw [submonoidEndIdentity_30] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem submonoidEndValuationBound_5 (ξ : MonotoneCharZeroCondition p M) : radius ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ) = radius ξ := by
  rw [← submonoidEnd.matrixIdentityMatrixEq ((submonoidEnd.valuationBound_3 (Λ := Frobenius.ofPerfectRing K p) (M := M))^[j] ξ) OnePoint.infty, pullIdentity_3, submonoidEnd.matrixIdentityMatrixEq]

theorem valuationBoundEqOnePoint_2 : (Frobenius.ofPerfectRing K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem valuationBoundEqOnePoint (a : K) : (Frobenius.ofPerfectRing K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [Frobenius.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (Frobenius.ofPerfectRing K p).apply_eq_pow _

end ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
