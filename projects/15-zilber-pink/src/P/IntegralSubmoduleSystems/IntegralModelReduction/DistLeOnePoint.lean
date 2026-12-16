module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationLamCondition
public import P.IntegralSubmoduleSystems.IntegralModelReduction.StepLeOnePoint
public import P.IntegralSubmoduleSystems.IntegralModelReduction.DistLeStep
public import P.IntegralSubmoduleSystems.IntegralModelReduction.MulBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem valueNonneg_187 (𝔟 : SaturatedFamily M) (s : O) (E : ℝ) : 0 ≤ B.relGrpOver_3 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem distLeOnePoint {ι : O →+* AlgebraicClosureZMod P} {ValuationSubringOverCondition : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)} (Z : DepSubalgebraEndDegreeDepData B ι ValuationSubringOverCondition) {k : ℕ} (D : Data M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (hIdealGtElim : u - u' ∈ 𝔓)
    (hu : D.subalgebraMvPolynomial (algebraMap O 𝔽 u, 1)) (hu' : D.subalgebraMvPolynomial (algebraMap O 𝔽 u', 1)) :
    dist (B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 u, 1)).shiftByNegFirstMoment))
        (B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 u', 1)).shiftByNegFirstMoment)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.ValuationLamCondition D.saturatedFiltration ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.stepLeOnePoint Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set submoduleMvPowerSeries : ℝ := Z.ValuationLamCondition D.saturatedFiltration ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q with hHz
  set I : ℝ := ∫ a, B.relGrpOver_3 (D.saturatedFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set Bd : ℝ := (4 * q ^ 2 * D.sumR + 2 * ((R₀ + 1 : ℕ) : ℝ) * submoduleMvPowerSeries) / q with hBd
  set S : ℝ := 4 * R₀ + 2 * Bd / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.valueNonneg_187 _ _ _
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ Bd := le_trans hI0 hi
    positivity
  have hSubringGtMvPolynomial : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.subalgebraMvPolynomial (algebraMap O 𝔽 t, 1) →
      dist (B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 t, 1)).shiftByNegFirstMoment))
        (B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 s, 1)).shiftByNegFirstMoment)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.distLeStep D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ hSubringGtMvPolynomial) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ hIdealGtElim (Ideal.mul_mem_right _ _ hSubringGtMvPolynomial)) hu'
  set mulEqOneCommIsNilpotent := B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 u, 1)).shiftByNegFirstMoment)
  set algebraMapInProof_197 := B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 u', 1)).shiftByNegFirstMoment)
  set xs := B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 s, 1)).shiftByNegFirstMoment)
  have htriImpl : dist mulEqOneCommIsNilpotent algebraMapInProof_197 ≤ dist mulEqOneCommIsNilpotent xs + dist algebraMapInProof_197 xs := by
    simpa [dist_comm xs algebraMapInProof_197] using dist_triangle mulEqOneCommIsNilpotent xs algebraMapInProof_197
  have hsq : dist mulEqOneCommIsNilpotent algebraMapInProof_197 ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := mulEqOneCommIsNilpotent) (y := xs)
    have hb := dist_nonneg (x := algebraMapInProof_197) (y := xs)
    have h0 := dist_nonneg (x := mulEqOneCommIsNilpotent) (y := algebraMapInProof_197)
    nlinarith [sq_nonneg (dist mulEqOneCommIsNilpotent xs - dist algebraMapInProof_197 xs)]
  refine le_trans hsq ?_
  have hCardLeR : (D.sumR : ℝ) ≤ k * R₀ := by exact_mod_cast mulBoundInProof_11 D hR
  have hsplit : 2 * Bd / k = 8 * q * D.sumR / k + 4 * (R₀ + 1) * submoduleMvPowerSeries / (q * k) := by
    rw [hBd]; push_cast; field_simp; ring
  have h8Impl : 8 * q * (D.sumR : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ hkInProof]; nlinarith
  have hR0Impl : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end PairCondition
end ZeroFreeHalfPlane.Field
