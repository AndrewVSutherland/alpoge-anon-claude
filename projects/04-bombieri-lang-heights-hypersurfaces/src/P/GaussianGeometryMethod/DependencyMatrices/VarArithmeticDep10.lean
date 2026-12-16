import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊔ a') (b ⊔ b') ≤ RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a' b' := by
  have right := RealValuedLattice.relIdentityAddLeAddLe_2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RealValuedLattice.relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a b a']

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊓ a') (b ⊓ b') ≤ RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a' b' := by
  have right := RealValuedLattice.relIdentityAddLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RealValuedLattice.relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a b a']

private theorem powBoundInProof_309 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : RealDepData d n} (hK : K.LamLowDepData) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  have hq := hK.powStrictBound_2 60
  have h9Impl := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powStrictBound_2 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.lamBinEntropy_2.2.2.trans e1)
  have e3Impl : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3Impl hq.le).trans e2

theorem varArithmeticDep_9 : DepConditionCondition_19 := by
  intro varArithmetic A d n ι _ _ K dep τ a hK _ T T' U U' ϱ realInProof_38 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, hMonoBoth, -⟩ := varArithmetic.leAddRightGood
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := varArithmetic.steps
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBound_3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hLamBound_3⟩⟩
  obtain ⟨hHTInProof_2, hHTInProof_3, hHTInProof⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' hTMembership_2 hHTInProof_2
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (ArithmeticProofFramework.AddNeTopToRealLeAddTheory.summableGtLog_3 d hTMembership_2 hHTInProof_2).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold BoundCondition.primesLog_3 at hi
    calc ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.localJoinDefect P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have idealMvPowerSeries_4 := hMonoBoth K.S (fun P => A.localJoinDefect P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.powStrictBound_2 60; positivity) hsum
  have hBothIdentity := both K.S _ _ _ _ (both K.S _ _ _ _ addMembership hHTInProof) idealMvPowerSeries_4
  have hcountImpl := powBoundInProof_309 hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨ArithmeticGaussianGeometry.submoduleSystemSup hTMembership_2 hHTInProof_2, ?_, mono K.S _ _ _ _ hBothIdentity count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨ArithmeticGaussianGeometry.submoduleSystemInf hTMembership_2 hHTInProof_2, ?_, mono K.S _ _ _ _ hBothIdentity count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' hTMembership_2 hHTInProof_2).1
    have s := addBound_39 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [RealValuedLattice.relBound_4 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' hTMembership_2 hHTInProof_2).2
    have s := addBound_31 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [RealValuedLattice.relBound_4 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end Arithmetic.E.RuleSystemTransfer
