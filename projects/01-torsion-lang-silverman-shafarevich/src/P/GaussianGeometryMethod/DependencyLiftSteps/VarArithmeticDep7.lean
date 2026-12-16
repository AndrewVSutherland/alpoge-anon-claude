import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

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

private theorem powBoundInProof_309 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hq := hK.powStrictBound_2 60
  have h9Impl := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powStrictBound_2 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.powLeMul_9
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.valueNonneg_10
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3Impl : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have e4 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3Impl hq.le).trans e2

theorem varArithmeticDep_9 : DepConditionCondition_19 := by
  intro finishInProof A n ι _ _ K dep τ a hK _ T T' U U' ϱ realInProof_38 c c' hT
  have algebraMapGt := finishInProof K.S
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBound_3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      algebraMapGt.mono addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hLamBound_3⟩
  obtain ⟨hHTInProof_2, hHTInProof_3, hHTInProof⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hBsupBGt⟩ := K.S.bGt.box.sup T T' hTMembership_2 hHTInProof_2
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.powStrictBound_2 60
    positivity
  have hX : 4 - A.asIdealEqP T - A.asIdealEqP T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hcountImpl := powBoundInProof_309 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.asIdealEqP T - A.asIdealEqP T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hAndIdentity_2 := algebraMapGt.and (algebraMapGt.and addMembership hHTInProof) (algebraMapGt.hMulGt bsup hsum hε)
  have hAndIdentity := algebraMapGt.and (algebraMapGt.and addMembership hHTInProof) (algebraMapGt.hMulGt hBsupBGt hsum hε)
  refine ⟨⟨SubmoduleMaskElimMaskData.submoduleSystemSup hTMembership_2 hHTInProof_2, ?_, algebraMapGt.mono hAndIdentity_2 count fun P _ hP E hE => ?_⟩,
    ⟨SubmoduleMaskElimMaskData.submoduleSystemInf hTMembership_2 hHTInProof_2, ?_, algebraMapGt.mono hAndIdentity count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [addBound_39 (A.polynomialIdentity P T) (A.polynomialIdentity P T') (U P E) (U' P E),
      RealValuedLattice.relBound_4 (A.polynomialIdentity P (T ⊔ T')) (A.polynomialIdentity P T ⊔ A.polynomialIdentity P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [addBound_31 (A.polynomialIdentity P T) (A.polynomialIdentity P T') (U P E) (U' P E),
      RealValuedLattice.relBound_4 (A.polynomialIdentity P (T ⊓ T')) (A.polynomialIdentity P T ⊓ A.polynomialIdentity P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
