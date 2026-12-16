module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.RationalPointApproximation.PlaceApproximation.ValueEqZero
public import P.RationalPointApproximation.PlaceApproximation.MatrixLeMul
public import P.RationalPointApproximation.PlaceApproximation.DisjointUnionRight
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.RationalPointApproximation.PlaceApproximation.DisjointBiUnionLeftDisjoint
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace IndepCondition

theorem supportIdentity (U : IndepCondition h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      OrderDualCondition h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → subringPadicAlgCl h.toExt ρ o' z →
        conePairing (U.s.toExtInProof_2.polynomialIdentity y) (U.s.toExtInProof_2.polynomialIdentity z) ≤ γ + ρ * o' := by
  intro y u hyuImpl z hz hap o' ho' hrgImpl
  simp only [SingleLieSubalgebraCases, Set.mem_setOf_eq] at hyuImpl
  obtain ⟨-, -, i, g, distInProof_13, -⟩ := hyuImpl
  obtain ⟨z', hMonoLeMaxLeft_2, hMonoLeMaxLeft_4⟩ := hrgImpl
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, hJ0Impl, -, hA, hB⟩ := finsuppIdentity h.toExt hap g⁻¹ U.I₀
  obtain ⟨uInProof_2, -⟩ := hA y rfl
  have hLogLeZ_2 : RenamingDisjointCondition J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, radius (U.s.toExtInProof_2.polynomialIdentity w) = radius w := fun w => (U.s.toExtInProof_2.res.resIdentity_2 w).2
  have hip : ∀ a b : h.W.M.F,
      conePairing (U.s.toExtInProof_2.polynomialIdentity (k • a)) (U.s.toExtInProof_2.polynomialIdentity (k • b)) = conePairing (U.s.toExtInProof_2.polynomialIdentity a) (U.s.toExtInProof_2.polynomialIdentity b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, radius (U.s.toExtInProof_2.polynomialIdentity (k • w)) = radius (U.s.toExtInProof_2.polynomialIdentity w) := fun w => by
      rw [hnr, hnr, ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory.distSmulHgEq]
    unfold conePairing
    rw [hn, hn, U.s.toExtInProof_2.polynomialIdentityEqRes, U.s.toExtInProof_2.polynomialIdentityEqRes, _root_.dist_smul]
  have hDistEqBy_48 : dist (k • y) (U.hMap_8 i).1 ≤ U.θ := by
    rw [uInProof_2]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.isOpenMemTarget i).1
    calc dist (g⁻¹ • y) (U.hMap_8 i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.hMap_8 i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : radius (k • z) ≤ ρ := by rw [ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory.distSmulHgEq]; exact hz.2
  have matrixMembership_3 : conePairing (U.s.toExtInProof_2.polynomialIdentity (k • y)) (U.s.toExtInProof_2.polynomialIdentity (k • z)) ≤
      conePairing (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) (U.s.toExtInProof_2.polynomialIdentity (k • z)) + ρ * U.θ := by
    have h1 := matrixLeDist_2 (U.s.toExtInProof_2.polynomialIdentity (k • z)) (U.s.toExtInProof_2.polynomialIdentity (k • y)) (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1)
    rw [matrixIdentity (U.s.toExtInProof_2.polynomialIdentity (k • z)) (U.s.toExtInProof_2.polynomialIdentity (k • y)),
      matrixIdentity (U.s.toExtInProof_2.polynomialIdentity (k • z)) (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1), hnr] at h1
    have hd := U.s.toExtInProof_2.res.distBound_9 (k • y) (U.hMap_8 i).1
    have h3 : radius (k • z) * dist (U.s.toExtInProof_2.polynomialIdentity (k • y)) (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans hDistEqBy_48) dist_nonneg hρ
    linarith [le_abs_self (conePairing (U.s.toExtInProof_2.polynomialIdentity (k • y)) (U.s.toExtInProof_2.polynomialIdentity (k • z)) -
      conePairing (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) (U.s.toExtInProof_2.polynomialIdentity (k • z)))]
  have hR' : StepCondition (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.stepCondition_9 h.toExt k hMonoLeMaxLeft_2
  have hd2Impl : dist (k • z) ((k • z).truncate ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).truncate ρ.toNNReal) ≤ dist (k • z) (k • z') := distBound_41 _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := hMonoLeMaxLeft_4
  have withBotRecBotCoe : conePairing (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) (U.s.toExtInProof_2.polynomialIdentity (k • z)) ≤
      conePairing (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) (U.s.toExtInProof_2.polynomialIdentity ((k • z).truncate ρ.toNNReal)) + ρ * o' := by
    have h1 := matrixLeDist (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) (U.s.toExtInProof_2.polynomialIdentity (k • z))
      (U.s.toExtInProof_2.polynomialIdentity ((k • z).truncate ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.toExtInProof_2.res.distBound_9 (k • z) ((k • z).truncate ρ.toNNReal)
    have h3 : radius (U.hMap_8 i).1 * dist (U.s.toExtInProof_2.polynomialIdentity (k • z)) (U.s.toExtInProof_2.polynomialIdentity ((k • z).truncate ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans hd2Impl) dist_nonneg hρ
    linarith
  have spanUniv_33 : (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1).firstMoment = 0 := by
    rw [(U.s.toExtInProof_2.res.resIdentity_2 _).1]
    exact IsGaloisREqTheory.valueEqZero_491 U i
  have hToNNRealIdentity_13 : RenamingDisjointCondition J ((k • z).truncate ρ.toNNReal) := disjointUnionRight hLogLeZ_2 _
  have haveIFinite : conePairing (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1) (U.s.toExtInProof_2.polynomialIdentity ((k • z).truncate ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine IsGaloisREqTheory.matrixLeMul_11 hρ ?_ spanUniv_33 fun a => ?_
    · show StepCondition (U.s.toExtInProof_2.res.resInProof ((k • z).truncate ρ.toNNReal)) ρ
      rw [U.s.toExtInProof_2.res.resIdentity_10]
      have h1 := stepCondition_2 ρ.toNNReal (U.s.toExtInProof_2.res.resInProof (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show conePairing _ (L2Filtration.ofLatticeElement ((U.s.toExtInProof_2.res.resInProof ((k • z).truncate ρ.toNNReal)).step a)).shiftByNegFirstMoment ≤ _
      rw [U.s.toExtInProof_2.res.resEqRed]
      have h1 := IsGaloisREqTheory.matrixBound_142 U i hJ0Impl.symm hToNNRealIdentity_13 a
      rwa [L2Filtration.shiftByNegFirstMoment, L2Filtration.matrixIdentity_33, spanUniv_33, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.hValuePos_15.le
  calc conePairing (U.s.toExtInProof_2.polynomialIdentity y) (U.s.toExtInProof_2.polynomialIdentity z) = conePairing (U.s.toExtInProof_2.polynomialIdentity (k • y)) (U.s.toExtInProof_2.polynomialIdentity (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end IndepCondition

end ArtinLSeries.PlaceApproximation
