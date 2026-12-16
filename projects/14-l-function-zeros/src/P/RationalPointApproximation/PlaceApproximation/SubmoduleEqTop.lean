module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace IndepCondition

private theorem indepConditionEq_7 (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : (g • x).firstMoment = x.firstMoment := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq]

private theorem valueEqZero_1014 (g : renamingGroup MixedAlphabetIndex) : g • (0 : h.W.M.F) = 0 := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.existsFilter]

private theorem distConvLhsEq (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : radius (g • x) = radius x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← valueEqZero_1014 (h := h) g]
  exact _root_.dist_smul g x 0

private theorem indepConditionEq_4 (g : renamingGroup MixedAlphabetIndex) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq_2]

private theorem inlEqCone (x : h.W.M.F) : (inlInProof_7 h.toExt).φ x =
    FiniteMassSubmoduleSystem.mapFiltration (renameEqCoeff (denseInProof_6 h.toExt)) (fun B => artinLSeries_27 (denseInProof_6 h.toExt) Unit B) x := rfl

private theorem inlIdentity_48 (x : h.W.M.F) : ((inlInProof_7 h.toExt).φ x).firstMoment = x.firstMoment := by
  rw [inlEqCone]
  exact ResidueGeometry.coneIdentity_5 _ _ x

private theorem distIdentity_88 (x x' : h.W.M.F) :
    dist ((inlInProof_7 h.toExt).φ x) ((inlInProof_7 h.toExt).φ x') = dist x x' := by
  rw [inlEqCone, inlEqCone]
  exact (FiniteMassSubmoduleSystem.isometryCone _ _).dist_eq x x'

private theorem inlIdentity_42 (x : h.W.M.F) : radius ((inlInProof_7 h.toExt).φ x) = radius x := by
  rw [inlEqCone]
  exact ResidueGeometry.coneIdentity_4 _ _ x

private theorem inlIdentity_37 (x x' : h.W.M.F) :
    (inlInProof_7 h.toExt).φ (x ⊞₂ x') = (inlInProof_7 h.toExt).φ x ⊞₂ (inlInProof_7 h.toExt).φ x' := by
  rw [inlEqCone, inlEqCone, inlEqCone]
  exact FiniteMassSubmoduleSystem.coneIdentity _ _ x x'

private theorem inlEqSupIdentity (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) :
    (inlInProof_7 h.toExt).φ (g • x) = supIdentity g • (inlInProof_7 h.toExt).φ x :=
  coneEqSupIdentity (denseInProof_6 h.toExt) g x

private theorem pairConditionIdentity_3 (g : renamingGroup MixedAlphabetIndex) {Λ : (h.detEqFromCols p).T.toLatticeSystem.X} (hΛ : (h.aevalEqValuationSubring p).shiftBoundSubtype g Λ = Λ)
    (x : h.W.M.F) (n : (h.detEqFromCols p).T.toLatticeSystem.X) :
    (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 Λ (g • x) ((h.aevalEqValuationSubring p).shiftBoundSubtype g n) =
      (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 Λ x n := by
  have e1 := TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p g x n
  have e2 := TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p g x Λ
  rw [hΛ] at e2
  show (h.surjectiveIffValuation p).b (g • x) ((h.aevalEqValuationSubring p).shiftBoundSubtype g n) - (h.surjectiveIffValuation p).b (g • x) Λ =
    (h.surjectiveIffValuation p).b x n - (h.surjectiveIffValuation p).b x Λ
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, e1, e2]

private theorem integralIdentityIdentity_41 (g : renamingGroup MixedAlphabetIndex) (n : (h.detEqFromCols p).T.toLatticeSystem.X) :
    (h.detEqFromCols p).surjectiveIffValuation.integralIdentity ((h.aevalEqValuationSubring p).shiftBoundSubtype g n) = (h.detEqFromCols p).surjectiveIffValuation.integralIdentity n :=
  (h.aevalEqValuationSubring p).integralIdentity g n.pt.2

private theorem supIdentityIdentity_35 (s : MvPolynomialSmallAevalIsLeftData h p) (g : renamingGroup MixedAlphabetIndex) : (h.aevalEqValuationSubring p).shiftBoundSubtype (supIdentity g) s.mvPolynomialEqAeval = s.mvPolynomialEqAeval :=
  L2Point.ext (Subtype.ext (s.aevalEqU g))

private theorem subtypeEqInProof_4 (s : MvPolynomialSmallAevalIsLeftData h p) : algebraicIndependentEqZero s.elimMemRange.2 L2Point.o = s.mvPolynomialEqAeval :=
  L2Point.ext (Subtype.ext (subtypeEqClosedEq s.elimMemRange.2))

private theorem integralIdentityEqZero_7 (s : MvPolynomialSmallAevalIsLeftData h p) {m : s.toExtInProof_2.X} (hm : s.toExtInProof_2.integralIdentity m = 0) :
    (h.detEqFromCols p).surjectiveIffValuation.integralIdentity (algebraicIndependentEqZero s.elimMemRange.2 m) = 0 := by
  have h0 : (h.detEqFromCols p).T.toLatticeSystem.logIndex s.mvPolynomialEqAeval.pt.1 = 0 := s.elimMemRange.1
  have hm' : ((h.detEqFromCols p).T.isTranscendenceBasisInProof s.mvPolynomialEqAeval.pt.1 s.elimMemRange.2).toLatticeSystem.logIndex m.pt.1 = 0 := hm
  rw [integralIdentityIdentity_12 s.elimMemRange.2 m.pt.2, h0] at hm'
  have e : (h.detEqFromCols p).T.toLatticeSystem.logIndex (algebraicIndependentEqZero s.elimMemRange.2 m).pt.1 = (h.detEqFromCols p).T.toLatticeSystem.logIndex m.pt.1 :=
    congrArg (h.detEqFromCols p).T.toLatticeSystem.logIndex (subtypeEqInProof s.elimMemRange.2 m)
  exact e.trans (by simpa using hm')

private theorem subLeValuationSubring {𝔏 X : Type*} [CompleteRankLattice 𝔏] [MetricSpace X] (S : MetricSpaceStepConditionConcaveOn 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : L2Filtration 𝔏} (ha : CardFilterCondition a) (ha' : CardFilterCondition a') :
    |S.mvPolynomialInProof_4 Λ a M - S.mvPolynomialInProof_4 Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.subLeDist_3 M hM Λ hΛ a a' ha ha'
  unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4
  convert e using 2
  ring

private theorem existsNilCons_3 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I x) :
    ∃ J₀ : Finset MixedAlphabetIndex, ∀ x ∈ l, RenamingDisjointCondition J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, hJImpl⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (hJImpl x hx).mono Finset.subset_union_right

theorem submoduleEqTop (U : IndepCondition h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      OrderDualCondition h.toExt {y} {z} → ∀ m : U.s.toExtInProof_2.X, U.s.toExtInProof_2.integralIdentity m = 0 → dist m L2Point.o ≤ A * ρ →
        U.s.toExtInProof_2.b y m + U.s.toExtInProof_2.b z m - A * γ ≤ U.s.toExtInProof_2.b (y ⊞₂ z) m := by
  intro y u hyuImpl z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := hyuImpl
  set S := PairCondition.subInProof_54 (h.detEqFromCols p) with hS
  set φ := (inlInProof_7 h.toExt).φ with hφ
  obtain ⟨k, I, J, hFinsuppIdentityToExt, -, hkA, hKLePow⟩ := finsuppIdentity h.toExt hyz g⁻¹ U.I₀
  have uInProof_2 : k • y = g⁻¹ • y := (hkA y rfl).1
  have hLogLeZ_2 : RenamingDisjointCondition J (k • z) := hKLePow z rfl
  obtain ⟨J₀, hJ₀⟩ := existsNilCons_3 U.s.logDetEqMax
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.signIdentity x hx; ⟨I', hI'⟩)
  obtain ⟨σ, hToExt_14, hyyInProof, labOfApply, hToExt_26, -, hSigEqMulLeMulOfNonnegRight⟩ := existsSubgroupEquivInl U.s J₀ hJ₀ hFinsuppIdentityToExt.symm
  set Λ := U.s.mvPolynomialEqAeval with expInProof_162
  set M := (h.aevalEqValuationSubring p).shiftBoundSubtype σ ((h.aevalEqValuationSubring p).shiftBoundSubtype (supIdentity k) (algebraicIndependentEqZero U.s.elimMemRange.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.toExtInProof_2.b x m = S.mvPolynomialInProof_4 Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.toExtEqPairCondition x hm, hM, pairConditionIdentity_3 σ hToExt_14, hφ, inlEqSupIdentity, pairConditionIdentity_3 (supIdentity k) (supIdentityIdentity_35 U.s k)]
  have hMLeZ : M ∈ S.Z := by
    show (h.detEqFromCols p).surjectiveIffValuation.integralIdentity M = 0
    rw [hM, integralIdentityIdentity_41, integralIdentityIdentity_41]
    exact integralIdentityEqZero_7 U.s hm
  have hENNRealEqBy_4 : Λ ∈ S.BsImpl := U.s.elimMemRange
  have hHZInclusionIdentity : Λ ∈ S.Z := S.hZInclusion hENNRealEqBy_4
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (algebraicIndependentEqZero U.s.elimMemRange.2 m) Λ := by
      calc dist M Λ = dist ((h.aevalEqValuationSubring p).shiftBoundSubtype σ ((h.aevalEqValuationSubring p).shiftBoundSubtype (supIdentity k) (algebraicIndependentEqZero U.s.elimMemRange.2 m)))
            ((h.aevalEqValuationSubring p).shiftBoundSubtype σ ((h.aevalEqValuationSubring p).shiftBoundSubtype (supIdentity k) Λ)) := by rw [supIdentityIdentity_35 U.s k, hToExt_14]
        _ = dist (algebraicIndependentEqZero U.s.elimMemRange.2 m) Λ := by
          rw [((h.aevalEqValuationSubring p).isometryInProof_3 σ).dist_eq, ((h.aevalEqValuationSubring p).isometryInProof_3 (supIdentity k)).dist_eq]
    have e2 : dist (algebraicIndependentEqZero U.s.elimMemRange.2 m) Λ = dist m L2Point.o := by
      calc dist (algebraicIndependentEqZero U.s.elimMemRange.2 m) Λ = dist (algebraicIndependentEqZero U.s.elimMemRange.2 m) (algebraicIndependentEqZero U.s.elimMemRange.2 L2Point.o) := by
            rw [subtypeEqInProof_4 U.s]
        _ = dist m L2Point.o := (algebraicIndependentEqZero U.s.elimMemRange.2).dist_eq m L2Point.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.hMap_8 i).1 with hy₁
  have hMemIdentity_2 : y₁ ∈ U.Y := (U.mem i).1
  have hToExt_11 : CardFilterCondition y₁ := (U.polynomialMvPolynomial_10.1 y₁ hMemIdentity_2).1
  set ContainsSpecialLinearPtsCondition := σ • φ (k • y) with hY0Impl
  set SubalgebraAddBoundMatrixIdentityData := σ • φ (k • z) with hZ0
  have hByIdentity_429 : CardFilterCondition ContainsSpecialLinearPtsCondition := by
    show ContainsSpecialLinearPtsCondition.firstMoment = 0
    rw [hY0Impl, indepConditionEq_7, inlIdentity_48, indepConditionEq_7]
    exact hy0
  have hToExt_12 : SubalgebraAddBoundMatrixIdentityData.firstMoment = 0 := by
    rw [hZ0, indepConditionEq_7, inlIdentity_48, indepConditionEq_7]
    exact hz.1
  have hByIdentity_610 : radius SubalgebraAddBoundMatrixIdentityData ≤ ρ := by
    rw [hZ0, distConvLhsEq, inlIdentity_42, distConvLhsEq]
    exact hz.2
  have hToExt_9 : RenamingDisjointCondition labOfApply SubalgebraAddBoundMatrixIdentityData := hSigEqMulLeMulOfNonnegRight (k • z) hLogLeZ_2
  obtain ⟨kInProof_2, hDistBoundToExt_12, hDistBoundToExt_9, hDistBoundToExt_13, hDistBoundToExt_14⟩ := distBound_29 h.toExt hToExt_12 hToExt_9 U.hValuePos_15
  have hAddEqBy_218 : radius kInProof_2 ≤ ρ + U.θ := by
    have := dist_triangle kInProof_2 SubalgebraAddBoundMatrixIdentityData 0
    have e : radius kInProof_2 = dist kInProof_2 0 := rfl
    have e' : radius SubalgebraAddBoundMatrixIdentityData = dist SubalgebraAddBoundMatrixIdentityData 0 := rfl
    rw [dist_comm] at hDistBoundToExt_14
    linarith
  have htzImpl : U.t • kInProof_2 ∈ artinLSeries_12 h.toExt U.r' := by
    refine ⟨MetricSpaceStepConditionConcaveOn.unfoldMulIdentity hDistBoundToExt_12 U.t, ?_, ?_, labOfApply, hToExt_26, ?_⟩
    · obtain ⟨a, ha⟩ := hDistBoundToExt_9
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [RadialMetricAction.valuationIdentity_3]
      calc (U.t : ℝ) * radius kInProof_2 ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left hAddEqBy_218 U.t.2
        _ ≤ U.r' := U.wLeV
    · intro g' I' hg' hd
      have e := hDistBoundToExt_13 g' I' hg' hd
      rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
      rw [GaussianGeometry.subgroupEquivNatAbsEq, e]
  have hsup := MetricSpaceStepConditionConcaveOn.DerivationIntermediateFieldCondition.submoduleEqTop S hENNRealEqBy_4 U.intermediateFieldAlgebraicNumbers U.polynomialMvPolynomial_10 U.adm hMemIdentity_2 hDistBoundToExt_12 hDistBoundToExt_9 U.valuePos_5 htzImpl hMLeZ
  have hdy : dist ContainsSpecialLinearPtsCondition y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := hyyInProof (U.hMap_8 i).1 (U.overLine i).1
    rw [hY0Impl, ← hfix, _root_.dist_smul, hy₁, distIdentity_88, uInProof_2]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.hMap_8 i).1
    have e3Impl := (U.isOpenMemTarget i).1
    rw [dist_comm (U.hMap_8 i).1] at e3Impl
    linarith
  have hDistStrictBound : dist SubalgebraAddBoundMatrixIdentityData kInProof_2 ≤ U.θ := hDistBoundToExt_14
  have hdb : dist (ContainsSpecialLinearPtsCondition ⊞₂ SubalgebraAddBoundMatrixIdentityData) (y₁ ⊞₂ kInProof_2) ≤ 2 * U.θ := by
    have := distBound ContainsSpecialLinearPtsCondition SubalgebraAddBoundMatrixIdentityData y₁ kInProof_2
    linarith
  have prodMulDistribHprod : σ • φ (k • (y ⊞₂ z)) = ContainsSpecialLinearPtsCondition ⊞₂ SubalgebraAddBoundMatrixIdentityData := by
    rw [indepConditionEq_4, hφ, inlIdentity_37, indepConditionEq_4]
  have hByIdentity_401 : CardFilterCondition (ContainsSpecialLinearPtsCondition ⊞₂ SubalgebraAddBoundMatrixIdentityData) := by
    show (ContainsSpecialLinearPtsCondition ⊞₂ SubalgebraAddBoundMatrixIdentityData).firstMoment = 0
    rw [L2Filtration.addIdentity, hByIdentity_429, hToExt_12, add_zero]
  have hByIdentity_609 : CardFilterCondition (y₁ ⊞₂ kInProof_2) := by
    show (y₁ ⊞₂ kInProof_2).firstMoment = 0
    rw [L2Filtration.addIdentity, hToExt_11, hDistBoundToExt_12, add_zero]
  have l1 := subLeValuationSubring S hHZInclusionIdentity hMLeZ hByIdentity_429 hToExt_11
  have l2Impl := subLeValuationSubring S hHZInclusionIdentity hMLeZ hToExt_12 hDistBoundToExt_12
  have expLeNorm := subLeValuationSubring S hHZInclusionIdentity hMLeZ hByIdentity_609 hByIdentity_401
  rw [dist_comm] at expLeNorm
  rw [hb y, hb z, hb (y ⊞₂ z), prodMulDistribHprod]
  have hθ := U.hValuePos_15
  have hMulEqMulLeMul_3 : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist ContainsSpecialLinearPtsCondition y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have prodEqMul : dist SubalgebraAddBoundMatrixIdentityData kInProof_2 * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hDistStrictBound hD hD0 hθ.le
  have maxLeMaxRightMap : dist (ContainsSpecialLinearPtsCondition ⊞₂ SubalgebraAddBoundMatrixIdentityData) (y₁ ⊞₂ kInProof_2) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.valuePos_5; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 l2Impl).2
  have a3 := (abs_le.1 expLeNorm).2
  nlinarith [mul_nonneg hθ.le hMulEqMulLeMul_3]

end IndepCondition

end ArtinLSeries.PlaceApproximation
