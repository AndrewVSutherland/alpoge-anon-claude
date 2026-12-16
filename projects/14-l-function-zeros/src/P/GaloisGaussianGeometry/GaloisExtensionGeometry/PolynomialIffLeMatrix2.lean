module

public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ExtDense
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AtTopHQCondition
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.MatrixEqCard

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.ExtContinuousDistTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distBound_16 (h : Ext L) (z : h.W.M.F) : radius (polynomialIff z) ≤ radius z := by
  obtain ⟨-, hip, -⟩ := projIdentity (isClosedInProof_2 (X := h.W.M.F)).1 (isClosedInProof_2 (X := h.W.M.F)).2 z
  have hMatrixIdentity_9 : conePairing z (polynomialIff z) = radius (polynomialIff z) ^ 2 := hip
  have h1 := (abs_le.1 (matrixLeMul z (polynomialIff z))).2
  have ha : 0 ≤ radius (polynomialIff z) := dist_nonneg
  have hb : 0 ≤ radius z := dist_nonneg
  nlinarith

theorem disjointImage {I J : Finset MixedAlphabetIndex} (hJImpl : AtTopHQCondition J) : Disjoint (I.image (MixedAlphabetIndex.supIdentity 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn realInProof_56
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact hJImpl _ realInProof_56 m rfl

theorem matrixIdentity_1245 (h : Ext L) {I J : Finset MixedAlphabetIndex} (hJImpl : AtTopHQCondition J) {y z : h.W.M.F}
    (hy : RenamingDisjointCondition I y) (hz : RenamingDisjointCondition J z) :
    conePairing ((inlInProof_7 h).φ y) z = conePairing (polynomialIff y) (polynomialIff z) := by
  obtain ⟨g, hg⟩ := (inlInProof_7 h).spec I
  have hc : RenamingDisjointCondition (I.image (MixedAlphabetIndex.supIdentity 0)) ((inlInProof_7 h).φ y) := imageSupIdentity (denseInProof_6 h) hy
  rw [(h.infinitePlaceEqZero _ J (disjointImage hJImpl) _ _ z z hc hc hz hz).2.1, hg y hy, (polynomialIffIdentity g y).1]

theorem yMemClosure (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | SubmoduleMatrixSubmoduleSize_2 y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := FinsumEqSumOfFintypeExtTheory.distLtSubmoduleSystem h y hε
  exact ⟨y', ⟨I, moveIdentity_3 fun t => FiniteMassSubmoduleSystem.aMembership_7 (hw t)⟩, hd⟩

theorem polynomialIffLeMatrix (h : Ext L) {z : h.W.M.F} {J : Finset MixedAlphabetIndex} (hJImpl : AtTopHQCondition J) (hzJ : RenamingDisjointCondition J z)
    (y : h.W.M.F) : -(radius (polynomialIff y) * radius z) ≤ conePairing ((inlInProof_7 h).φ y) z := by
  have h1 : Continuous (inlInProof_7 h).φ := (FiniteMassSubmoduleSystem.isometryCone (renameEqCoeff (denseInProof_6 h))
    (fun A => artinLSeries_27 (denseInProof_6 h) Unit A)).continuous
  have h2 : Continuous (polynomialIff : h.W.M.F → h.W.M.F) :=
    (IsCompleteCAT0.lipschitzWithProj ((isClosedInProof_2 (X := h.W.M.F)).1.projIdentitySmul (isClosedInProof_2 (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => conePairing ((inlInProof_7 h).φ y) z + radius (polynomialIff y) * radius z :=
    (continuousGtMatrix.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ conePairing ((inlInProof_7 h).φ y) z + radius (polynomialIff y) * radius z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | SubmoduleMatrixSubmoduleSize_2 y} ⊆
      {y : h.W.M.F | 0 ≤ conePairing ((inlInProof_7 h).φ y) z + radius (polynomialIff y) * radius z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [matrixIdentity_1245 h hJImpl hI hzJ]
    have e1 := (abs_le.1 (matrixLeMul (polynomialIff y) (polynomialIff z))).1
    have e2 := distBound_16 h z
    have e3Impl : 0 ≤ radius (polynomialIff y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (yMemClosure h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end ArtinLSeries.PlaceApproximation.ExtContinuousDistTheory
