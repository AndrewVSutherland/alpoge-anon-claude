module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem matrixBound_154 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : renamingGroup MixedAlphabetIndex) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (hyuImpl : (y, u) ∈ 𝒢) (minpolyInProof_4 : IsPolarToInvariants y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : MixedSampleSpace → Γ} {T' : MixedSampleSpace → Δ}
    (hT : IsUniformLocal (pairVariables T T')) (submoduleMatrix_214 : IsFixedByStabilizer T y) (submoduleMatrix_216 : IsFixedByStabilizer T' z) (hz : z.firstMoment = 0) (v : S.R.F) (hvImpl : IsFixedByStabilizer T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hAddLeFoldl : 2 * N * (radius y + radius z) ≤ ρ)
    (natAddInProof_5 : subringPadicAlgCl h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (toExtInProof_20 : subringPadicAlgCl h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    conePairing (S.polynomialIdentity (y ⊞₂ z)) v ≤ conePairing (S.polynomialIdentity z) v + radius v * (radius y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := DependsOnIndATheory.pairwiseGtDisjoint (IsDenseEqvTheory_2.indepInProof_6 hT)
  have hy' : RenamingDisjointCondition I (g • y) := (submoduleMatrix_214.smul g).renamingZIdentity hI
  have hz' : RenamingDisjointCondition I' (g • z) := (submoduleMatrix_216.smul g).renamingZIdentity hI'
  have hv' : RenamingDisjointCondition I' (g • v) := (hvImpl.smul g).renamingZIdentity hI'
  have hRLeG : ∀ {r o : ℝ} {x : h.W.M.F}, subringPadicAlgCl h.toExt r o x → subringPadicAlgCl h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [GaussianGeometry.arithmeticActionLeftMulMatrix h.W]; exact IntegralNonposBasicTheory.stepCondition_9 h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have mulRightInProof : (g • z).firstMoment = 0 := by rw [GaussianGeometry.arithmeticActionLeftMulMatrix h.W, GaussianGeometry.subgroupEquivMatrixEq]; exact hz
  have hValuationLeOne : radius (g • v) = radius v := by
    unfold radius
    conv_lhs => rw [← valueEqZero_4 (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := SqrtDivSelfStripTheory.zModLePow_6 S hS h𝒢 (h𝒢 g y u hyuImpl) (minpolyInProof_4.g g) hd hy' hz' (g • v) hv' mulRightInProof N hN hγ
    (by rw [PeelDisjointOfSubsetRightTheory.distSmulHgEq, PeelDisjointOfSubsetRightTheory.distSmulHgEq]; exact hAddLeFoldl) (hRLeG natAddInProof_5) (hRLeG toExtInProof_20)
  rw [← isometrySmulLipschitzWithEq, polynomialIdentityEqRes S, polynomialIdentityEqRes S, matrixIdentity_11, matrixIdentity_11, hValuationLeOne, PeelDisjointOfSubsetRightTheory.distSmulHgEq] at key
  exact key

end ArtinLSeries.LamDenseIsDenseLamData
