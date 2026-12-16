module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.GaloisResidueFamilies.GaloisStepSchedules.ExistsToExtValuationSubring

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure LocalResolutionDataLabAlgebraMapData (E : LocalResolutionData L) (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L) (c : ℕ) where
  lab : ℕ → (L ≃ₐ[ℚ] L)
  G : BasisPrimesNeZeroData (E.w.linearIndependentMemSubmodule 1) E.w.algebraMapInProof
  C : LabLogPosExpSizeLeData E.g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  naturalInProof_6 : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  powIdentity_26 : G.N = 2
  filterIff_12 : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  hIdealInclusionIdentity : ∀ i ≤ G.n, C.coneAckMembershipNe i = E.idealInclusion (F i)
  completionIdentityGt : AlgebraMapValuationSubringLabSize E.w G c (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g E.p lab
  powDvdIdeal : ∀ i ≤ G.n, lamInProof E.w E.sc E.matrixInProof_11 E.B m (C.coneAckMembershipNe i)
  adm : ∀ k < G.n, IntegralIdentityLogCondition E.w E.sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition E.w E.sc m (G.M k)
  g : Fin 2 → mixedRenamingGroup
  mv : ∀ j : Fin 2, ∀ k < G.n,
    moveVar (g j) (G.X k) = E.w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * E.w.submoduleInProof_5 1 (G.unpairPair j.1) o
  Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)
  H : Fin 2 → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)
  valuationIdentity_2 : IsUniformLocal fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, eventProbability (fun ω =>
    E.w.submoduleInProof_5 1 (moveVar (g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 ω)) ω ≠
      E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 (H j) ω) ≤ E.sc.τ / 4

end ArtinLSeries.NEqAdmTheory

end
