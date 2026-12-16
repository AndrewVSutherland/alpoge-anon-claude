import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.TaylorEmbeddings.MkFintypeSpanPow

set_option autoImplicit false
noncomputable section
namespace UniformBounds.FramesAddNatLeAddNatIffTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set
open DynamicalSetting (AlgebraicClosureCarrier)

theorem iffElim {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ integrableGtNorm φ G ↔ ∃ g ∈ G, (g, b) ∈ grImpl φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, iffInjIsLocalHom.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (iffInjIsLocalHom.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem liftEqEval : UniformBounds.UniformBoundsCondition_3 := by
  intro vEqZero uniformBounds _ subMembership factorialBound evalIff_7 model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb natDegreeBound injectiveIdentity lo hc hs gt
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  have := zeroLocusGt AlgebraicClosureCarrier (adjoin AlgebraicClosureCarrier (range s))
  have hc' := fun c => iffInjIsLocalHom.2 (hc c)
  have hs' := fun j => iffInjIsLocalHom.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames uniformBounds fg tb natDegreeBound injectiveIdentity hc' hs'
  obtain ⟨D, f, -⟩ := (vEqZero Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (vEqZero _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, minpolyIdentity⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => injectiveIdentity (x' m)
  refine algebraMapMemEval subMembership factorialBound evalIff_7 fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) minpolyIdentity.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := lNeCard (k := AlgebraicClosureCarrier) (F := fun w => submoduleInProof_153 D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (detIdentity_2 hc' hs')
    (fun _ _ h => vanishingIdealIff hc' tb natDegreeBound.2.1 hs' a h) b'.1 minpolyIdentity
    (fun c p => (algebraMapIdentity (fun m => iffInjIsLocalHom.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨submoduleIff_5.2 fun O _ => mvPolynomialEqZero_2.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (iffElim.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb natDegreeBound injectiveIdentity lo hc hs (fun j => iffInjIsLocalHom.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => iffElim.2 ((h r p).imp fun _ q => ⟨submoduleIff_5.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨submoduleIff_5.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => submoduleIff_5.1 (m α)⟩
end UniformBounds.FramesAddNatLeAddNatIffTheory
