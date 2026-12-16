import P.MixedShimuraVarieties.LieAlgebraLifts.HasDerivAtPiCompHasDerivAtOfEq
import P.MixedShimuraVarieties.LieAlgebraLifts.MonoImageSubsetIff
import P.MixedShimuraVarieties.LieAlgebraLifts.AdjoinEqA

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hMap_35
open SiegelModularVarieties OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedShimura.NumberFieldLogHeightCondition_2 (finrankBound_2 inlMemCone idealInclusion adjoinEqA yMembership_4)
theorem monoDepGt_4 (a : MixedShimura.SubmoduleFrameSubalgebraEmbGraphData) : MixedShimura.InfinitePlaceLieCondition := fun g => PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (evalEqFderiv a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, comapIffValuation⟩ r 𝔩 T n => by
  have b := a.b.extInProof_2 g r M c 𝒯 hg
  obtain ⟨⟨finiteSet, finsuppAntidiagIffDegree⟩, -⟩ := a.b.conjInProof_5 g r M c 𝒯 hg
  obtain ⟨s, comapIffValuation⟩ := comapIffValuation r 𝔩 T n
  have hW : submoduleSubmodule 𝔩 T ⊆ detEqUniv g r := fun _ h => h.1
  have : Countable (submoduleAddSubmonoid (g + r)) := have : Countable (matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, toXInProof, r1⟩ := finrankBound_2 a.G a.k finsuppAntidiagIffDegree hW (m := minpolyIdentity 𝔩 T) (fun δ : {δ : submoduleAddSubmonoid (g + r) // SubSubmoduleCondition 𝔩 (arithmeticActionImpl δ.1 s) ∧ minpolyIdentity 𝔩 (arithmeticActionImpl δ.1 s) = minpolyIdentity 𝔩 T} =>
    submoduleSubmodule 𝔩 (arithmeticActionImpl δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.conjInProof_9 g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, prodLeNorm a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := comapIffValuation z h.1 h.2; ⟨⟨δ, d⟩, _, e, invNeZeroSmulSmul (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.conjInProof_9 g r 𝔩 T n
  obtain ⟨v, f, -⟩ := inlMemCone a.G a.k finsuppAntidiagIffDegree hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (prodLeNorm a.b h) (imm a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := existsValuationSubringAlgebraMap a.G a.l b n (fun s k => MixedShimura.ModelSequenceOfBlowupsCondition.baseVarEqArithmeticAction a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := idealInclusion K2 (fun x u => finsuppSupportedIUnionNe b (K1 u).1) (fun c => (continuousOnGt_3 a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, MixedShimura.NumberFieldLogHeightCondition_2.invNeZeroDivEqInvMul (MixedShimura.NumberFieldLogHeightCondition_2.parNeZero p q0) h0 ((funext fun i => (C.invNeZeroDivEqInvMul_2 p c i).symm).trans e)⟩) K toXInProof r1
  refine (congrArg (F.ClosedImpl (detEqUniv g r) (isHomogeneousIdentity (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact yMembership_4 ⟨hy.1, fun _ _ e => e y hy⟩ (arithmeticActionMembership a.G a.l (baseVarInProof_2 a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end OptimalSubvarieties.hMap_35
