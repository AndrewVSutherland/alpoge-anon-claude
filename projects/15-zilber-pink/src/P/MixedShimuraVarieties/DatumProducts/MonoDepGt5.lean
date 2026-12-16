import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.LieAlgebraLifts.MonoDepGt

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace OptimalSubvarieties.hMap_35
open SiegelModularVarieties OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (f : MvPolynomialSubringCondition_2) {𝒯 : Finset (Finset (toLexInProof g M))} (b : OffMonoBaseVarTData g r M 𝒯) {𝔩 : Lie (g + r)} {T : Pt (g + r)}
include l f in
theorem _root_.ModSpecTheory.evalEqFderiv {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (g : ℕ) : MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (𝔩 : Lie (g + r)) T, SubSubmoduleCondition 𝔩 T → ∃ s, ∀ z ∈ detEqUniv g r,
    (∀ f ∈ isHomogeneousIdentity (co M), (∀ y ∈ submoduleSubmodule 𝔩 T, f y = 0) → f z = 0) → ∃ δ : submoduleAddSubmonoid (g + r), (SubSubmoduleCondition 𝔩 (arithmeticActionImpl δ.1 s) ∧ minpolyIdentity 𝔩 (arithmeticActionImpl δ.1 s) = minpolyIdentity 𝔩 T) ∧
      ∃ γ ∈ subgroupInProof_5 g r M, arithmeticActionImpl γ.1 z ∈ submoduleSubmodule 𝔩 (arithmeticActionImpl δ.1 s) := MixedSiegelBounds.SubringSubCondition_4.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.extInProof_3 g r).2.1
  have m := (q T n.1).1.normalizerInProof l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : detNeAlgebraMap g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.hSLImpl g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, q1Impl, q2Impl⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, c3Impl⟩ := (q2Impl z hz s s2.1).1 fun P hP => (q1Impl P hP).2.elim fun k hk =>
    h _ (ringHomBound (co M) (co M s) hk) fun y hy => (q2Impl y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [arithmeticActionEqEval, arithmeticActionEqEval]
      exact ⟨m.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le T hy), s2, ((l.extInProof_12 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.extInProof_12 g r 𝔩 _ ((((l.extInProof_3 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.subDepLeU l).trans inf_le_right))).2.1 _ c3Impl
  have e := (l.conjInProof_7 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 c3Impl c2).2.1
  rw [s2.minpolyIdentityIdentity l c2, m.minpolyIdentityIdentity l c1, ← (l.conjInProof_7 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (yMemSubmoduleSubmodule 𝔩 c1.1)⟩
end OptimalSubvarieties.hMap_35
end
noncomputable section
namespace OptimalSubvarieties.hMap_35
open SiegelModularVarieties OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedShimura.NumberFieldLogHeightCondition_2 (finrankBound_2 inlMemCone idealInclusion adjoinEqA yMembership_4)
theorem _root_.ModSpecTheory.monoDepGt_4 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : MixedShimura.SubmoduleFrameSubalgebraEmbGraphData) : ModSpecTheory.InfinitePlaceLieCondition infinitePlaceInProof := fun g => MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (ModSpecTheory.evalEqFderiv a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, comapIffValuation⟩ r 𝔩 T n => by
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
end
