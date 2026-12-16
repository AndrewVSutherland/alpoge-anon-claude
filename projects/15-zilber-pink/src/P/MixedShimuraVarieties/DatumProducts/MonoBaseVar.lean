import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.DatumProducts.MapDomainModel

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.M
open MvPolynomial PureShimura MixedShimura.T MixedShimura.L SubmoduleFinAttributeCandData
open Finsupp (degree mapDomain)
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedImpl mvPolynomialIsHomogeneous_3 isHomogeneousIdentity)
open OptimalSubvarieties (Over specIff overMvPolynomial overMvPolynomial_2 evalIdentity_8 detIdentity_2 co)
open OptimalSubvarieties.C (overMvPolynomial_3 overMonomial finsuppAntidiagIffDegree evalEqMul maxLeRange finsuppSupportedIUnionNe)
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.ModSpecTheory.onePosModel {infinitePlaceInProof : ℕ} (a : SubmoduleFrameSubalgebraEmbGraphData) : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(intermediateFieldIdentity _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := neIffMulNeZeroIff_2 p (valueNeZero_49 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (submoduleSubmoduleIff_4 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    mulNeZeroMulMulMulCommMap ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (arithmeticAction δ) ((submoduleSubmoduleIff_4 a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.ModSpecTheory.monoBaseVar {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) : ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof := fun g => MixedSiegelBounds.SubringSubCondition_4.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have submoduleInProof_8 := a.b.extInProof_2 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.conjInProof_5 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.degreeEqN D
  have mm : ∀ {γ δ}, OptimalSubvarieties.baseVarInProof γ → δ ∈ B.D.subMembership 3 → ∀ p ∈ B.X r, valuationStrictBound γ δ p ∈ B.X r := fun u v p h =>
    ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l u h.1, mvPolynomialInProof_2.arithmeticActionMembership x.lv v h.2⟩
  have fwd : ∀ {γ δ}, OptimalSubvarieties.baseVarInProof γ → δ ∈ B.D.subMembership 3 → ∀ f ∈ isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity D.θ θ), ∃ f' ∈ isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (valuationStrictBound γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a submoduleInProof_8 D u
    obtain ⟨G, g1, g2⟩ := natDegreeNeEval x b (mvPolynomialInProof_2.subMembershipMembership x.lv (mvPolynomialInProof_2.subgroupEquiv_2 x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (evalIff_9 hP (mulNeZeroMulMulMulCommMap (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((evalIdentity_8 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, evalEqSuccAbove, mul_assoc]
    exact congrArg _ ((evalIdentity_42 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(intermediateFieldIdentity _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨differentiableAtEqToP (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => overMonomial K _) (overMvPolynomial K)
      (fun p w => ⟨⟨finsuppSupportedIUnionNe submoduleInProof_8 w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, evalGt_13 _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      algebraMapIdentity_4 a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((submoduleSubmoduleIff_4 a D.symm ((aMemRange_2.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (OptimalSubvarieties.baseVarInProof_3 a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (subringEqNorm a (OptimalSubvarieties.baseVarInProof_3 a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (OptimalSubvarieties.baseVarInProof_3 a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), subringEqNorm a u δ h.1]⟩⟩⟩
  · simp only [evalEqMul, one_mul]
    exact OptimalSubvarieties.C.powNeZeroDegreeIdentity hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := aMemRange_2.1 h
    obtain ⟨u1, primrecGtUnpair⟩ := (submoduleSubmoduleIff_4 a D.symm (s w)).1 u
    exact h z ⟨u1.1, primrecGtUnpair ▸ (s w).2⟩ fun f y e => (OptimalSubvarieties.evalIff_2 y (mulNeZeroMulMulMulCommMap ((D.sep _ (s w).1 _ u1.1).2 (OptimalSubvarieties.xMembership _ u1))
      ⟨1, one_ne_zero, by rw [primrecGtUnpair, one_smul]⟩)).2 (e p w)
  · have e1 : OptimalSubvarieties.finrankLeMinpoly K (SubmoduleFinAttributeCandData.intermediateFieldIdentity D.θ θ p) = _ := detIdentityIdentity_3 a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : OptimalSubvarieties.finrankLeMinpoly K (SubmoduleFinAttributeCandData.intermediateFieldIdentity (co M) θ p) = _ := detIdentityIdentity_3 a.k.hRK (finsuppSupportedIUnionNe submoduleInProof_8 w.1) (b.model.ne _ w.2)
    obtain ⟨q1Impl, q2Impl, -, q4Impl⟩ := ((a.b.conjInProof_4 g r M c 𝒮 hg 𝔲 D).2.1 (detIdentity_2 K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left q1Impl _, Nat.add_le_add_left q2Impl _, fun s => congrArg _ (q4Impl fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact evalEqZero_60 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((submoduleSubmoduleIff_4 a D.symm w).2 ⟨u, rfl⟩)) rfl
      (valueNeZero_49 (finsuppSupportedIUnionNe submoduleInProof_8 u.1) (b.model.ne _ w.2)) hP o
end MixedShimura.M
end
