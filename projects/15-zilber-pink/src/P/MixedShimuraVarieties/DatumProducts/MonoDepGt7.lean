import P.MixedShimuraVarieties.DatumProducts.MonoDepGt2
import P.MixedShimuraVarieties.MixedShimuraData.MonoDepGt

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex PureShimura Filter Topology SubmoduleFinAttributeCandData MixedShimura.L
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open OptimalSubvarieties (co matrixInProof_12 ssImpl detEqUniv)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)
variable {n g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.ModSpecTheory.monoDepGt_8 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (subringInProof_19 : subringInProof_16) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) (fderivGt : ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof) (al : ModSpecTheory.MatrixOptCondition infinitePlaceInProof) (zilberPinkConjectureEqToL : IsAlgClosedDenCondition) (auImpl : SubfieldCountableCondition)
    (psImpl : ClosedFormsCondition) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) : ModSpecTheory.InfinitePlaceClosedCondition infinitePlaceInProof := fun g => MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (finsuppAntidiagIffDegree g))
      (MixedSiegelBounds.SubringSubCondition_4.depGt (fderivGt g) (MixedSiegelBounds.SubringSubCondition_4.depGt (al g) (ModSpecTheory.aevalEqZero_6 lb a d fderivGt al g)))) fun M M0 ⟨⟨⟨c, hMinpolyIdentityPar, valuationLtOne⟩, finsuppAntidiagIffDegree⟩, fderivGt, al, a0⟩ r 𝔲 𝒟 M3Impl B κ _ θ hBaseInProof_4 b
        n D μ₀ e Γ h₀ gp W cl => by
  have submoduleInProof_8 := a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne
  obtain ⟨-, finsuppAntidiagIffDegree⟩ := finsuppAntidiagIffDegree r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b
  obtain ⟨⟨𝒯, minpolyIdentity⟩, fderivGt, -⟩ := fderivGt r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b
  have top : existsSurjectiveMapRingHom D μ₀ ⊤ = hermitianDomain D μ₀ := Set.ext fun μ => and_iff_left (PureShimura.L.submoduleIff_3.2 fun _ => trivial)
  obtain ⟨ad, un, vAddRingChar⟩ := (zilberPinkConjectureEqToL n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have finrankEqProd : SubSubmoduleCondition (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀) := ⟨ad.1.inlEqMvPolynomial a.l, PureShimura.L.submoduleSpanInduction ad.2⟩
  obtain ⟨G, Φ, π, idealIdentity⟩ := aMemIntermediateField a y d t lc subringInProof_19.j2Impl M0 M3Impl finrankEqProd
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b _ _ finrankEqProd (un le_top)).1
  have mvPolynomialInProof_9 := (a0 r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b _ _ finrankEqProd).1
  rw [vAddRingChar, top] at idealIdentity z₁ mvPolynomialInProof_9
  have X := fun μ m => idealIdentity.im.2 ⟨μ, m, rfl⟩
  have st := (((psImpl n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ hermitianDomain D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ fixedFieldMemIcc M {x} → IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ x) (intermediateFieldIdentity 𝒟.θ θ z) := fun x m z m' i => (finsuppAntidiagIffDegree x m z m').2
    (lieSubset (W' := submoduleSubmodule _ x) (Set.singleton_subset_iff.2 ⟨OptimalSubvarieties.yMemSubmoduleSubmodule _ m.1, filterMembership m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ hermitianDomain D μ₀, IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ (e.σ μ)) (intermediateFieldIdentity 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((finsuppAntidiagIffDegree _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ (e.σ μ)) (intermediateFieldIdentity 𝒟.θ θ z)}
  have p3Impl : ∀ z ∈ V, ∃ μ ∈ W, z ∈ fixedFieldMemIcc M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (OptimalSubvarieties.evalIff_2 (s₁ k) j).2 ((z₁.le (xMembership ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (mulNeZeroMulSmul j (invNeZeroInvSmulSmul (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ isHomogeneousIdentity (intermediateFieldIdentity (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((fderivGt ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨zMembership_8 k, μ, i, mulNeZeroMulSmul j ((finsuppAntidiagIffDegree x m z (zMembership_8 k)).2 (xMembership k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := mvPolynomialInProof_9.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := p3Impl z j
    (z₀.le (lieSubset (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ fixedFieldMemIcc M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F fractionRingMvPolynomial_13 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s fractionRingMvPolynomial_13
  obtain ⟨c₀, 𝒰, c0, evalIdentity_4, un⟩ := valuationIdentity_2 a y subringInProof_19 M0 valuationLtOne b minpolyIdentity (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π idealIdentity mvPolynomialInProof_9
  obtain ⟨φ, g1, -, g2, continuousLinearMapInProof⟩ := existsMatrixTrace a auImpl totalDegreeIffEval fx im h₀ e gp le_rfl y.lv submoduleInProof_8 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := idealIdentity.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := idealIdentity.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := idealIdentity.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.xEqZero_5 fun φ => (Submodule.mem_bot ℚ).1 (PureShimura.L.submoduleIff_3.1 s0 φ)
    rw [← e1, ← e2, PureShimura.L.valueEqZero, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' evalIdentity_4
  obtain ⟨P, zc⟩ := o.evalIdentity_18 ⟨v, m₁⟩
  obtain ⟨continuousLinearMapInProof, subgroupInProof_2⟩ := continuousLinearMapInProof _ G Φ π 𝒰 U subset_rfl idealIdentity c0 o
  obtain ⟨U', -, u1, primrecGtUnpair, P', -, wittVector⟩ := MonodromyFramework.P.existsAddSubgroup a.G.f.conjInProof_12 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    continuousLinearMapInProof (fun γ u v m => g2 v m _ (U.intermediateFieldAlgebraicNumbers γ u v m).1 (U.intermediateFieldAlgebraicNumbers γ u v m).2.symm) subgroupInProof_2
  rw [u1, primrecGtUnpair] at wittVector
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 wittVector fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (OptimalSubvarieties.evalIdentity_8 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2 _ _ (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨evalIdentity_4, by rw [← e1, ← show U.x v = elimCard_2 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((OptimalSubvarieties.evalIff_2 l (memSep y submoduleInProof_8 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := p3Impl z j
    refine (OptimalSubvarieties.evalIff_2 l (memSep y submoduleInProof_8 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 wittVector _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F fractionRingMvPolynomial_13))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end MixedShimura.ModelSequenceOfBlowupsCondition
end
