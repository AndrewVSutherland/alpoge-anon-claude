import P.MixedShimuraVarieties.LieAlgebraLifts.SubfieldIff
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex PureShimura Filter Topology Module SubmoduleFinAttributeCandData MixedShimura.L
open SiegelModularVarieties (Pt matrixInProof_37 grpOver)
open OptimalSubvarieties (rankLeMinpoly detEqUniv vEqZero)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : Pt (g + r)} {B : SubmoduleFinAttributeCandData g} {x : B.P r}

def ValuationSubmonoidCondition (T T' Y : Pt (g + r)) : Prop := ∃ k : Pt (g + r), k.det ≠ 0 ∧ matrixInProof_37 T' * k = vEqZero T * fromRows (1 : Pt (g + r)) Y
theorem ValuationSubmonoidCondition.differentiableOnIdentity (d : (vEqZero T).det ≠ 0) (h : ValuationSubmonoidCondition T T' Y) : ((vEqZero T)⁻¹ * matrixInProof_37 T').toRows₁.det ≠ 0 ∧
    Y * ((vEqZero T)⁻¹ * matrixInProof_37 T').toRows₁ = ((vEqZero T)⁻¹ * matrixInProof_37 T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (SiegelModularVarieties.idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ => (vEqZero T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((vEqZero T)⁻¹ * matrixInProof_37 T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem ValuationSubmonoidCondition.toPIdentity (d : (vEqZero T).det ≠ 0) (h : ValuationSubmonoidCondition T T' Y) (h' : ValuationSubmonoidCondition T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.differentiableOnIdentity d).1.isUnit).mul_right_cancel ((h.differentiableOnIdentity d).2.trans (h'.differentiableOnIdentity d).2.symm)
theorem ValuationSubmonoidCondition.appIdentity_4 (h : ValuationSubmonoidCondition T T' Y) : rankLeMinpoly T' * (1 + rankLeMinpoly Y) = rankLeMinpoly T + grpOver (rankLeMinpoly T) * rankLeMinpoly Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [vEqZero, fromCols_mul_fromRows, Matrix.mul_one, matrixInProof_37, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + rankLeMinpoly Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, matrixInProof_37, OptimalSubvarieties.low, rankLeMinpoly, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, matrixInProof_37, OptimalSubvarieties.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, matrixInProof_37, OptimalSubvarieties.low, rankLeMinpoly, grpOver, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem insertLeSpan (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] Pt (g + r)) (L : _ →ₗ[ℂ] MatrixMvPolynomialCondition B.E.n ℂ), InsertRangeCondition (B.X r) x contDiffAtEqFderiv ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.filterInProof_4 x) (B.filterInProof_4 z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ ValuationSubmonoidCondition x.1 z.1 (Y w)) ∧
    ∀ 𝔨, OptimalSubvarieties.SubSubmoduleCondition 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = OptimalSubvarieties.minpolyIdentity 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ OptimalSubvarieties.submoduleSubmodule 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨q1Impl, q2Impl, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, comapIffValuation, starIdentitySubEqAddNeg, hPeriodicIdentity_4, im⟩, analyticAtGtPolynomial, ind, rtImpl, -, sub⟩ := a.l.conjInProof_9 g r 𝔭 _ (q1Impl.inlEqMvPolynomial a.l)
  have d := (a.l.extInProof_9 g r _ h.1).1
  have y0Impl : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace rtImpl : ∀ w ∈ Ω, ValuationSubmonoidCondition x.1 (Φ w) (Y w) := rtImpl
  let ω := Function.invFunOn Φ Ω
  have w1Impl : ∀ T ∈ detEqUniv g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans q2Impl).ge m)
  have w2Impl : ∀ T ∈ detEqUniv g r, ValuationSubmonoidCondition x.1 T (Y (ω T)) := fun T m => by simpa only [(w1Impl T m).2] using rtImpl _ (w1Impl T m).1
  have submoduleExpSym : ∀ w ∈ Ω, Φ w ∈ detEqUniv g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans q2Impl).le ⟨w, m, rfl⟩
    ⟨this, iY ((w2Impl _ this).toPIdentity d (rtImpl w m))⟩
  obtain ⟨b, -, s⟩ := AdelicGaloisAction.arithmeticActionSubring.rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨Λ, hΛ⟩ := subfieldIff s a.G.f.coefficientNormInProof_4 a.G.f.conjInProof_57 y.ch y.aut (τ := rankLeMinpoly x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := analyticAtIdentity_5 fun k => matrixLinearMapGt y.ch y.aut h.2 y0Impl (p := id) (fun _ => id) (.productSubmodules fun i => .subringLinearMap (mapMulExaMem i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have instValuationSubring_2 : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(w1Impl _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(submoduleExpSym _ m).1, m'⟩,
      funext (Sum.rec (congrFun (submoduleExpSym _ m).2) (congrFun e))⟩⟩
  have addBound_2 : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have polynomialInProof : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (OptimalSubvarieties.padicIntIffValuation (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, AdelicGaloisAction.RangeIsAlgClosedCondition.toFunElimBound ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨rankLeMinpoly, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω hPeriodicIdentity_4).symm.trans (submoduleExpSym 0 starIdentitySubEqAddNeg).2)) (congrFun valueEqZero_208)), fun z m z' m' e => Prod.ext ?g1
      (injOnInProof y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), instValuationSubring_2 ▸ (comapIffValuation.linear_preimage _).inter
        ((convexInProof_3 y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(eventuallyNhdsWithinIffSelfMemNhds y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (eventuallyNhdsWithinIffSelfMemNhds y.ch y0Impl m.2).1⟩, ?continuousLinearMapInProof⟩, .productSubmodules (Sum.rec (fun i => ?subgroupInProof_2) fun i => ?decayLog),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?liftExistsNatGe) fun i => ?impLieMem), ?subDep_3⟩⟩, fun v e => ?finrankPosTransLe,
    fun z m => ⟨?hGBound, rfl, fun w => ⟨fun e => e ▸ w2Impl _ m.1, fun e => iY ((w2Impl _ m.1).toPIdentity d e)⟩⟩, fun 𝔨 n => ?mulVecMulVecMulVecSmulMem_2⟩
  case g1 => exact (w1Impl _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (w1Impl _ m'.1).2)
  case g2 =>
    rw [instValuationSubring_2]
    filter_upwards [(addBound_2 Sum.inl (ch z)).eventually (o.mem_nhds (w1Impl _ m.1).1), (addBound_2 Sum.inr (ch z)).eventually (eventuallyNhdsWithinIffSelfMemNhds y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case continuousLinearMapInProof =>
    filter_upwards [(addBound_2 Sum.inr (contDiffAtEqFderiv x)).eventually (eventuallyNhdsWithinIffSelfMemNhds y.ch y0Impl h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (contDiffAtEqFderiv x)).eventually
        (SubdomainZilberPink.submoduleInProof_10.mvPolynomialIdentity_88 ((SubdomainZilberPink.submoduleInProof_10.smulSndEq h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [SubdomainZilberPink.submoduleInProof_10.subIsSymm, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case subgroupInProof_2 =>
    have tendstoGtAtTop : ConstAlgebraMapMemCondition (totalDegreeEqAeval (B.X r) contDiffAtEqFderiv) fun z => matrixInProof_37 z.1 :=
      .productSubmodules (Sum.rec (fun i => .productSubmodules fun j => .subringLinearMap (mapMulExaMem (Sum.inl (i, j)))) fun i => .const ((1 : Pt (g + r)) i))
    have r1 := tendstoGtAtTop.natDegreeNeEval (mulLeftLinearMap _ ℂ (vEqZero x.1)⁻¹)
    have r2 : ConstAlgebraMapMemCondition (totalDegreeEqAeval (B.X r) contDiffAtEqFderiv) fun z => Y (ω z.1) := .productSubmodules fun i => .solve (M := fun z : B.P r => ((vEqZero x.1)⁻¹ * matrixInProof_37 z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((vEqZero x.1)⁻¹ * matrixInProof_37 z.1).toRows₂ i)
      (.productSubmodules fun i => .productSubmodules fun j => .subringLinearMap (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.productSubmodules fun j => .subringLinearMap (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((w2Impl _ m.1).differentiableOnIdentity d).1, (mulVec_transpose _ _).trans (congrFun ((w2Impl _ m.1).differentiableOnIdentity d).2 i)⟩
    replace r2 := (r2.natDegreeNeEval l).natDegreeNeEval (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case decayLog =>
    exact (matrixLinearMapGt y.ch y.aut y0Impl h.2 (S := B.X r) (c := contDiffAtEqFderiv) (fun _ m => m.2) (.productSubmodules fun i => .subringLinearMap (mapMulExaMem (Sum.inr i)))).natDegreeNeEval (LinearMap.proj i)
  case liftExistsNatGe => exact (analyticAtGtPolynomial i.1 i.2 _ (w1Impl _ m.1).1).comp_of_eq (polynomialInProof Sum.inl (ch z)) rfl
  case impLieMem => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (polynomialInProof Sum.inr (ch z)) rfl
  case subDep_3 => exact congrArg₂ Sum.elim (congrArg OptimalSubvarieties.padicIntIffValuation (w1Impl _ m.1).2) (hψ _ m.2).2
  case finrankPosTransLe =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case hGBound =>
    exact ((AdelicGaloisAction.RangeIsAlgClosedCondition.elimBoundIdentity_14 B.prodIdentity_2 y.ch (comapMembership h.1) (comapMembership m.1) h.2 m.2).trans
      (congrArg (AdelicGaloisAction.RangeIsAlgClosedCondition.elimBound_2 B.e · _) (hΛ _ m.1.2 _ (w2Impl _ m.1).appIdentity_4))).symm
  case mulVecMulVecMulVecSmulMem_2 =>
    obtain ⟨U, u1, primrecGtUnpair, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (w1Impl _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (primrecGtUnpair _ (w1Impl _ m.1).1)⟩

theorem subFinrank (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] Pt (g + r)), InsertRangeCondition (B.X r) x contDiffAtEqFderiv ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ ValuationSubmonoidCondition x.1 z.1 (Y w)) ∧
    ∀ l, SubSubmoduleCondition l x → ∃ W ≤ V, finrank ℂ W = minpolyIdentity l x ∧ submoduleSubmodule l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := insertLeSpan a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.extInProof_12 g r _ _ n.1).2.2.2.1 _ (nonnegativeInProof_2 a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, f3Impl⟩ := filterEqY a d n
  have s := fun U n => (y.addBound_3 B.E U (B.filterInProof_4 x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.filterInProof_4 x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ submoduleSubmodule l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (filterMembership m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ submoduleSubmodule l x, z ∈ B.X r := fun z k => xMembership_6 k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have k1Impl : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (AdelicGaloisAction.RangeIsAlgClosedCondition.elimBoundIff_2 _ _ _ _).1 (injOnInProof y.ch y.aut (filterMembership h) (filterMembership m) (filterMembership h)
        (((c z m).1.symm.trans k.2).trans valueEqZero_208.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, submoduleSubmoduleMembership_6 a h.1 m.1 (B.singleIdentity_6.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ valueEqZero_208)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((minpolyIdentityIdentity_2 (B := B) a d (nonnegativeInProof_2 a h.1)).2.2 _ i').2
      rw [inrGtEqMatrix, nonnegativeIdentity_2, le_bot_iff.1 (factorialBoundBound a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.singleIdentity_6.1, xEqZero_3,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.filterInProof_4 z = B.filterInProof_4 x := congrArg₂ _ j (injOnInProof y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans valueEqZero_208.symm))
      exact ⟨(e z m).2 ⟨i, filterMembership m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ valueEqZero_208)⟩
  have k2Impl : W.map L = B.E.slice (natDegreeEqQ l) (B.filterInProof_4 x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (filterMembership m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((tendstoGtAdd _ ζ).eventually (eventuallyNhdsWithinIffSelfMemNhds y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [valueEqZero_208, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (PureShimura.L.mulIdentity_159 f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := f3Impl b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [uNeFinrank L W, minpolyIdentityIdentity a n.1.2.1, ← r', ← (s _ f1).2.1, k1Impl, k2Impl, uNeFinrank p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem subFinrankXMembership (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) : MinpolyIdentityIsOpenCondition := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := subFinrank a y d (xMembership_6 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, aevalNeElim {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.aevalNeElim w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ submoduleSubmodule l x, MvPolynomial.eval (contDiffAtEqFderiv z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18, powDivisibility_2, mulLePow_13, b, addBound_44⟩ := t.chartImpl w k
    refine ⟨Ω, Φ, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18.trans e.symm, powDivisibility_2, mulLePow_13, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (addBound_44 u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, uNeFinrank (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.vEqZero_24 t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(submoduleSubmoduleIdentity_4 a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.vEqZero_24 t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.aevalNeEval fun P i => u P fun z m => i z m.1 m.2)

theorem gMembershipSubFinrank (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) : IsOpenIsConnectedCondition_2 := fun g r B κ _ Ω β 𝒳 o k analyticAtGtPolynomial s c h => gMembership_6 o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := subFinrank a y d (xMembership_6 n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.differentiableAtGtTop analyticAtGtPolynomial s
end MixedShimura.ModelSequenceOfBlowupsCondition
