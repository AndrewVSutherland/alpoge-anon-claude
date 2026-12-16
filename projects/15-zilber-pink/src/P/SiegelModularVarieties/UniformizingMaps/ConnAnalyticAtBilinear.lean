import P.SiegelModularVarieties.UniformizingMaps.HasDerivAtCondition
import P.SiegelModularVarieties.UniformizingMaps.HomRenameIsPurelyInseparable
import P.SiegelModularVarieties.UniformizingMaps.FromBlocksSym
import P.SiegelModularVarieties.BoundedRealizations.FillMetric
import P.SiegelModularVarieties.UniformizingMaps.IsOpenZeroLocus

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Metric PureShimura MixedShimura.A
open Function (Injective ne_iff)
open SiegelModularVarieties (Pt idealMvPowerSeries_2 matrixInProof_37)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 submoduleInProof_9 sym submoduleInProof_13 PolynomialMvPolynomialCondition_2 subInProof_4 matrixInProof_35 IooCarrierCondition submonoidMatrix)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SymplecticEmbeddingZilberPink.ToCConjOfRealTheory (subringInProof_2)
open PureShimura.G (aevalEqEval evalIdentity_48)

def lo (G : ℕ) : Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ := fromCols 0 1
theorem matrixEqOne_74 {G : ℕ} (T : Pt G) : lo G * matrixInProof_37 T = 1 := by simp [lo, matrixInProof_37, fromCols_mul_fromRows]
theorem matrixEqA_3 {G : ℕ} {n : Type} (T : Pt G) (A : Matrix (Fin G) n ℂ) : lo G * (matrixInProof_37 T * A) = A := by
  rw [← Matrix.mul_assoc, matrixEqOne_74, Matrix.one_mul]

section
variable {G n : ℕ} (U : IooCarrierCondition G (Fin n)) (f : matrixInProof_34 G → Fin n)
def coeffIffRange : Subalgebra ℂ (submoduleInProof_9 G → ℂ) where
  carrier := {φ | AnalyticOnNhd ℂ φ U.Ω ∧ (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ v) = φ v) ∧ PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) φ}
  mul_mem' a b := ⟨a.1.mul b.1, fun γ c v h => congrArg₂ (· * ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((MonodromyFramework.inlInr_55 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).2⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ c v h => congrArg₂ (· + ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((MonodromyFramework.inlInr_55 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).1⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, fun _ _ _ _ => rfl, show PolynomialMvPolynomialCondition_2 _ _ fun _ => c by simpa only [eval_C] using (MonodromyFramework.inlInr_55 _ _ U.Ω _).2.1 (C c)⟩
variable {U f} (cn : IsPreconnected U.Ω) {v₁ : submoduleInProof_9 G} (m1 : v₁ ∈ U.Ω) (ch : ∀ v ∈ U.Ω, Injective (fderiv ℂ (fun y p => U.x y (f p)) v))
include cn m1 ch
theorem zIdentity_60 (fl : SiegelModularVarieties.IdealMvPolynomialCondition_4) {κ : Type} [Fintype κ] {ψ : submoduleInProof_9 G → κ → ℂ} {i : Fin n → κ} (e : ∀ v k, ψ v (i k) = U.x v k)
    (h : ∀ k, (ψ · k) ∈ coeffIffRange U f) (z : κ → ℂ) (r : ∀ p, (∀ v ∈ U.Ω, eval (ψ v) p = 0) → eval z p = 0) : ∃ v ∈ U.Ω, ψ v = z := by
  obtain ⟨P, -, hP⟩ := OptimalSubvarieties.UniformizingMaps.P.evalIdentity_18 fl MonodromyFramework.denSymInlInr MonodromyFramework.fillFillHnorm G κ ⟨U.Γ, U.Ω, ψ, U.isOpen, U.arrGt_2, fun γ c v m => ⟨(U.intermediateFieldAlgebraicNumbers γ c v m).1,
    funext fun k => (h k).2.1 γ c v m⟩, fun v m => .pi fun k => (h k).1 v m, fun v m => ⟨i ∘ f, by simpa only [Function.comp, e] using ch v m⟩,
    fun K c => (U.proper _ (c.image (continuousLinearMapProj_2 i).continuous)).imp fun _ a => ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, funext (e v)⟩⟩⟩
    (i ∘ f) cn ⟨v₁, m1, by simpa only [Function.comp, e] using ch _ m1⟩ fun k => by simpa only [Function.comp, e] using (h k).2.2
  exact hP.le fun p m => r p fun v a => hP.ge ⟨v, a, rfl⟩ p m
theorem rangeEqTop (fl : SiegelModularVarieties.IdealMvPolynomialCondition_4) (sp : SiegelModularVarieties.F.IsDomainFiniteTypeCondition) (sep : OptimalSubvarieties.UniformizingMaps.SubmoduleLiftCondition U) (hx : ∀ k, (U.x · k) ∈ coeffIffRange U f) : ∃ (k : ℕ) (ψ : submoduleInProof_9 G → Fin k → ℂ),
    (∀ i, (ψ · i) ∈ coeffIffRange U f) ∧ ∀ φ ∈ coeffIffRange U f, ∃ p, ∀ v ∈ U.Ω, φ v = eval (ψ v) p := by
  let res : (submoduleInProof_9 G → ℂ) →ₐ[ℂ] U.Ω → ℂ := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ _ y.1
  let R := (coeffIffRange U f).map res
  let ev : U.Ω → R →ₐ[ℂ] ℂ := fun y => (Pi.evalAlgHom ℂ _ y).comp R.val
  have : Nonempty U.Ω := ⟨⟨_, m1⟩⟩
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, φ, a, rfl⟩ ⟨_, φ', b, rfl⟩ e
    refine or_iff_not_imp_left.2 fun n => Subtype.ext (funext fun y => ?_)
    obtain ⟨v, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact b.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero cn v.2 ((((a.1 v v.2).continuousAt.eventually_ne n).and
      (U.isOpen.mem_nhds v.2)).mono fun w u => (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) ⟨w, u.2⟩)).resolve_left u.1) y.2⟩
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨k, F, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (finiteTypeInProof_5 (ev := ev) (x := fun k => ⟨_, _, hx k, rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ z r
    obtain ⟨v, m, rfl⟩ := zIdentity_60 cn m1 ch fl (ψ := fun v o => Option.elim o (φ v) (U.x v)) (i := some) (fun _ _ => rfl)
      (fun o => o.rec a hx) z fun p h => r p (Subtype.ext (funext fun y => (comp_aeval_apply _ (ev y) p).trans
        ((congrArg (eval · p) (funext fun o => o.rec rfl fun _ => rfl)).trans (h y y.2))))
    exact ⟨⟨v, m⟩, fun o => o.rec rfl fun _ => rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ y y' e
    obtain ⟨γ, c, e⟩ := sep y y.2 y' y'.2 (funext e)
    exact (a.2.1 γ c y y.2).symm.trans (congrArg φ e.symm)) (by
    rintro ⟨_, φ, a, rfl⟩ ρ
    obtain ⟨K, b1Impl, b2Impl, b3Impl⟩ := U.proper _ (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ)
    refine (b2Impl.exists_bound_of_continuousOn (a.1.mono b1Impl).continuousOn).imp fun b h y u => ?_
    obtain ⟨γ, c, e⟩ := b3Impl y y.2 fun i _ => mem_closedBall_zero_iff.2 (u i)
    exact (congrArg norm (a.2.1 γ c y y.2)).ge.trans (h _ e)) sp)
  choose ψ a b using fun i => (F (X i)).2
  refine ⟨k, fun v i => ψ i v, a, fun φ h => (s ⟨_, φ, h, rfl⟩).imp fun p e v m => (congrArg (ev ⟨v, m⟩) e).symm.trans ?_⟩
  exact AlgHom.congr_fun (algHom_ext (f := (ev ⟨v, m⟩).comp F) (g := aeval fun i => ψ i v) fun i =>
    (congrFun (b i) ⟨v, m⟩).symm.trans (aeval_X (fun i => ψ i v) i).symm) p
theorem analyticAtIdentity_3 (j : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) : ∃ submoduleExpIdentity_4 : matrixInProof_34 G → submoduleInProof_9 G → submoduleInProof_9 G, (∀ v ∈ U.Ω, (∀ z, ∃ r : matrixInProof_34 G → ℂ, z = ∑ k, r k • submoduleExpIdentity_4 k v) ∧
    ∀ k, AnalyticAt ℂ (submoduleExpIdentity_4 k) v ∧ fderiv ℂ (fun y p => U.x y (f p)) v (submoduleExpIdentity_4 k v) = Pi.single k 1) ∧
    ∀ k, ∀ φ ∈ coeffIffRange U f, (fun v => fderiv ℂ φ v (submoduleExpIdentity_4 k v)) ∈ coeffIffRange U f := by
  set ξ := fun y p => U.x y (f p)
  have hIsAlgebraicEqIsAlgebraicField : AnalyticOnNhd ℂ ξ U.Ω := fun v m => .pi fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v m) _
  let J := fun v => LinearMap.toMatrix' (fderiv ℂ ξ v).toLinearMap
  have e : ∀ v w, J v *ᵥ w = fderiv ℂ ξ v w := fun v w => LinearMap.toMatrix'_mulVec _ _
  have d : ∀ v ∈ U.Ω, IsUnit (J v).det := fun v m => (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    (funext (e v) ▸ ch v m :))
  have a1 : ∀ v ∈ U.Ω, ∀ k, AnalyticAt ℂ (fun v => (J v)⁻¹ *ᵥ Pi.single k 1) v ∧ fderiv ℂ ξ v ((J v)⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 :=
    fun v m k => ⟨.pi fun p => by
      simp only [mulVec_single_one]
      exact subringInProof_2.fderivIdentity (f := J) (fun k p => analyticAt_pi_iff.1
        (((ContinuousLinearMap.apply ℂ (submoduleInProof_9 G) (Pi.single p 1 : submoduleInProof_9 G)).analyticAt _).comp (hIsAlgebraicEqIsAlgebraicField v m).fderiv) k) (d v m).ne_zero p k,
      by rw [← e, mulVec_mulVec, mul_nonsing_inv _ (d v m), one_mulVec]⟩
  refine ⟨fun k v => (J v)⁻¹ *ᵥ Pi.single k 1, fun v m => ⟨fun z => ⟨J v *ᵥ z, ?_⟩, a1 v m⟩, fun k φ h => ⟨fun v m =>
    ((ContinuousLinearMap.id ℂ (submoduleInProof_9 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1), fun γ c v m => ?_, ?_⟩⟩
  · simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (d v m), one_mulVec]
  · have m' := (U.intermediateFieldAlgebraicNumbers γ c v m).1
    have i : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : submoduleInProof_9 G → E}, AnalyticAt ℂ F (submoduleInProof_13 γ v) →
        (∀ y ∈ U.Ω, F (submoduleInProof_13 γ y) = F y) → ∀ w, fderiv ℂ F (submoduleInProof_13 γ v) (fderiv ℂ (submoduleInProof_13 γ) v w) = fderiv ℂ F v w := fun a b w => by
      rw [← EventuallyEq.fderiv_eq (mem_of_superset (U.isOpen.mem_nhds m) b), fderiv_fun_comp v a.differentiableAt
        ((j G v).2 γ (U.arrGt_2 γ c v m)).1.differentiableAt]
      rfl
    beta_reduce
    rw [← i (h.1 _ m') (h.2.1 γ c), ch _ m' ((i (hIsAlgebraicEqIsAlgebraicField _ m') (fun y u => congrArg (· ∘ f) (U.intermediateFieldAlgebraicNumbers γ c y u).2) _).trans
      ((a1 v m k).2.trans (a1 _ m' k).2.symm))]
  · obtain ⟨ψ, b1Impl, b2Impl, b3Impl⟩ := MonodromyFramework.denSymInlInr _ ξ _ (hIsAlgebraicEqIsAlgebraicField _ m1) (ch _ m1)
    obtain ⟨r, tendstoGtAtTop, b4Impl⟩ := Metric.eventually_nhds_iff_ball.1 ((b1Impl.eventually_analyticAt.and b3Impl).and
      (b1Impl.continuousAt.eventually (b2Impl.self_of_nhds.symm ▸ U.isOpen.mem_nhds m1 :)))
    have pointSubmoduleLePow : AnalyticOnNhd ℂ (φ ∘ ψ) (ball (ξ v₁) r) := fun z u => (h.1 _ (b4Impl z u).2).comp (b4Impl z u).1.1
    refine (MonodromyFramework.fderivGtInlInr_2.1 _ _ _ (Pi.single k 1) isOpen_ball pointSubmoduleLePow (h.2.2.imp fun P p => ⟨p.1, fun z u =>
      (congrArg (subInProof_4 P · (φ (ψ z))) (b4Impl z u).1.2.symm).trans (p.2 _ (b4Impl z u).2)⟩)).imp fun P p => ⟨p.1,
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v m => OptimalSubvarieties.UniformizingMaps.P.analyticAtGt_10 (hIsAlgebraicEqIsAlgebraicField v m)
        (((ContinuousLinearMap.id ℂ (submoduleInProof_9 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1)) P) cn m1 ?_⟩
    filter_upwards [b2Impl.eventually_nhds, U.isOpen.mem_nhds m1, (hIsAlgebraicEqIsAlgebraicField _ m1).continuousAt.eventually (ball_mem_nhds _ tendstoGtAtTop)] with y c1 c2 c3Impl
    refine (congrArg (subInProof_4 P _) ?_).trans (p.2 _ c3Impl)
    rw [← EventuallyEq.fderiv_eq (f₁ := (φ ∘ ψ) ∘ ξ) (f := φ) (c1.mono fun _ u => congrArg φ u),
      fderiv_comp y (pointSubmoduleLePow _ c3Impl).differentiableAt (hIsAlgebraicEqIsAlgebraicField y c2).differentiableAt]
    exact congrArg _ (a1 y c2 k).2
end

theorem symGt (a : SubmoduleFrameSubalgebraEmbGraphData) (j : Jb) {g r M L c₀} (Y : OptimalSubvarieties.UniformizingMaps.MatrixIsOpenConvexIsConnectedData g r M L c₀) :
    HasDerivAtCondition Y.U.Ω (fun v => totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ (sym v)) (fun v => matrixInProof_37 (sym v) * lo (g + r)) (matrixInProof_37 (0 : Pt (g + r)) * lo (g + r)) 1 := by
  obtain ⟨eW, specOfHom⟩ := Y.full.all
  have m1 := Y.C.sub Y.C.mem
  have ch := eW ▸ Y.C.chartImpl
  have hx : ∀ k, (Y.U.x · k) ∈ coeffIffRange Y.U Y.C.f := fun k => ⟨fun v m => analyticAt_pi_iff.1 (Y.U.analyticAtGtPolynomial v m) k,
    fun γ c v m => congrFun (Y.U.intermediateFieldAlgebraicNumbers γ c v m).2 k, eW ▸ Y.C.coeffNeEval k⟩
  obtain ⟨k, ψ, a1, a2⟩ := rangeEqTop Y.mu.conn m1 ch a.G.f.conjInProof_12 a.G.f.coeffX_11 Y.mu.sep hx
  obtain ⟨submoduleExpIdentity_4, b1Impl, b2Impl⟩ := analyticAtIdentity_3 Y.mu.conn m1 ch j.exactsSubmoduleIdentity
  have hψ : ∀ o, (fun v => Sum.elim (Y.U.x v) (ψ v) o) ∈ coeffIffRange Y.U Y.C.f := fun o => o.rec hx a1
  choose p hp using fun k o => a2 _ (b2Impl k _ (hψ o))
  choose powBoundInProof_14 hB using Y.full.isTranscendenceBasisEqTrdeg
  refine ⟨Y.U.isOpen, _, inferInstance, .inl ∘ Y.ι, fun v => Sum.elim (Y.U.x v) (ψ v), fun v => (Y.C.subgroupInProof_15 v)⁻¹, submoduleExpIdentity_4,
    fun k o => rename .inr (p k o), fun k => of fun i l => -X (.inl (powBoundInProof_14 k i l)),
    zIdentity_60 Y.mu.conn m1 ch a.G.f.conjInProof_12 (i := .inl) (fun _ _ => rfl) hψ, fun v m => ?_⟩
  have d := (Y.C.ne v (eW.ge m)).2
  have e1 : Y.C.subgroupInProof_15 v * matrixInProof_37 (0 : Pt (g + r)) = matrixInProof_37 (sym v) * (Y.C.subgroupInProof_15 v).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Y.C.subgroupInProof_15 v), Y.C.flag v m]
    simp [matrixInProof_37, fromBlocks_mul_fromRows, fromRows_mul]
  have e2 : matrixInProof_37 (0 : Pt (g + r)) = (Y.C.subgroupInProof_15 v)⁻¹ * matrixInProof_37 (sym v) * (Y.C.subgroupInProof_15 v).toBlocks₂₂ := by
    rw [Matrix.mul_assoc, ← e1, nonsing_inv_mul_cancel_left _ _ d.isUnit]
  have e3Impl := mul_eq_one_comm.1 (((Matrix.mul_assoc _ _ _).trans (congrArg _ e2.symm)).trans (matrixEqOne_74 0))
  refine ⟨⟨funext (Y.rat v m).2, ?_, ?_, (one_mul _).trans (mul_one _).symm⟩, fun o => (hψ o).1 v m,
    (isUnit_nonsing_inv_det _ d.isUnit).ne_zero, subringInProof_2.fderivIdentity (fun i l => Y.C.subgroupInProof_30 i l v m) d, (b1Impl v m).1, fun k => ⟨((b1Impl v m).2 k).1,
      fun o => (hp k o v m).trans (evalIdentity_48 _ _ _).symm, fun i l => congrFun (congrFun
        ((MonodromyFramework.inlInrSubmoduleMatrix_2 ℂ _ _ Y.C.subgroupInProof_15 v _ (fun i l _ u => u ▸ Y.C.subgroupInProof_30 i l v m) d).1.trans ?_) i) l⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _⁻¹, ← Matrix.mul_assoc (lo (g + r)), ← Matrix.mul_assoc (matrixInProof_37 (0 : Pt (g + r))), e2, Matrix.mul_assoc _ _ (lo (g + r) * _), e3Impl, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv _ d.isUnit, ← Matrix.mul_assoc (Y.C.subgroupInProof_15 v), e1, Matrix.mul_assoc _ (Y.C.subgroupInProof_15 v), ← Matrix.mul_assoc (Y.C.subgroupInProof_15 v), e1]
    simp only [Matrix.mul_assoc, matrixEqA_3]
  · have c := Y.C.conn v (eW.ge m) (submoduleExpIdentity_4 k v)
    have c' := ((b1Impl v m).2 k).2
    rw [fderiv_pi fun p => ((hx _).1 v m).differentiableAt] at c'
    simp only [specOfHom, Pi.one_apply, _root_.inv_one, one_smul, show ∀ p, fderiv ℂ (fun y => Y.U.x y (Y.C.f p)) v (submoduleExpIdentity_4 k v) = _ from congrFun c',
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    rw [c, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← neg_mul]
    exact congrArg (· * _) (Matrix.ext fun i l => by simp [hB k i l v m])

theorem HasDerivAtCondition.inlMemInr {ι ι' κ κ' N N' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype N] [DecidableEq N] [Fintype N']
    [DecidableEq N'] {O O'} {y : (ι → ℂ) → κ → ℂ} {y' : (ι' → ℂ) → κ' → ℂ} {p p'} {π : Matrix N N ℂ} {π' : Matrix N' N' ℂ}
    (h : HasDerivAtCondition O y p π 1) (h' : HasDerivAtCondition O' y' p' π' 1) : HasDerivAtCondition {v : ι ⊕ ι' → ℂ | v ∘ .inl ∈ O ∧ v ∘ .inr ∈ O'}
      (fun v (k : κ × κ') => y (v ∘ .inl) k.1 * y' (v ∘ .inr) k.2) (fun v => fromBlocks (p (v ∘ .inl)) 0 0 (p' (v ∘ .inr)))
      (fromBlocks π 0 0 π') (fromBlocks 1 0 0 0) := by
  obtain ⟨o, σ, _, e, x, H, submoduleExpIdentity_4, a, B, s, h⟩ := h
  obtain ⟨o', σ', _, e', x', H', submoduleExpIdentity_35, a', B', s', h'⟩ := h'
  let P := MvPolynomial ((σ ⊕ σ') ⊕ κ × κ') ℂ
  let b : ι ⊕ ι' → σ ⊕ σ' → P := Sum.elim (fun k => Sum.elim (fun o => rename (.inl ∘ .inl) (a k o)) 0)
    fun k => Sum.elim 0 fun o => rename (.inl ∘ .inr) (a' k o)
  let matrixLog := fun v : ι ⊕ ι' → ℂ => Sum.elim (Sum.elim (x (v ∘ .inl)) (x' (v ∘ .inr))) fun k : κ × κ' =>
    x (v ∘ .inl) (e k.1) * x' (v ∘ .inr) (e' k.2)
  let XXImpl : ι ⊕ ι' → (ι ⊕ ι' → ℂ) → _ := Sum.elim (fun k v => Sum.elim (submoduleExpIdentity_4 k (v ∘ .inl)) 0) fun k v => Sum.elim 0 (submoduleExpIdentity_35 k (v ∘ .inr))
  refine ⟨(o.preimage (continuousLinearMapProj_2 Sum.inl).continuous).inter (o'.preimage (continuousLinearMapProj_2 Sum.inr).continuous), (σ ⊕ σ') ⊕ κ × κ', inferInstance, .inr,
    matrixLog, fun v => fromBlocks (H (v ∘ .inl)) 0 0 (H' (v ∘ .inr)), XXImpl,
    fun k => Sum.elim (b k) fun c => X (.inl (.inl (e c.1))) * b k (.inr (e' c.2)) + X (.inl (.inr (e' c.2))) * b k (.inl (e c.1)),
    Sum.elim (fun k => fromBlocks ((B k).map (rename (.inl ∘ .inl))) 0 0 0) fun k => fromBlocks 0 0 0 ((B' k).map (rename (.inl ∘ .inr))),
    fun z r => ?_, fun v m => ?_⟩
  · obtain ⟨v, m, c⟩ := s (z ∘ .inl ∘ .inl) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.1))
    obtain ⟨v', m', c'⟩ := s' (z ∘ .inl ∘ .inr) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.2))
    refine ⟨Sum.elim v v', ⟨m, m'⟩, funext ?_⟩
    rintro ((o | o) | k)
    exacts [congrFun c o, congrFun c' o, by
      have := r (X (.inl (.inl (e k.1))) * X (.inl (.inr (e' k.2))) - X (.inr k)) fun _ _ => by simp [matrixLog]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero] at this
      exact (congrArg₂ (· * ·) (congrFun c _) (congrFun c' _)).trans this]
  obtain ⟨⟨c1, c2, c3Impl, -⟩, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound⟩ := h _ m.1
  obtain ⟨⟨d1, d2, d3, -⟩, mulLePow, valuationIdentity_8, valueEqZero_18, hPrimrecGtZip, eventuallyMem⟩ := h' _ m.2
  have r1 : ∀ f, eval (x (v ∘ .inl)) f = eval (matrixLog v) (rename (.inl ∘ .inl) f) := fun f => by rw [eval_rename]; rfl
  have r2 : ∀ f, eval (x' (v ∘ .inr)) f = eval (matrixLog v) (rename (.inl ∘ .inr) f) := fun f => by rw [eval_rename]; rfl
  have dt := (det_fromBlocks_zero₂₁ _ 0 _).trans_ne (mul_ne_zero ofNatCond_2 valuationIdentity_8)
  refine ⟨⟨funext fun k => congrArg₂ (· * ·) (congrFun c1 _) (congrFun d1 _), by simp only [fromBlocksIdentity_2, c2, d2],
    by simp only [fromBlocksIdentity_10 dt, fromBlocksIdentity_2, c3Impl, d3], by simp only [fromBlocksIdentity_2, mul_one, one_mul, mul_zero, zero_mul]⟩, ?_, dt, ?_, fun z => ?_,
    fun k => ⟨k.rec (fun k => analyticAtGtElim (analyticAtGt_4 _ (htFinrankBound k).1) analyticAt_const) fun k => analyticAtGtElim analyticAt_const (analyticAtGt_4 _ (eventuallyMem k).1), ?_, ?_⟩⟩
  · rintro ((o | o) | k)
    exacts [analyticAtGt_4 _ (ofNatCond o), analyticAtGt_4 _ (mulLePow o), (analyticAtGt_4 _ (ofNatCond _)).mul (analyticAtGt_4 _ (mulLePow _))]
  · rintro (i | i) (l | l)
    exacts [analyticAtGt_4 _ (dvdRflAlg i l), analyticAt_const, analyticAt_const, analyticAtGt_4 _ (valueEqZero_18 i l)]
  · obtain ⟨t, e1⟩ := dvdRflMk (z ∘ .inl)
    obtain ⟨t', e2⟩ := hPrimrecGtZip (z ∘ .inr)
    refine ⟨Sum.elim t t', funext ?_⟩
    rintro (i | i)
    exacts [by simpa [XXImpl] using congrFun e1 i, by simpa [XXImpl] using congrFun e2 i]
  · have f : ∀ o, fderiv ℂ (fun v => matrixLog v (.inl o)) v (XXImpl k v) = eval (matrixLog v) (b k o) := by
      rcases k with k | k <;> rintro (o | o)
      exacts [(fderivIdentity_28 _ (ofNatCond o) _).trans (((htFinrankBound k).2.1 o).trans (r1 _)), (fderivIdentity_28 _ (mulLePow o) _).trans ((map_zero _).trans (map_zero (eval _)).symm),
        (fderivIdentity_28 _ (ofNatCond o) _).trans ((map_zero _).trans (map_zero (eval _)).symm), (fderivIdentity_28 _ (mulLePow o) _).trans (((eventuallyMem k).2.1 o).trans (r2 _))]
    rintro (o | c)
    · exact f o
    simp only [Sum.elim_inr, map_add, map_mul, eval_X, ← f]
    exact congrArg (· (XXImpl k v)) (fderiv_fun_mul (analyticAtGt_4 Sum.inl (ofNatCond (e c.1))).differentiableAt (analyticAtGt_4 Sum.inr (mulLePow (e' c.2))).differentiableAt)
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_map, Matrix.map_zero _ (map_zero (eval _)), fromBlocksIdentity_2,
      zero_mul, Matrix.map_map, Function.comp_def (eval _), ← r1, ← r2] <;> rintro (i | i) (l | l)
    exacts [(fderivIdentity_28 _ (dvdRflAlg i l) _).trans ((htFinrankBound k).2.2 i l), by simp, by simp, (fderivIdentity_28 _ (valueEqZero_18 i l) _).trans (map_zero _),
      (fderivIdentity_28 _ (dvdRflAlg i l) _).trans (map_zero _), by simp, by simp, (fderivIdentity_28 _ (valueEqZero_18 i l) _).trans ((eventuallyMem k).2.2 i l)]
end MixedShimura.G
