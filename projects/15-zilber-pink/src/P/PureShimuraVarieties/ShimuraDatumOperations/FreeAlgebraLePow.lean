import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.UniformBounds
import P.PureShimuraVarieties.ShimuraDatumOperations.FillRenameEq
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps MvPolynomial
open OptimalSubvarieties.UniformizingMaps.P (valueEqZero_223)

theorem zeroLocusGtEval {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    PolynomialMvPolynomialCondition_2 (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, intermediateFieldFrame, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 intermediateFieldFrame, fun z hz => ?_⟩
  have z1Impl := mem_zeroLocus_iff.1 hz _ h
  rw [subInProof_4, ← eval_eq_eval_mv_eval', ← z1Impl, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem submoduleEqW_2 (coreInProof_13 : PolynomialMvPolynomialCondition_4) (f1 : hcoordEach) (f3Impl : hscalarImpl) {G : MatrixMvPolynomialMatrixZeroLocus} {m d : Type} [Fintype m] [Fintype d] (U : IooCarrierCondition G m)
    {P : Ideal (MvPolynomial m ℂ)} (hZImpl : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : MvPolynomialEvalCondition_14 (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, PolynomialMvPolynomialCondition_2 (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (finsuppStrictBound : d → ℂ) (σ : (d → ℂ) → submoduleInProof_9 G),
    ∀ᶠ w in 𝓝 finsuppStrictBound, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R intermediateFieldFrame hR using t2
  obtain ⟨Q, hQ⟩ := coreInProof_13 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [intermediateFieldFrame j, j.elim])
  have q1Impl : ∀ z ∈ zeroLocus ℂ P, ∀ j, subInProof_4 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    valueEqZero_223 k (hR j z hz)
  obtain ⟨finsuppStrictBound, σ, b1Impl, b2Impl⟩ := f3Impl G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) hZImpl q1Impl fun w hw => by
    obtain ⟨z, z1Impl, z2Impl⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 q1Impl w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) z1Impl, z2Impl⟩
  exact ⟨finsuppStrictBound, Prod.fst ∘ σ, ((analyticAt_fst.comp b1Impl).eventually_analyticAt.and b2Impl).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem evalEqZero_106 (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (f2 : NumberFieldLamCondition) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof Y θ 𝒯) (hW : SiegelModularVarieties.F.Subvariety Y (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) (hW' : SiegelModularVarieties.F.ClosedImpl Y (SiegelModularVarieties.F.isHomogeneousIdentity θ) W')
    {y1Impl : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : y1Impl ∈ W ∩ elimCard_4 Y θ 𝒰) (ny : y1Impl ∉ W') :
    ∃ j : Fin (SiegelModularVarieties.F.dim Y (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) → κ, MvPolynomialEvalCondition_14 (W ∩ elimCard_4 Y θ 𝒰) (fun x => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x ∘ j) ∧
      (∀ o, PolynomialMvPolynomialCondition_2 (W ∩ elimCard_4 Y θ 𝒰) (fun x => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x ∘ j) fun x => elimCard_2 θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ elimCard_4 Y θ 𝒰, x ∈ W' → eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ elimCard_4 Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ y1Impl) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (TorCondition.hsmImpl hG _ _)
  have primrecGtEncode : ∀ x, eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [SiegelModularVarieties.F.totalDegreeEqAeval, Finset.prod_div_distrib]
  have existsIsUnitFactorial_2 : ∀ x ∈ elimCard_4 Y θ 𝒰, eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    primrecGtEncode x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((k2Impl _ κ _ θ 𝒯 finsuppAntidiagIffDegree).2 c₀).1 W hW ⟨y1Impl, hy.1, nz _ hy.2⟩).1
  have rk := (k1Impl κ _ pr).1
  rw [← (kroneckerMapEqTrace _ κ _ θ 𝒯 finsuppAntidiagIffDegree).2 W c₀ hW ⟨y1Impl, hy.1, nz _ hy.2⟩] at rk
  generalize SiegelModularVarieties.F.dim Y (SiegelModularVarieties.F.isHomogeneousIdentity θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have idealMvPolynomial : ∀ x ∈ W ∩ elimCard_4 Y θ 𝒰, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x ∈ zeroLocus ℂ (SiegelModularVarieties.F.existsDifferentiableOnMetric θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : MvPolynomialEvalCondition_14 (W ∩ elimCard_4 Y θ 𝒰) fun x => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, primrecGtEncode, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => existsIsUnitFactorial_2 _ hy.2 (idealMvPolynomial _ hy _ e))
  have t2 : ∀ k, PolynomialMvPolynomialCondition_2 (zeroLocus ℂ (SiegelModularVarieties.F.existsDifferentiableOnMetric θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using zeroLocusGtEval (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, primrecGtUnpair⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (idealMvPolynomial x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (idealMvPolynomial _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (idealMvPolynomial x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := zeroLocusGtEval (j := j) (q := ∏ k ∈ 𝒰, X k) (primrecGtUnpair _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (existsIsUnitFactorial_2 x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (idealMvPolynomial x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, primrecGtEncode, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (idealMvPolynomial x a)⟩
theorem evalDistinct_36 {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {finsuppStrictBound : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 finsuppStrictBound, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (intermediateFieldFrame : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, tendstoGtAtTop, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨w1Impl, w2Impl⟩, submoduleExpSym⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall finsuppStrictBound r ∩ f ⁻¹' S i ∪ (ball finsuppStrictBound r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball finsuppStrictBound r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball finsuppStrictBound r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => intermediateFieldFrame
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds finsuppStrictBound tendstoGtAtTop) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 submoduleExpSym
  exact ⟨w, i, w2Impl, mem_of_superset (inter_mem (isOpen_ball.mem_nhds w1Impl) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem freeAlgebraLePow (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (coreInProof_13 : PolynomialMvPolynomialCondition_4) (f1 : hcoordEach) (f2 : NumberFieldLamCondition) (f3Impl : hscalarImpl) (pairIdentity_2 : MvPolynomialElimCardCondition) (subringInProof_26 : BasisDifferentiableCondition)
    (ub : UniformBoundsImpl) : G.ValuationConditionSubCondition := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' evalEqOne h0 _ evalEqFderiv
  obtain ⟨c, hc⟩ := subringInProof_26 D
  obtain ⟨a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hc M
  obtain ⟨y1Impl, hy1, ny⟩ := Set.not_subset.1 evalEqOne
  have x1 : y1Impl ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, s3Impl⟩ := valueEqZero_7 hB.model x1 (h0 y1Impl x1 ny)
  obtain ⟨U, -, mvPowerSeriesPderiv, hx, -⟩ := ub D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, hZImpl, hiff⟩ := (pairIdentity_2 _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨y1Impl, hy1, s3Impl⟩
  obtain ⟨j, t1, t2, R, intermediateFieldFrame, hR⟩ := evalEqZero_106 k1Impl k2Impl kroneckerMapEqTrace f2 hB.model hW hW' s2 ⟨hy1, s3Impl⟩ ny
  generalize SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W = d at j t1 t2 R intermediateFieldFrame hR ⊢
  have hxp : ∀ v, U.x v = elimCard_2 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨finsuppStrictBound, σ, b⟩ : ∃ (finsuppStrictBound : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 finsuppStrictBound, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ elimCard_4 D.X θ 𝒰 ∧ SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨finsuppStrictBound, σ, b⟩ := submoduleEqW_2 coreInProof_13 f1 f3Impl U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := hZImpl hz
      exact ⟨c.cd x, mvPowerSeriesPderiv ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (elimCard_2 θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := hZImpl hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨finsuppStrictBound, σ, b.mono fun w h => ?_⟩
    have k := mvPowerSeriesPderiv.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  obtain ⟨w, γ, w1Impl, w2Impl⟩ := evalDistinct_36 b (f := fun w => c.pt (σ w)) (S := fun γ : D.subMembership M => {x | arithmeticAction γ.1⁻¹ x - y ∈ submoduleInProof_2 V})
    (fun γ => (submoduleInProof_2 V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.analyticAtGtPolynomial.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := evalEqFderiv h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]; exact m.2⟩⟩) intermediateFieldFrame
  have submoduleExpSym := w2Impl.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually w2Impl
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have bjImpl := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) submoduleExpSym.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((bjImpl _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (bjImpl _ submoduleExpSym.2.1).2.1]
  refine ⟨(bjImpl _ submoduleExpSym.2.1).1, fun k => w1Impl (submoduleExpSym.2.2.2 ▸ hR _ submoduleExpSym.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(bjImpl _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨TorCondition.aevalMemO (AlgImpl.canonicalHeightsMulNonneg (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← TorCondition.arithmeticActionIdentity, mul_inv_cancel, TorCondition.arithmeticActionEqEval]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun submoduleExpSym.2.2.2 i).symm)⟩

end PureShimura.MonodromyFramework
