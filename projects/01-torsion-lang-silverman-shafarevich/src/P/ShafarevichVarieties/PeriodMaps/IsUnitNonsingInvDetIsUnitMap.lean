import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace ContainsSpecialLinearCondition_4
variable {m n r N : ℕ}

theorem natDegreeNeEval (B : E n →L[ℂ] E n) (w : E n) (b : Fin n) : B w b = ∑ k, w k * B (Pi.single k 1) b := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [map_sum, Finset.sum_apply]

theorem detEqFromCols (A : Fin r → E (r * n) →L[ℂ] E n) (B : Fin r → E n →L[ℂ] E n) (D : E (r * n) →L[ℝ] E (r * n))
    (hD : ∀ w, D w = linearIndependentIdentity fun i => A i w) :
    (Matrix.of fun a b : Fin r × Fin n => B b.1 (A b.1 (Pi.single (finProdFinEquiv a) 1)) b.2).det =
      (∏ i, (Matrix.of fun a b => B i (Pi.single a 1) b).det) * (arithmeticEqMvPolynomial D).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin r) (Fin n)) (blockDiagonal _),
    ← det_transpose (arithmeticEqMvPolynomial D), ← det_submatrix_equiv_self finProdFinEquiv (arithmeticEqMvPolynomial D)ᵀ, mul_comm (_ : ℂ), ← det_mul]
  congr 1
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1, of_apply, natDegreeNeEval]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [arithmeticEqMvPolynomial, hD, linearIndependentIdentity, blockDiagonal_apply, -finProdFinEquiv_symm_apply]
  · intro i _ h
    simp [blockDiagonal_apply, h]
  · simp

theorem fderivIdentity_146 {τ : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAt ℂ (τ i) y) (w : E (r * n)) :
    fderiv ℝ (fun y => linearIndependentIdentity fun i => τ i y) y w = linearIndependentIdentity fun i => fderiv ℂ (τ i) y w := by
  have d : HasFDerivAt (fun y => linearIndependentIdentity fun i => τ i y) _ y := hasFDerivAt_pi.2 fun a =>
    hasFDerivAt_pi'.1 ((h (finProdFinEquiv.symm a).1).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (finProdFinEquiv.symm a).2
  rw [d.fderiv]
  rfl

theorem fderivIdentity_64 {F : E m → E N} {τ : E m → E n} {κ : E n → E n} {y : E m} {j : Fin N} {b : Fin n} (relIntermediateField : AnalyticAt ℂ F y)
    (analyticAtInProof_75 : AnalyticAt ℂ τ y) (analyticAtInProof_76 : AnalyticAt ℂ κ (τ y)) (e : ∀ᶠ z in 𝓝 y, F z j = κ (τ z) b) (k : Fin m) :
    natAbsEqFactorial F y k j = fderiv ℂ κ (τ y) (fderiv ℂ τ y (Pi.single k 1)) b :=
  congrArg (· (Pi.single k 1)) ((hasFDerivAt_pi'.1 relIntermediateField.differentiableAt.hasFDerivAt j).unique
    ((hasFDerivAt_pi'.1 (analyticAtInProof_76.differentiableAt.hasFDerivAt.comp y analyticAtInProof_75.differentiableAt.hasFDerivAt) b).congr_of_eventuallyEq e))

theorem analyticAtGt_33 (g : FlipCondition N) {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (j : Fin N) :
    AnalyticAt ℂ (fun z => (g *ᵥ p z) j) y :=
  analyticAt_pi_iff.1 (((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp h) j

theorem polynomialIdentity_3 {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (f : addSubmonoidInProof N) : AnalyticAt ℂ (fun z => eval (p z) f) y :=
  AnalyticAt.comp (g := fun x => eval x f) (AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)) h

end ContainsSpecialLinearCondition_4

open ContainsSpecialLinearCondition_4 in
theorem isUnitNonsingInvDetIsUnitMap : DepConditionSourceData → ConeTangentCondition → DetEtaleCoordinatesCondition → AddSubmonoidDetCondition_2 := by
  intro o t1 prodEqMul σ J J' G G' P Z ε hP pj G₁ X ε₁ g Ω patchInProof_2 g0Impl hg mvPowerSeriesPderiv
  obtain ⟨⟨e, he⟩, hl⟩ := prodEqMul σ J J' G G' P Z ε hP pj g⁻¹ (isUnit_nonsing_inv_det g (Ne.isUnit g0Impl)).ne_zero
  obtain ⟨hl1Impl, hl2Impl⟩ := hl e he
  have gg : ∀ x, g *ᵥ (g⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit g0Impl), one_mulVec]
  have ex : ∀ i z, ∃ x, ε₁ x = e i z := fun i z => by
    obtain ⟨x, m, r⟩ := pj.lines.2.le ⟨z, rfl⟩
    obtain ⟨⟨β, b⟩, h⟩ := hP.pts ℂ (RingHom.id ℂ) x ((o.sourceInProof_3 _ _ _ _).1.2 m)
    refine patchInProof_2.lines.2.ge ⟨_, (hg _).2 ?_, (he x m β z i b r.symm).symm⟩
    rw [gg]
    exact (o.sourceInProof_3 _ _ _ _).1.1 ((h β b).1 i)
  choose ψ hψ using ex
  obtain rfl : (fun i z => ε₁ (ψ i z)) = e := funext fun i => funext (hψ i)
  have actionInProof_13 : ∀ i, Continuous (ψ i) := fun i => patchInProof_2.lines.1.continuous_iff.2 (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨c, q, -, m, h⟩ := hl1Impl i z
    have h0 := h.self_of_nhds
    have : ContinuousAt (fun x => continuousLinearMapProj (q (c x))) z := ContinuousAt.comp (g := continuousLinearMapProj) (f := fun x => q (c x))
      ((o.sourceInProof_3 _ J G _).2.2.2.1 h0.2.1).1 (ContinuousAt.comp (g := q) h0.1.continuousAt (c.continuousAt m))
    refine this.congr ?_
    filter_upwards [(c.continuousAt m).eventually h, c.open_source.mem_nhds m] with x a b
    rw [a.2.2, c.left_inv b]
    rfl)
  refine ⟨ψ, he, actionInProof_13, fun z => ?_⟩
  obtain ⟨c, p₀, hc, hp⟩ : ∃ (c : EtaleCoordinates (σ.r * σ.n) Z.M), ∃ p₀, SourceChartAtCondition c ∧ IdealIndRenameBindData G' ε c p₀ z :=
    ((pj.differentiableAtGtTop _).1 (Z.differentiableAtGtTop z) z (mem_chart_source _ z)).elim fun p h => ⟨_, p, Z.differentiableAtGtTop z, h⟩
  have ex : ∀ i, ∃ (c' : EtaleCoordinates σ.n X.M), ∃ p₁, SourceChartAtCondition c' ∧ IdealIndRenameBindData G₁ ε₁ c' p₁ (ψ i z) := fun i =>
    ((patchInProof_2.differentiableAtGtTop _).1 (X.differentiableAtGtTop (ψ i z)) _ (mem_chart_source _ _)).elim fun p h => ⟨_, p, X.differentiableAtGtTop _, h⟩
  choose c' p₁ hc' hp₁ using ex
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) (P.h β) ≠ 0 := (hP.pts ℂ (RingHom.id ℂ) _ ((o.sourceInProof_3 _ _ _ _).1.2 h0.2.1)).1
  have submoduleGt_4 := (polynomialIdentity_3 h0.1.1 (P.h β)).continuousAt.eventually_ne hβ
  let κ : Fin σ.r → E σ.n → E σ.n := fun i u b => (g *ᵥ p₁ i u) (σ.S β i b) / (g *ᵥ p₁ i u) (σ.l β i)
  have k : ∀ i, AnalyticAt ℂ (summableBound (ψ i) c (c' i)) (c z) ∧ AnalyticAt ℂ (κ i) (summableBound (ψ i) c (c' i) (c z)) ∧
      ∀ᶠ y in 𝓝 (c z), ∀ b, P.mvPolynomialEqAeval (RingHom.id ℂ) β (p₀ y) i (σ.S β i b) = κ i (summableBound (ψ i) c (c' i) y) b := fun i => by
    have mvPowerSeriesConstantCoeff_5 : summableBound (ψ i) c (c' i) (c z) = c' i (ψ i z) := congrArg (fun x => c' i (ψ i x)) (c.left_inv hp.1)
    have addBound_2 : Tendsto (fun y => ψ i (c.symm y)) (𝓝 (c z)) (𝓝 (ψ i z)) :=
      (actionInProof_13 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
    have cardEqD : Tendsto (summableBound (ψ i) c (c' i)) (𝓝 (c z)) (𝓝 (c' i (ψ i z))) :=
      ((c' i).continuousAt (hp₁ i).1).tendsto.comp addBound_2
    have im : AnalyticAtFderivCondition_2 (p₁ i) (summableBound (ψ i) c (c' i) (c z)) := by
      rw [mvPowerSeriesConstantCoeff_5]
      exact (hp₁ i).2.self_of_nhds.1
    have hq := (hl2Impl c p₀ z β i hc hp hβ).2.2
    obtain ⟨analyticAtInProof_75, s, -, mvPolynomialSubring⟩ := (o.hMap_61 _ _ _ (p₁ i) _ _ _ im hq.self_of_nhds.1).1 (by rw [ContinuousAt, mvPowerSeriesConstantCoeff_5]; exact cardEqD)
      hq.self_of_nhds.2.1 (by
        filter_upwards [hq, cardEqD.eventually (hp₁ i).2, addBound_2.eventually ((c' i).open_source.mem_nhds (hp₁ i).1)] with y a b l
        exact a.2.2.trans (b.2.2.1.trans (congrArg ε₁ ((c' i).left_inv l))).symm)
    have e2 : ∀ᶠ y in 𝓝 (c z), s y * (g *ᵥ p₁ i (summableBound (ψ i) c (c' i) y)) (σ.l β i) = 1 ∧
        ∀ j, P.mvPolynomialEqAeval (RingHom.id ℂ) β (p₀ y) i j = s y * (g *ᵥ p₁ i (summableBound (ψ i) c (c' i) y)) j := by
      filter_upwards [mvPolynomialSubring, submoduleGt_4] with y a b
      have t := congrArg (g *ᵥ ·) a.2
      simp only [gg, mulVec_smul] at t
      refine ⟨(congrFun t _).symm.trans ?_, congrFun t⟩
      rw [GenData.mvPolynomialEqAeval, ((hP.hom β).2.2 i).1]
      exact div_self b
    refine ⟨analyticAtInProof_75, analyticAt_pi_iff.2 fun b => (analyticAtGt_33 g im.1 _).div (analyticAtGt_33 g im.1 _)
      (right_ne_zero_of_mul_eq_one e2.self_of_nhds.1), e2.mono fun y a b => ?_⟩
    rw [a.2, eq_inv_of_mul_eq_one_left a.1, inv_mul_eq_div]
  refine ⟨c, c', fun y => eval (p₀ y) (P.u β) / eval (p₀ y) (P.h β) *
    ∏ i, (Matrix.of fun a b => fderiv ℂ (κ i) (summableBound (ψ i) c (c' i) y) (Pi.single a 1) b).det, hc, hp.1,
    (AnalyticAt.eventually_analyticAt ?_).mono fun _ h => h.differentiableAt,
    fun i => ⟨hc' i, (hp₁ i).1, (k i).1.eventually_analyticAt.mono fun _ h => h.differentiableAt⟩, ?_⟩
  · refine ((polynomialIdentity_3 h0.1.1 _).div (polynomialIdentity_3 h0.1.1 _) hβ).mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    refine (xNeZeroIsHomogeneousXNotMem.contDiffAtGtDet (k := ω) fun a b => AnalyticAt.contDiffAt ?_).analyticAt
    exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := fun u => natAbsEqFactorial (κ i) u a) (xNeZeroIsHomogeneousXNotMem.analyticAtInProof_15 (k i).2.1 a) (k i).1) b
  · filter_upwards [((o.injectiveNeSubmatrix _ _ 0 _ _ G' ε c c p₀ p₀ z).1 hp).2, c.eventually_right_inverse' hp.1, submoduleGt_4, hp.2,
      eventually_all.2 fun i => (k i).1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).1.continuousAt.eventually (k i).2.1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).2.2.eventually_nhds] with y a b h1 h2 h3 h4 h5
    have t := mvPowerSeriesPderiv.2 c p₀ _ β hc a (by rw [b]; exact h1)
    rw [b] at t
    obtain ⟨u1, primrecGtUnpair⟩ := (t1 σ J J' G G' P Z ε hP pj).2.2 p₀ y β h2.1.1 h1
    rw [t, primrecGtUnpair, mul_assoc, ← detEqFromCols _ _ _ (fderivIdentity_146 h3)]
    congr 2
    ext a b
    exact fderivIdentity_64 (u1 b.1) (h3 b.1) (h4 b.1) ((h5 b.1).mono fun _ h => h b.2) _

end ProjectiveVarieties.Hodge
