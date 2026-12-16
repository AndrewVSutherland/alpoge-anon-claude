import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MatrixPowerSeries
import P.PureShimuraVarieties.GaloisActionOnPoints.Chart

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.M
open PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.L Matrix Topology Filter MvPolynomial
open AutomorphicForms.P (subalgebraInProof_6)

variable {D : Dt} {addSubgroupLam : D.BaseBaseIsAlgebraicYData} {s : submoduleInProof_7} {M k κ : ℕ} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {w : ℂ → MatrixMvPolynomialCondition D.n ℝ} {ε : ℝ}
theorem subringGtMul (a : D.subringInProof_4 M k f) (b : D.subringInProof_4 M κ f') : D.subringInProof_4 M (k + κ) fun x => f x * f' x :=
  ⟨(subalgebraInProof_6 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem subringGtPow (a : D.subringInProof_4 M k f) (n : ℕ) : D.subringInProof_4 M (k * n) fun x => f x ^ n :=
  ⟨(subalgebraInProof_6 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem subringGt_2 {ι : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} (w : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (i : ι) : D.subringInProof_4 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem subMembershipLePow (h : k ∣ M) : D.subMembership M ≤ D.subMembership k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem analyticAtGtEval {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem evalIdentity_413 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem analyticOnNhdGtMetric (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.castGtDet) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem metricIdentity_4 (memConnectedComponentInMem : MatrixLieCondition_2) {E : frameInProof s D} {y Z} (h : matrixInProof_9 s E 0 y) (l : addSubgroupInProof s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(memConnectedComponentInMem D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((memConnectedComponentInMem D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem aevalIdentity_55 {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : SubMatrixRelEqCases s t B ψ Z)
    (σ : ℂ →+* ℂ) : SubMatrixRelEqCases s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := kerRange a (PowerSeries.map σ)
    rw [Matrix.map_mul, (valuationLtOne (s := s) PowerSeries.C).expIdentity_6] at this
    simpa [Function.comp_def] using this
  · rw [← algebraMapIdentity_2]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem pNeNatDegree {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → subringInProof_2} {a a' : subringInProof_2}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom integralBound r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (integralBound.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom integralBound r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [integralBoundEqPowerSeries]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (integralBound.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (powerSeriesIdentity_33 a)).trans (o.symm.trans (powerSeriesIdentity_33 a').symm))))) ?_
  · rw [t, (redDataEq (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (redDataEq (b := 0)).2 (h'.mono fun z ⟨v, c, k1Impl, k2Impl, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, k2Impl, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [k1Impl]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (powerSeriesIdentity_33 _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem selInProof_4 (memConnectedComponentInMem : MatrixLieCondition_2) (baseMvPolynomial : TopMvPolynomialCondition) (evalGt : CharZeroFamCondition_2) (m0 : AdelicGaloisAction.modelInProof_2) : SubmoduleMatrixCondition_9 := by
  intro D addSubgroupLam s K N g x y E σ u M S Z w w' selImpl M0 M3Impl h mvPolynomialBound_2 sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := matrixZeroSmul memConnectedComponentInMem D addSubgroupLam s K N g x y E _ w h l
  obtain ⟨ψ', b1Impl, b2Impl, b3Impl, t'⟩ := matrixZeroSmul memConnectedComponentInMem D addSubgroupLam s K N g x y E _ w' h l'
  obtain rfl := toPIdentityMapMul D addSubgroupLam s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((mvPolynomialBound_2 r).trans (b1Impl r).symm))
    (fun c => by simp [a2, b2Impl, mvPolynomialBound_2]) (aevalIdentity_55 a3 σ) b3Impl
  obtain ⟨finsuppStrictBound, ε, e0, b⟩ := metricIdentity_4 memConnectedComponentInMem (matrixInProof_248 h) l
  obtain ⟨hNormIdentity_3, ε', e0Impl, b'⟩ := metricIdentity_4 memConnectedComponentInMem (matrixInProof_248 h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have hValueNeZero_52 := Metric.mem_ball_self (x := (0 : ℂ)) e0Impl
  have B := (addSubgroupLam.base M M0 M3Impl).1
  obtain ⟨k, wt⟩ : ∃ k, mvPolynomialInProof_2.submoduleInProof_3 D 3 (addSubgroupLam.θ 3) k := (addSubgroupLam.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨mvPolynomialInProof, full⟩⟩ := B.full
  · exact absurd mvPolynomialInProof (lt_irrefl 0)
  have θ : D.subringInProof_4 M k fun x => addSubgroupLam.θ 3 x g.i := ⟨(subringGt_2 wt _).1, fun γ c => (subringGt_2 wt _).2 γ (subMembershipLePow M3Impl c)⟩
  obtain ⟨A, -, li⟩ := addSubgroupLam.lin M σ y y u M0 M3Impl mk
  have mapDomainEqDegree : ∀ x x', addSubgroupLam.CoreConditionGeneralPosition σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ addSubgroupLam.θ M x') (map σ Q) = c ^ n * σ (eval (addSubgroupLam.θ M x) Q)) ∧ (addSubgroupLam.θ 3 x' g.i ≠ 0 → addSubgroupLam.θ 3 x g.i ≠ 0) ∧
      ∀ j, SiegelModularVarieties.F.totalDegreeEqAeval (addSubgroupLam.θ 3) g.i x' j = σ (SiegelModularVarieties.F.totalDegreeEqAeval (addSubgroupLam.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (addSubgroupLam.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (addSubgroupLam.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact evalIdentity_413 o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [SiegelModularVarieties.F.totalDegreeEqAeval, e, mul_div_mul_left _ _ n]⟩
  have analyticAtGtPolynomial := analyticAtGtEval (F := fun z => addSubgroupLam.θ M (w' z)) (fun j => analyticOnNhdGtMetric b' (B.differentiableAtGtTop j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (AdelicGaloisAction.linExpSym addSubgroupLam) σ y y u mk).1
  choose! β hβ using fun x' m => (((addSubgroupLam.lin M _ _ _ _ M0 M3Impl mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : addSubgroupLam.CoreConditionGeneralPosition σ u M x x')
  have n := (baseThreePosNe h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ addSubgroupLam.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((analyticOnNhdGtMetric b θ.1 0 z0).continuousAt.eventually_ne (finsuppStrictBound ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, addSubgroupLam.CoreConditionGeneralPosition σ u M (β (w' z)) (w' z) ∧ addSubgroupLam.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((analyticOnNhdGtMetric b' θ.1 0 hValueNeZero_52).continuousAt.eventually_ne (hNormIdentity_3 ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (mapDomainEqDegree _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have matrixInProof_43 : addSubgroupLam.CoreConditionGeneralPosition σ u M y (w' 0) := ⟨u, hNormIdentity_3.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (evalGt D M _ _ _ M0 M3Impl B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 e0Impl) fun z m => ⟨_, ⟨(mapDomainEqDegree _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := baseMvPolynomial D addSubgroupLam k M ((e + 1) * j) _ g.i selImpl wt M0 M3Impl
    (mul_comm k _ ▸ subringGtPow ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (matrixInProof_248 h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have mNePolynomial : ∀ G, D.subringInProof_4 M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * addSubgroupLam.θ 3 y g.i ^ (m' * e) = eval (addSubgroupLam.θ M y) Q := fun G a => (full _ _).1 (by
    convert subringGtMul a (subringGtPow θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, q1Impl, q2Impl⟩ := mNePolynomial _ (subringGtPow θ m')
  have key : ∀ i, ∃ a a' : subringInProof_2, (∀ z, ev z a = G i (w z) / addSubgroupLam.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / addSubgroupLam.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, q3Impl, q4Impl⟩ := mNePolynomial _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', addSubgroupLam.CoreConditionGeneralPosition σ u M x x' → addSubgroupLam.θ 3 x g.i ≠ 0 → eval (A *ᵥ addSubgroupLam.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ addSubgroupLam.θ M x') (map σ Q) / eval (A *ᵥ addSubgroupLam.θ M x') (map σ Q₀) = σ (G i x / addSubgroupLam.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := mapDomainEqDegree x x' a
      rw [d _ _ q1Impl, d _ _ q3Impl, ← q2Impl x q, ← q4Impl x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (analyticOnNhdGtMetric b (g2 i).1.1 0 z0).fun_div ((analyticOnNhdGtMetric b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (finsuppStrictBound ▸ n :))
    have ha' := (analyticAtGtPolynomial (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 hValueNeZero_52).fun_div
      (analyticAtGtPolynomial (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 hValueNeZero_52) (val _ _ matrixInProof_43 n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, pNeNatDegree (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (sIdentity_42 (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (sIdentity_42 (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (mapDomainEqDegree _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (mapDomainEqDegree _ _ k.1).1 k.2⟩, by subst finsuppStrictBound; exact (val _ _ matrixInProof_43 n).2, by subst finsuppStrictBound; exact r2]
  choose a a' k1Impl k2Impl k3 using key
  have := redDataEq.1 ((k3 true).symm.trans ((congrArg _ (redDataEq.2 (hS.mono fun z c => by
    rw [k1Impl, k1Impl, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (k3 false)))
  obtain ⟨c, c0, d⟩ := (mapDomainEqDegree _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((analyticAtGtPolynomial (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hValueNeZero_52 ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, k2Impl true, k2Impl false, v'] with z e1 e2 e3Impl ⟨e4, e5⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := mapDomainEqDegree _ _ e4
  rw [e2, e3Impl, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ e5), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ e5)), map_zero, mul_zero]; rfl

end PureShimura.PowerSeriesExpansions.M
