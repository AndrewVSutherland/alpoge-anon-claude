import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.CompletionCompletion

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory Polynomial
open UniformSpace hiding ball
open scoped ContDiff InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace LieCastCondition
section loc
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem subIdentity_138 {f g : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) (k : Fin n) : isPullbackSpec k (fun z => f z - g z) y = isPullbackSpec k f y - isPullbackSpec k g y := by
  rw [isPullbackSpec, isPullbackSpec, isPullbackSpec, fderiv_fun_sub p q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  module
theorem valueEqZero_1194 (B : V →L[ℂ] V) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (k : Fin n) : B (isPullbackSpec k f y) = 0 := by
  have e : ∀ v, B (fderiv ℝ f y v) = 0 := fderivEqZero_6 B p z
  rw [isPullbackSpec, map_smul, map_add, map_smul, e, e, smul_zero, add_zero, smul_zero]
variable [FiniteDimensional ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V}
theorem aevalIff_3 (continuousLinearMapInProof : SingleCondition) (k l : Fin n) (v : V) : G.b l (G.b' k v) + G.b' k (G.b l v) = if l = k then v else 0 := by
  have h := DFunLike.congr_fun ((continuousLinearMapInProof n V G).1 (cjImpl (totalDegreeEqElim l)) (Pi.single k 1)).2.1 v
  have e : (1 / 2 : ℂ) * (cjImpl (totalDegreeEqElim l) (Pi.single k 1 : E n) + I * cjImpl (totalDegreeEqElim l) (I • (Pi.single k 1 : E n))) = if l = k then 1 else 0 := by
    show (1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single k 1 : E n) l) + I * starRingEnd ℂ (I * (Pi.single k 1 : E n) l)) = _
    rw [Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I, mul_neg, I_mul_I]
      norm_num
    · rw [mul_zero, map_zero, mul_zero, add_zero, mul_zero]
  rw [e] at h
  refine h.trans ?_
  show (if l = k then (1 : ℂ) else 0) • v = _
  rw [ite_smul, one_smul, zero_smul]
theorem aevalIffMonoEq (continuousLinearMapInProof : SingleCondition) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, ∀ j, G.b' j (f x) = 0) (k : Fin n) : G.b' k (G.linearEquivOfLinearMap f y) = isPullbackSpec k f y := by
  have e : ∀ l, G.b' k (G.b l (isPullbackSpec l f y)) = if l = k then isPullbackSpec l f y else 0 := fun l => by
    have := aevalIff_3 (G := G) continuousLinearMapInProof k l (isPullbackSpec l f y)
    rwa [valueEqZero_1194 (G.b' k) p (z.mono fun _ h => h k), map_zero, zero_add] at this
  rw [NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, map_sum, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
variable {Z : submonoidInProof_2 n} (K : ModelInProof G Z)
def submatrixInProof (x : Z.M) : K.S →ₗ[ℂ] V := LinearMap.proj (R := ℂ) (φ := fun _ => V) x ∘ₗ K.ι
def toPArithmeticAction (c : EtaleCoordinates n Z.M) (y : E n) : K.S →ₗ[ℂ] V := (G.Γ (toP c y) : V →ₗ[ℂ] V) ∘ₗ submatrixInProof K (c.symm y)
variable (H : BinaryPolynomialSourceConditionSub)
include H
theorem arithmeticActionImpl (s : K.S) : K.ι (K.P.N s) = (fun x => G.N (K.ι s x)) ∧ K.ι (K.P.h s) = fun x => G.h (K.ι s x) :=
  ⟨funext ((H.repCondition n V G Z K).1 (fun _ => G.N) ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ List.mem_cons_self) s),
    funext ((H.repCondition n V G Z K).1 (fun _ => G.h) ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) s)⟩
theorem smImpl (s : K.S) {c : EtaleCoordinates n Z.M} (h : SourceChartAtCondition c) {y : E n} (m : y ∈ c.target) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c h).1 y m).1
theorem mulEqPow_2 (s : K.S) {c : EtaleCoordinates n Z.M} (h : SourceChartAtCondition c) {y : E n} (m : y ∈ c.target) (j : Fin n) : G.b' j (G.rep (K.ι (degreeOfEqMinpoly n 0 (K.P.N - K.P.h) s)) c y) = 0 := by
  obtain ⟨d1, -, d2, -⟩ := (H.MatrixIntermediateFieldCondition_2 n V G Z).2.1 c ((H.D1 n Z).1 c h).1 y m
  have d3 := ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c h y m).2.2.1
  have e : G.rep (K.ι (degreeOfEqMinpoly n 0 (K.P.N - K.P.h) s)) c y = degreeOfEqMinpoly n 0 (G.N - G.h) (G.rep (K.ι s) c y) := (aevalIdentity_132 (toPArithmeticAction K c y) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => by
    have a1 : G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) := by rw [(arithmeticActionImpl K H s).1, (d1 fun _ => G.N).2.1 (K.ι s), d3]
    have a2 : G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by rw [(arithmeticActionImpl K H s).2, (d1 fun _ => G.h).2.1 (K.ι s), d2]
    exact (map_sub (toPArithmeticAction K c y) (K.P.N s) (K.P.h s)).trans (congrArg₂ (· - ·) a1 a2 :)) (Lagrange.basis (Finset.range (n + 1)) (existsIdealMvPolynomial n) 0) s :)
  rw [e]
  refine ((H.MinpolyIdentitySubDepCondition n V G).2.2.1 _).1 ?_ j
  have := ((H.A1 _ n (G.N - G.h)).2.2.1 (H.MinpolyIdentitySubDepCondition n V G).1).1 0 0
  rw [if_pos rfl] at this
  exact (DFunLike.congr_fun this (G.rep (K.ι s) c y) :)
theorem shift (s : K.S) : K.P.grpOver (degreeOfEqMinpoly n 0 (K.P.N - K.P.h) s) = degreeOfEqMinpoly n 1 (K.P.N - K.P.h) (K.P.grpOver s) := by
  obtain ⟨-, -, -, -, -, -, -, -, w1Impl, -, w2Impl, -⟩ := H.B1Impl K.S K.P ((H.IdealMvPolynomialCondition_5 n V G Z).2 K).1.1
  have g : AevalLagrangeCondition n (padicIntIffValuation (K.P.N - K.P.h)) := (aevalIdentity_425 _ _).trans (LinearMap.ext fun s => K.inj (funext fun x => by
    have := aevalIdentity_132 (submatrixInProof K x) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => (map_sub (submatrixInProof K x) (K.P.N s) (K.P.h s)).trans
      (congrArg₂ (· - ·) (congrFun (arithmeticActionImpl K H s).1 x) (congrFun (arithmeticActionImpl K H s).2 x) :)) (Lagrange.nodal (Finset.range (n + 1)) (existsIdealMvPolynomial n)) s
    rw [show aeval (G.N - G.h) (Lagrange.nodal (Finset.range (n + 1)) (existsIdealMvPolynomial n)) = 0 from (H.MinpolyIdentitySubDepCondition n V G).1] at this
    exact this.trans (congrFun (map_zero K.ι) x).symm))
  have w : submoduleInProof_3 (padicIntIffValuation (K.P.N - K.P.h)) K.P.grpOver (-2) := by
    show (padicIntIffValuation K.P.N - padicIntIffValuation K.P.h) * K.P.grpOver - K.P.grpOver * (padicIntIffValuation K.P.N - padicIntIffValuation K.P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, show padicIntIffValuation K.P.N * K.P.grpOver - K.P.grpOver * padicIntIffValuation K.P.N = _ from w1Impl, show padicIntIffValuation K.P.h * K.P.grpOver - K.P.grpOver * padicIntIffValuation K.P.h = _ from w2Impl, ← sub_smul]
    exact congrArg (· • K.P.grpOver) (by norm_num : (-1 - 1 : ℂ) = -2)
  have := ((((H.A1 _ n _).2.2.1 g).2.2.2.2.2.2.1 _ w).2.1 0).symm
  rw [degreeOfEqMinpoly, degreeOfEqMinpoly, aevalIdentity_425, aevalIdentity_425] at this
  exact (DFunLike.congr_fun this s :)
theorem isOpenMemTarget {t : ℕ → K.S} {a : K.S} (h1 : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0)) (h2 : Tendsto (fun j => K.P.grpOver (t j) - a) atTop (𝓝 0))
    {c : EtaleCoordinates n Z.M} (h : SourceChartAtCondition c) (ty : ∀ j, ∀ y ∈ c.target, ∀ k, G.b' k (G.rep (K.ι (t j)) c y) = 0) {y₀ : E n} (m : y₀ ∈ c.target) {f : E n → V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.linearEquivOfLinearMap f y = G.rep (K.ι a) c y) :
    ∃ (U : Set (E n)) (F : E n → V), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ContDiffOn ℝ ∞ F U ∧ (∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U) ∧
      Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0) := by
  have ht : ∀ᶠ y in 𝓝 y₀, y ∈ c.target := c.open_target.mem_nhds m
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and ht)
  obtain ⟨R, rfl⟩ : ∃ R, r = 3 * R := ⟨r / 3, by ring⟩
  have intermediateFieldFrame : 0 < R := by linarith
  have s2 : closedBall y₀ (2 * R) ⊆ ball y₀ (3 * R) := closedBall_subset_ball (by linarith)
  have s1 : ball y₀ R ⊆ closedBall y₀ (2 * R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨C, -, hC⟩ := (H.hMap_22 n V G Z K).2.2.1 c _ ((H.D1 n Z).1 c h).1 (isCompact_closedBall y₀ (2 * R)) fun y u => (hr _ (s2 u)).2
  have valuationLePow : ∀ (s : K.S) (g : E n → V) (M : ℝ), (∀ y ∈ ball y₀ (2 * R), ‖g y‖ ≤ M * ‖G.rep (K.ι s) c y‖) → ∫ y in ball y₀ (2 * R), ‖g y‖ ^ 2 ≤ M ^ 2 * C * ‖s‖ ^ 2 := fun s g M l => by
    have co : ContinuousOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := fun y u => ((smImpl K H s h (hr _ (s2 u)).2).continuousAt.norm.pow 2).continuousWithinAt
    have i : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := co.integrableOn_compact (isCompact_closedBall _ _)
    rw [mul_assoc]
    exact (mono measurableSet_ball (i.mono_set ball_subset_closedBall) l).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) ball_subset_closedBall.eventuallyLE).trans (hC s).1) (sq_nonneg M))
  have cd : ∀ j, ∀ y ∈ ball y₀ (3 * R), ContDiffAt ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - f y) y := fun j y u => (smImpl K H _ h (hr _ u).2).sub (hr _ u).1.1
  obtain ⟨w, w1Impl, w2Impl, M, submoduleExpSym⟩ := H.E7 n V y₀ R (fun j y => G.rep (K.ι (t j)) c y - f y) intermediateFieldFrame (fun j y u => (cd j y u).contDiffWithinAt)
    (fun ε e => ((sq0Impl h1 (1 ^ 2 * C)).eventually (eventually_le_nhds e)).mono fun p l => (valuationLePow (t p.1 - t p.2) _ 1 fun y _ => by
      rw [one_mul, sub_sub_sub_cancel_right]
      exact (congrArg norm (map_sub (toPArithmeticAction K c y) (t p.1) (t p.2))).ge).trans l)
    fun k => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => valuationLePow (K.P.grpOver (t j) - a) _ ‖G.b' k‖ fun y u => by
      have u' := s2 (ball_subset_closedBall u)
      have p := (smImpl K H (t j) h (hr _ u').2).differentiableAt (by simp)
      have q := (hr _ u').1.1.differentiableAt (by simp)
      have nb : ∀ᶠ x in 𝓝 y, x ∈ ball y₀ (3 * R) := isOpen_ball.mem_nhds u'
      rw [subIdentity_138 p q, ← aevalIffMonoEq H.MvPolynomialIdealCondition p (nb.mono fun x v => ty j x (hr _ v).2), ← aevalIffMonoEq H.MvPolynomialIdealCondition q (nb.mono fun x v => (hr _ v).1.2.1), (hr _ u').1.2.2,
        ← ((H.repCondition n V G Z K).2.2.2.2.2.2.2.2 c (t j) h y (hr _ u').2).1, ← map_sub]
      exact ((G.b' k).le_opNorm _).trans_eq (congrArg (‖G.b' k‖ * ‖·‖) (map_sub (toPArithmeticAction K c y) (K.P.grpOver (t j)) a).symm)) (sq0Impl h2 _)
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have submoduleInProof_20 : ContDiffOn ℝ ∞ w (ball y₀ R) := (H.A0Impl (E n) V w _ isOpen_ball w1Impl).restrict_scalars ℝ
  refine ⟨ball y₀ R, fun y => f y + w y, isOpen_ball, mem_ball_self intermediateFieldFrame, fun y u => (hr _ (s2 (s1 u))).2,
    ContDiffOn.add (fun y u => (hr _ (s2 (s1 u))).1.1.contDiffWithinAt) submoduleInProof_20, fun j => ?_, by simpa only [sub_sub] using w2Impl⟩
  have co : ContinuousOn (fun y => G.rep (K.ι (t j)) c y - f y) (closedBall y₀ (2 * R)) := fun y u => (cd j y (s2 u)).continuousAt.continuousWithinAt
  simp only [← sub_sub]
  exact integrableOnGtNorm (isCompact_closedBall _ _) isOpen_ball s1 co submoduleInProof_20.continuousOn submoduleExpSym
theorem iteratedPreimage {t : ℕ → K.S} {c : EtaleCoordinates n Z.M} (h : SourceChartAtCondition c) {U A : Set (E n)} {F : E n → V} {χ : E n → ℝ} (o : IsOpen U) (s1 : A ⊆ U) (s2 : U ⊆ c.target) (existsSubalgebraIsAlgebraic : IsCompactContDiffCondition A χ)
    (d : ContDiffOn ℝ ∞ F U) (i : ∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U)
    (l : Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0)) : ∃ (τ : ℕ → K.S) (s : K.S), Tendsto τ atTop (𝓝 s) ∧
      ∀ j x, K.ι (τ j) x = c.source.indicator (fun x => χ (c x)) x • K.ι (t j) x := by
  have sc := ((H.D1 n Z).1 c h).1
  have mapMulMulNeZeroEq : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → IsCompactContDiffCondition A fun y => χ y • g y := fun g u =>
    (H.MatrixSubringIdentityCondition.2 n V A U g existsSubalgebraIsAlgebraic.1 o s1 u).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ existsSubalgebraIsAlgebraic
  have ex : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ∃ s, K.ι s = G.ext c fun y => χ y • g y := fun g u =>
    (K.range _).2 ((H.D2 n V G Z).2.2.2 c A _ sc (s1.trans s2) (mapMulMulNeZeroEq g u)).1
  have disjointCen : ∀ j, ContDiffOn ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - F y) U := fun j => ContDiffOn.sub (fun y u => (smImpl K H _ h (s2 u)).contDiffWithinAt) d
  obtain ⟨s, hs⟩ := ex F d
  choose τ hτ using fun j => ex _ (disjointCen j)
  obtain ⟨C, -, hC⟩ := (H.hMap_22 n V G Z K).2.2.1 c A sc existsSubalgebraIsAlgebraic.1 (s1.trans s2)
  have z : Tendsto τ atTop (𝓝 0) := squeeze_zero_norm (fun j => (hC (τ j)).2 _ (mapMulMulNeZeroEq _ (disjointCen j)) (hτ j)) (aevalEqRange existsSubalgebraIsAlgebraic.1 o s1 existsSubalgebraIsAlgebraic.2.1.continuous existsSubalgebraIsAlgebraic.2.2 i l C)
  refine ⟨fun j => τ j + s, s, by simpa only [zero_add] using z.add_const s, fun j x => ?_⟩
  show K.ι (τ j + s) x = _
  rw [map_add, Pi.add_apply, hτ, hs, NormedAddCommGroupNormedSpaceCond.ext, NormedAddCommGroupNormedSpaceCond.ext]
  by_cases u : x ∈ c.source
  · rw [Set.indicator_of_mem u, Set.indicator_of_mem u, Set.indicator_of_mem u, ← map_add, ← smul_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
      ← (((H.D2 n V G Z).1 (K.ι (t j)) x).2 c sc u).1]
  · rw [Set.indicator_of_notMem u, Set.indicator_of_notMem u, Set.indicator_of_notMem u, add_zero, zero_smul]
end loc
end LieCastCondition
open LieCastCondition

theorem closedInProof_7 : BinaryPolynomialSourceConditionSub → RegularImpl := fun H n V _ _ _ G Z K u a ⟨s, l1, l2Impl⟩ e1 e2 hl => by
  have t1 : Tendsto (fun j => ((degreeOfEqMinpoly n 0 (K.P.N - K.P.h) (s j) : K.S) : Completion K.S)) atTop (𝓝 u) := tendstoGtCompletion _ l1 e1
  have t2 : Tendsto (fun j => K.P.grpOver (degreeOfEqMinpoly n 0 (K.P.N - K.P.h) (s j))) atTop (𝓝 a) := by
    have := ((degreeOfEqMinpoly n 1 (K.P.N - K.P.h)).continuous.tendsto a).comp (tendstoGtHyperfilter l2Impl)
    rw [e2] at this
    exact this.congr fun j => (shift K H (s j)).symm
  choose c f h m hf using hl
  choose U F o m' constantCoeffEqAdd d i l using fun x => isOpenMemTarget K H (tendstoGtAtTop_39 t1) (tendsto_sub_nhds_zero_iff.2 t2) (h x) (fun j y v k => mulEqPow_2 K H (s j) (h x) v k) ((c x).map_source (m x)) (hf x)
  obtain ⟨r, x, A, χ, p, q⟩ := H.MatrixSubringIdentityCondition.1 n Z c U fun x => ⟨h x, m x, (o x).mem_nhds (m' x)⟩
  choose τ w z e using fun k => iteratedPreimage K H (h (x k)) (χ := fun y => χ k y ^ 2) (o _) (q k) (constantCoeffEqAdd _)
    ⟨(p.test k).1, (p.test k).2.1.pow 2, fun y v => (congrArg (· ^ 2) ((p.test k).2.2 y v)).trans (zero_pow two_ne_zero)⟩ (d _) (i _) (l _)
  have t3Impl : Tendsto (fun j => degreeOfEqMinpoly n 0 (K.P.N - K.P.h) (s j)) atTop (𝓝 (∑ k, w k)) := (tendstoGtAtTop_59 z).congr fun j => K.inj (funext fun y => by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ => e k j y, ← Finset.sum_smul, p.sum y, one_smul])
  exact ⟨_, tendsto_nhds_unique (((Completion.continuous_coe K.S).tendsto _).comp t3Impl) t1, subringInProof_23 (H.B1Impl K.S K.P ((H.IdealMvPolynomialCondition_5 n V G Z).2 K).1.1).1.adj t3Impl t2⟩
end ProjectiveVarieties.Hodge
