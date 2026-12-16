import P.ShafarevichVarieties.HolomorphicMaps.Val
import P.ShafarevichVarieties.ProjectiveImmersions.ChartAtSelfOfNhds
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge.hMap_89
open hMap_16 (matrixNeZero_16 matrixEqStar_2 contDiffAtGtMatrix fractionRingAlgebraMap toPArithmeticAction W evalIdentity_4)
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : FlipCondition N} {y : E n}

def subringInProof_2 (p : E n → E N) (y : E n) : Prop := AnalyticAt ℂ p y ∧ p y ≠ 0
theorem contDiffAtInProof_9 (a₀ : subringInProof_2 p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (toPArithmeticAction g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (contDiffAtGtMatrix (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((contDiffAtGtMatrix c c).inv (matrixNeZero_16 a₀.2))
theorem hvImpl (a : subringInProof_2 p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, contDiffAtIdentity p' (τ y) j * fderiv ℝ τ y v j = ∑ j, contDiffAtIdentity p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((fractionRingAlgebraMap a').comp y (fractionRingAlgebraMap t)).unique (((fractionRingAlgebraMap u).smul (fractionRingAlgebraMap a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := matrixNeZero_16 a.2
  have := star_ne_zero.2 s0
  rw [evalIdentity_4 a', evalIdentity_4 a.1, k, w, show ∀ x b c : E N, matrixInProof x (b + c) = matrixInProof x b + matrixInProof x c from fun _ _ _ => dotProduct_add _ _ _, matrixEqStar_2, matrixEqStar_2, matrixEqStar_2]
  field_simp
theorem fderivIdentity_45 {y₁ y₂ y₃ : E n} (b₁ : τ₀ y = y₁) (b₂ : φ y = y₂) (b₃ : φ' y₁ = y₃) (a₀ : subringInProof_2 p₀ y) (a : subringInProof_2 p y₂) (subringInProof_504 : subringInProof_2 p₀' y₁)
    (a' : AnalyticAt ℂ p' y₃) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ y₂) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s y₂) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' y₁)
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 y₂, s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : toPArithmeticAction g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' y₁ ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  subst b₁ b₂ b₃
  have differentiableOnGtEval : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * toPArithmeticAction g p₀' p' φ' (τ₀ z) = s (φ z) * toPArithmeticAction g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [toPArithmeticAction, toPArithmeticAction, b, c.2, f.2, mulVec_smul, matrixEqStar_2, matrixEqStar_2, mul_inv]
    generalize (matrixInProof (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have k1Impl : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((differentiableOnGtEval d').comp y (fractionRingAlgebraMap t₀)).unique (((fractionRingAlgebraMap t).comp y (differentiableOnGtEval d)).congr_of_eventuallyEq e)) v
  have k2Impl : s₀ y * fderiv ℝ (toPArithmeticAction g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + toPArithmeticAction g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (toPArithmeticAction g p₀ p φ) y v + toPArithmeticAction g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((fractionRingAlgebraMap u₀).mul ((differentiableOnGtEval (contDiffAtInProof_9 subringInProof_504 a' d')).comp y (fractionRingAlgebraMap t₀))).unique
      ((((fractionRingAlgebraMap u).comp y (differentiableOnGtEval d)).mul (differentiableOnGtEval (contDiffAtInProof_9 a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have k3 := hvImpl a₀ subringInProof_504.1 t₀ u₀ e₀ v
  have k4 := hvImpl a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have k5 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have k6 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq k2Impl))
  simp only [W, totalDegreeEqElim, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [k1Impl, w, k3, k4, k6, k5]
  field_simp
  ring

variable {Z₀ Z : submonoidInProof_2 n} {e₀ : Z₀.M → FlipCondition N} {e : Z.M → FlipCondition N} {Φ : Z₀.M ≃ₜ Z.M} {c₀ d₀ : EtaleCoordinates n Z₀.M} {c d : EtaleCoordinates n Z.M} {x : Z₀.M}
theorem eyImpl (m : x ∈ c₀.source) : (c ∘ Φ ∘ c₀.symm) (c₀ x) = c (Φ x) := congrArg (fun z => c (Φ z)) (c₀.left_inv m)
variable (o : SubmoduleZModSourceData) (cl : ConeIsCompactCondition) (differentiableOnGtEval : ChartAtSubmonoidCondition Φ) (q₀ : SourceAnalyticAtCondition e₀ c₀ p₀ x) (q : SourceAnalyticAtCondition e c p (Φ x))
include o differentiableOnGtEval q₀ q
theorem smImpl : ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) (c₀ x) :=
  ((o.D1 n Z₀).2.2.2.1 c₀ (pNeNatDegree_2 Φ c) ((o.D1 n Z₀).1 c₀ q₀.1).1 (((o.colIdentityMemValuationSubring n Z₀ Z Φ).1 differentiableOnGtEval).2 c ((o.D1 n Z).1 c q.1).1) x
    ⟨q₀.2.1, trivial, q.2.1⟩).1
theorem matrixInProof_12 : ContDiffAt ℝ ∞ (toPArithmeticAction g p₀ p (c ∘ Φ ∘ c₀.symm)) (c₀ x) :=
  contDiffAtInProof_9 (hMap_55.val q₀).1 (by rw [eyImpl q₀.2.1]; exact (hMap_55.val q).1.1) (smImpl o differentiableOnGtEval q₀ q)
include cl
theorem differentiableAtEqToP (r : toPArithmeticAction g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0) (l₀ : SourceAnalyticAtCondition e₀ d₀ p₀' x) (l : SourceAnalyticAtCondition e d p' (Φ x)) :
    W g p₀' p' (d ∘ Φ ∘ d₀.symm) (d₀ x) ∘L algebraicIndependentEqZero c₀ d₀ (c₀ x) = W g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) := by
  obtain ⟨s₀, u₀, f₀⟩ := hMap_55.starIdentity o cl q₀ l₀
  obtain ⟨s, u, f⟩ := hMap_55.starIdentity o cl q l
  refine fderivIdentity_45 (τ₀ := d₀ ∘ c₀.symm) (congrArg d₀ (c₀.left_inv q₀.2.1)) (eyImpl q₀.2.1) (eyImpl l₀.2.1) (hMap_55.val q₀).1 (hMap_55.val q).1 (hMap_55.val l₀).1
    (hMap_55.val l).1.1 (hMap_55.analyticAtGtPolynomial o q₀.1 l₀.1 q₀.2.1 l₀.2.1) (hMap_55.analyticAtGtPolynomial o q.1 l.1 q.2.1 l.2.1) u₀ u (smImpl o differentiableOnGtEval q₀ q) (smImpl o differentiableOnGtEval l₀ l) ?_ f₀ f r
  have t := c₀.tendsto_symm q₀.2.1
  filter_upwards [t.eventually (hMap_55.ev l₀), t.eventually (Φ.continuous.continuousAt.eventually (hMap_55.ev q))] with z v w
  exact (eyImpl v.2.1).trans (congrArg d (c.left_inv w.2.1).symm)
end ProjectiveVarieties.Hodge.hMap_89

namespace ProjectiveVarieties.Hodge
open hMap_89 in
open hMap_16 (matrixNeZero_16 toPArithmeticAction W) in
theorem memChartSourceChartAtMap : SubmoduleZModSourceData → ConeIsCompactCondition → SubmonoidTraceCondition := by
  intro o cl n N Z₀ Z e₀ e γ₀ γ Φ i₀ i differentiableOnGtEval h
  choose P₀ Q₀ using fun x => (i₀.1 x).2 _ (Z₀.differentiableAtGtTop x) (mem_chart_source _ x)
  choose P Q using fun x => (i.1 (Φ x)).2 _ (Z.differentiableAtGtTop (Φ x)) (mem_chart_source _ _)
  refine ⟨fun x => W 1 (P₀ x) (P x) (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x), fun x c₀ c h₀ h₁ m₀ m₁ => ?_⟩
  obtain ⟨p₀, q₀⟩ := (i₀.1 x).2 c₀ h₀ m₀
  obtain ⟨p, q⟩ := (i.1 _).2 c h₁ m₁
  have tendstoGtAtTop : toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0 := by
    rw [toPArithmeticAction, eyImpl m₀, one_mulVec]
    refine mul_ne_zero ((((cl N Empty Empty.elim _).2.2.2.1 (hMap_55.val q₀).1.2).2.2 _ (hMap_55.val q).1.2).2.1 ?_) (inv_ne_zero (matrixNeZero_16 (hMap_55.val q₀).1.2))
    rw [(hMap_55.val q₀).2, (hMap_55.val q).2]
    exact h x
  generalize hr : toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) = ρ at tendstoGtAtTop
  refine ⟨contDiffAtIdentity p₀, contDiffAtIdentity p, fun y => -Complex.log (toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹), (i₀.2 _ _ _ q₀).2, (i.2 _ _ _ q).2,
    (c₀.eventually_nhds _ m₀).2 ?_⟩
  have cr : ContinuousAt (fun z => toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹) x :=
    ((matrixInProof_12 (g := 1) o differentiableOnGtEval q₀ q).continuousAt.comp (c₀.continuousAt m₀)).mul continuousAt_const
  have m0 : toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) * ρ⁻¹ ∈ Complex.slitPlane := by
    rw [hr, mul_inv_cancel₀ tendstoGtAtTop]
    exact Complex.one_mem_slitPlane
  filter_upwards [hMap_55.ev q₀, Φ.continuous.continuousAt.eventually (hMap_55.ev q),
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with z a b m
  replace m : toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have subIffAsIdeal := matrixInProof_12 (g := 1) o differentiableOnGtEval a b
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp (c₀ z) (subIffAsIdeal.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun y => toPArithmeticAction 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹) (c₀ z)
    ((subIffAsIdeal.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero tendstoGtAtTop)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  refine Eq.trans ?_ (differentiableAtEqToP o cl differentiableOnGtEval a b r1 (Q₀ z) (Q z))
  unfold toPEtaleCoordinates
  rw [TendstoFilterCondition.toPEqChartAt a.2.1, c₀.left_inv a.2.1]
end ProjectiveVarieties.Hodge
