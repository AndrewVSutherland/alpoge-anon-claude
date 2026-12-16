import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.HolomorphicMaps.CenterInvariant
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge.MatrixIntermediateFieldCondition_4
variable {n : ℕ} {Z X : submonoidInProof_2 n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : EtaleCoordinates n Z.M} {c' d' : EtaleCoordinates n X.M} {z : Z.M} {f g : E n → ℂ}

theorem toPNeZero (C : MvPolynomialEvalCondition_2) (hc : SourceChartAtCondition c) (h : z ∈ c.source) : (arithmeticEqMvPolynomial (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.EvalEvalCondition n).1 _ (TendstoFilterCondition.toPInProof C hc h)).1, e] at p
  simp at p

theorem matrixIdentityEqToP (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) : (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det * (arithmeticEqMvPolynomial (toP c (c z))).det =
    (arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * (arithmeticEqMvPolynomial (fderiv ℝ (detLog ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.EvalEvalCondition n).1 _ (TendstoFilterCondition.aevalDistinctSubmoduleRefl C hψ z)).2.2.1, ← ((C.EvalEvalCondition n).1 _ (TendstoFilterCondition.toPInProof C h.2.1 h.2.2.2)).2.2.1,
    TendstoFilterCondition.centerInvariant C hψ h]

def Dt (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : EtaleCoordinates n Z.M) (c' : EtaleCoordinates n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (arithmeticEqMvPolynomial (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ x)).det

theorem toPIdentity (C : MvPolynomialEvalCondition_2) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, Dt ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, Dt ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (arithmeticEqMvPolynomial (matrixIdentity_110 ψ x)).det = 0) :
    (arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * (g (d z) / (arithmeticEqMvPolynomial (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, hPowEqBy_67, -⟩ := k.self_of_nhds
  have h2 : AnalyticAtCondition_2 (d' ∘ c'.symm) (c' (ψ z)) := TendstoFilterCondition.eventuallyNhdsDifferentiableAt p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (TendstoFilterCondition.differentiableAtEqToP C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (arithmeticEqMvPolynomial (algebraicIndependentEqZero c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (TendstoFilterCondition.differentiableAtGtFderiv C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (hPowEqBy_67.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (TendstoFilterCondition.differentiableAtEqToP C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := toPNeZero C q.2.1 q.2.2.2
  rw [(TendstoFilterCondition.differentiableAtEqToP C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem mvPolynomialEqAeval_4 (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end ProjectiveVarieties.Hodge.MatrixIntermediateFieldCondition_4

namespace ProjectiveVarieties.Hodge
open MatrixIntermediateFieldCondition_4 Classical in
theorem hhValMap : MvPolynomialEvalCondition_2 → NormedAddCommGroupNormedSpace_13 → SubmonoidContinuousCondition := fun C analyticAtGtPolynomial n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : ArithmeticHeightTransferCondition ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, Dt ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [TendstoFilterCondition.aevalIdentity_57 hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (toPNeZero C a.1 a.2.2.1) ?_⟩
    unfold toPDet_2 at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, matrixIdentityEqToP C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (arithmeticEqMvPolynomial (matrixIdentity_110 ψ x)).det = 0 then 0 else f z (c z z) / (arithmeticEqMvPolynomial (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (arithmeticEqMvPolynomial (matrixIdentity_110 ψ x)).det = 0
    · refine (TendstoFilterCondition.fIdentity_9 (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((TendstoFilterCondition.fIdentity_9 (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (arithmeticEqMvPolynomial (matrixIdentity_110 ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (arithmeticEqMvPolynomial (fderiv ℝ (detLog ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((TendstoFilterCondition.aevalIdentity_57 hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (toPNeZero C b.1 b.2.2.1), matrixIdentityEqToP C o b, mul_eq_zero_iff_left (toPNeZero C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (arithmeticEqMvPolynomial (fderiv ℝ (detLog ψ (c z) (c' z)) y)).det) (c z z) :=
        analyticAtGtPolynomial n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => TendstoFilterCondition.differentiableAtGtFderiv C e)
      filter_upwards [mvPolynomialEqAeval_4 a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, TendstoFilterCondition.submoduleRatFunc_2 s.2.2.1]
      exact toPIdentity C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := toPNeZero C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end ProjectiveVarieties.Hodge
