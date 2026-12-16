import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
import P.ShafarevichVarieties.PeriodMaps.LinesCompAdd
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
namespace ProjectiveVarieties.Hodge.hMap_21
variable {N p : ℕ}

theorem matrixIdentity_3 {δ δ' : ℂ → E N} {u u' : E N} (h : HasDerivAt δ u 0) (h' : HasDerivAt δ' u' 0) (z : δ 0 ≠ 0)
    (e : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ c : ℂ, δ' t = c • δ t) : ∃ a b : ℂ, δ' 0 = a • δ 0 ∧ u' = a • u + b • δ 0 := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 z
  have b := hasDerivAt_pi.1 h m
  have s := (hasDerivAt_pi.1 h' m).fun_div b hm
  have q : δ' =ᶠ[𝓝 0] fun t => (δ' t m / δ t m) • δ t := by
    filter_upwards [e, b.continuousAt.eventually_ne hm] with t ⟨c, w⟩ v
    rw [w, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ v]
  exact ⟨_, _, q.self_of_nhds, h'.unique ((s.fun_smul h).congr_of_eventuallyEq q)⟩

theorem powIffCast {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E N × E p → F} {x η : E N} {y : E p} (v : E p) {γ : ℂ → E N}
    (a : AnalyticAt ℂ f (x, y)) (h : HasDerivAt γ η 0) (e : γ 0 = x) :
    HasDerivAt (fun t : ℂ => f (γ t, y + t • v)) (fderiv ℂ f (x, y) (η, v)) 0 :=
  a.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (h.prodMk (hMap_33.aevalNeIdeal y v)) (by simp [e])
end ProjectiveVarieties.Hodge.hMap_21

namespace ProjectiveVarieties.Hodge
open hMap_21 in
theorem evalAnalyticAtMap : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → ProjectiveVarietiesAddSubmonoid := by
  intro o pa σ J J' _ _ p U G G' P comapIffValuation G₁ g f₁ ga hg
  have Z := pa σ J J' p U G G' P comapIffValuation
  have analyticAtGtPolynomial : ∀ y ∈ U, ∀ x β i, eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) := fun y m x β i h => by
    have a := contDiffAt_pi.2 (xNeZeroIsHomogeneousXNotMem.contDiffAtGt_5 (𝕜 := ℂ) (k := ω) (y := (x, y)) (M := fun q : E σ.N' × E p => (g q.2)ᵀ)
      (fun a b => ((ga b a y m).comp_of_eq analyticAt_snd rfl).contDiffAt) ((det_transpose _).trans_ne (hg y m).1)
      (b := fun q => (P q.2).mvPolynomialEqAeval (RingHom.id ℂ) β q.1 i) fun j => (analyticAt_pi_iff.1 (((Z y m x β).2.2 h).1 i) j).contDiffAt)
    refine a.analyticAt.congr (Eventually.of_forall fun q => ?_)
    show (P q.2).mvPolynomialEqAeval (RingHom.id ℂ) β q.1 i ᵥ* ((g q.2)ᵀ)⁻¹ = (g q.2)⁻¹ *ᵥ (P q.2).mvPolynomialEqAeval (RingHom.id ℂ) β q.1 i
    rw [← transpose_nonsing_inv, vecMul_transpose]
  have pts := fun y m x (c : x ∈ coneImpl (G' y)) => ((comapIffValuation.patch y m).pts ℂ (RingHom.id ℂ) x ((o.sourceInProof_3 _ _ _ x).1.2 c)).2
  have mem : ∀ y ∈ U, ∀ x ∈ coneImpl (G' y), ∀ β i, eval x ((P y).h β) ≠ 0 → push P g β i (x, y) ∈ coneImpl (G₁ y) := fun y m x c β i h => by
    refine ((hg y m).2 _).2 ?_
    show g y *ᵥ (g y)⁻¹ *ᵥ (P y).mvPolynomialEqAeval (RingHom.id ℂ) β x i ∈ _
    rw [mulVec_mulVec, mul_nonsing_inv _ (hg y m).1.isUnit, one_mulVec]
    exact (o.sourceInProof_3 _ _ _ _).1.1 ((pts y m x c β h).1 i)
  intro y m x c β i h
  refine ⟨analyticAtGtPolynomial y m x β i h, mem y m x c β i h, fun v η t => ?_⟩
  obtain ⟨γ, d, e, k⟩ := (o.hMap_73 _ _ _ _ _ _ J' U G' comapIffValuation.top y m x c v η).1 t
  have nz : ∀ β, eval x ((P y).h β) ≠ 0 → ∀ᶠ t : ℂ in 𝓝 0, eval (γ t) ((P (y + t • v)).h β) ≠ 0 := fun β h =>
    (powIffCast v (Z y m x β).1 d e).continuousAt.eventually_ne (by
      show eval (γ 0) ((P (y + (0 : ℂ) • v)).h β) ≠ 0
      rwa [e, zero_smul, add_zero])
  have u := hMap_33.isOpenMemTarget f₁.isOpen m v
  have d1 := powIffCast v (analyticAtGtPolynomial y m x β i h) d e
  have e1 : push P g β i (γ 0, y + (0 : ℂ) • v) = push P g β i (x, y) := by rw [e, zero_smul, add_zero]
  refine ⟨(o.hMap_73 _ _ _ _ _ _ J U G₁ f₁ y m _ (mem y m x c β i h) v _).2 ⟨_, d1, e1, ?_⟩, fun β' a b a0 h' => ?_⟩
  · filter_upwards [u, k, nz β h] with t a1 a2 a3 using mem _ a1 _ a2 β i a3
  · have s : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a
    have d' : HasDerivAt (fun t => (a + t * b) • γ t) (a • η + b • x) 0 := by simpa only [e, zero_mul, add_zero] using s.fun_smul d
    have := matrixIdentity_3 d1 (powIffCast v (analyticAtGtPolynomial y m (a • x) β' i h') d' (by simp [e])) (e1.trans_ne (mem y m x c β i h).1) (by
      filter_upwards [u, k, nz β h, nz β' (right_ne_zero_of_mul (((Z y m x β').2.1 a a0).1.symm.trans_ne h')),
        s.continuousAt.eventually_ne (y := 0) (by simpa using a0)] with t a1 a2 a3 a4Impl ackBound_2
      obtain ⟨τ, w⟩ := ((pts _ a1 _ a2 β a3).2 β' a4Impl).1 i
      refine ⟨τ, ?_⟩
      show (g (y + t • v))⁻¹ *ᵥ (P (y + t • v)).mvPolynomialEqAeval (RingHom.id ℂ) β' ((a + t * b) • γ t) i =
        τ • ((g (y + t • v))⁻¹ *ᵥ (P (y + t • v)).mvPolynomialEqAeval (RingHom.id ℂ) β (γ t) i)
      rw [((Z _ a1 (γ t) β').2.1 _ ackBound_2).2, w, mulVec_smul])
    simpa only [e, zero_smul, add_zero, zero_mul] using this
end ProjectiveVarieties.Hodge
