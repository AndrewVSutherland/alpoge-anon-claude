import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology SmoothHypersurfaces Filter
namespace ProjectiveVarieties
namespace MvPolynomialIdealCondition
variable {N c : ℕ} {J : Type} {G : J → addSubmonoidInProof N} {z : Fin N → ℂ}

theorem valuationBound_4 (h : ∀ j, eval z (G j) = 0) {f : addSubmonoidInProof N} (hf : f ∈ gen G) : eval z f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 h) hf
theorem isOpenMemTarget {f : addSubmonoidInProof N} (h : eval z f ≠ 0) : ∀ᶠ w in 𝓝 z, eval w f ≠ 0 := (continuous_eval f).continuousAt.eventually_ne h
theorem genBound (ι : Fin c → J) : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)

theorem evalLePow (natDegreeBound : IsIntegralCondition_2) (smImpl : SubringGenCondition_2 c G) (hz : z ∈ coneImpl G) (f g : addSubmonoidInProof N) {y : (Fin N → ℂ) → ℂ} (analyticAtGtPolynomial : AnalyticAt ℂ y z)
    (e : ∀ᶠ w in 𝓝[coneImpl G] z, eval w f = eval w g * y w) : ∃ u f' : addSubmonoidInProof N, eval z u ≠ 0 ∧ u * f - f' * g ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := smImpl ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => valuationBound_4 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨u, f', a, b⟩ := natDegreeBound N c (G ∘ ι) κ z f g y (fun i => hz.2 _) n.2 analyticAtGtPolynomial (by
    filter_upwards [eventually_nhdsWithin_iff.1 e, isOpenMemTarget n.1, eventually_ne_nhds hz.1] with w a b d k
    exact a ⟨d, fun j => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (valuationBound_4 k (m j)))).resolve_left b⟩)
  exact ⟨u, f', a, genBound ι b⟩

theorem isPrimeIffEval (lp : EvalIdealCondition) (smImpl : SubringGenCondition_2 c G) (hz : z ∈ coneImpl G) :
    ∃ (P : Ideal (addSubmonoidInProof N)) (h : addSubmonoidInProof N), P.IsPrime ∧ gen G ≤ P ∧ eval z h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := smImpl ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => valuationBound_4 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨P, pr, hP⟩ := lp N c ℂ (G ∘ ι) κ z (fun i => hz.2 _) n.2
  obtain ⟨S, hS⟩ : P.FG := IsNoetherian.noetherian P
  choose! t t0 ht using fun f => (hP f).1
  have s : ∀ f ∈ S, f ∈ P := fun f hf => hS ▸ Ideal.subset_span hf
  refine ⟨P, ∏ f ∈ S, t f, pr, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (hP _).2 ⟨h, n.1, m j⟩), ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => t0 f (s f hf)
  · refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (addSubmonoidInProof N) (∏ f ∈ S, t f)) (gen G))).2 (fun g hg => ?_) (hS.ge hf)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    show (∏ f ∈ S, t f) * g ∈ gen G
    rw [hq, mul_right_comm]
    exact Ideal.mul_mem_right _ _ (genBound ι (ht g (s g hg)))
end MvPolynomialIdealCondition
open MvPolynomialIdealCondition

theorem toSubmoduleConeMap : SubringGenCondition → EvalIdealCondition → IsIntegralCondition_2 → IdealAddSubmonoidCondition → AddSubmonoidConeCondition := by
  intro _ lp natDegreeBound toSubmoduleInProof_2 N c k J _ G y B smImpl ho valuationLePow x hx
  obtain ⟨P, h, pr, le, h0, hh⟩ := isPrimeIffEval lp smImpl hx
  have vp : ∀ w ∈ coneImpl G, eval w h ≠ 0 → ∀ f ∈ P, eval w f = 0 := fun w hw n f hf =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (valuationBound_4 hw.2 (hh f hf)))).resolve_left n
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
  have sub : ∀ w, (∀ f ∈ P, eval w f = 0) → eval w (X l : addSubmonoidInProof N) ≠ 0 → w ∈ coneImpl G := fun w a b =>
    ⟨fun e => b (by rw [e, eval_X]; rfl), fun j => a _ (le (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨f, g, g0Impl, fg⟩ := toSubmoduleInProof_2 N P (X l) y B k pr (fun m => hl ((eval_X l).symm.trans (vp x hx h0 _ m)))
    (fun w hw => (ho w (sub w hw.1 hw.2)).imp fun _ a => ⟨a.1, a.2.filter_mono (nhdsWithin_mono _ fun v hvImpl => sub v hvImpl.1 hvImpl.2)⟩)
    fun w a b => valuationLePow w (sub w a b)
  obtain ⟨y₀, a₀, e₀⟩ := ho x hx
  obtain ⟨u, f', u0, m⟩ := evalLePow natDegreeBound smImpl hx f g a₀ (by
    filter_upwards [e₀, mem_nhdsWithin_of_mem_nhds (isOpenMemTarget h0), self_mem_nhdsWithin] with w a b d
    rw [← a, fg w (vp w d b)])
  refine ⟨h * u, h * f', by rw [map_mul]; exact mul_ne_zero h0 u0, fun z hz => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  by_cases n : eval z h = 0
  · rw [n, zero_mul, zero_mul]
  refine congrArg _ (by_contra fun ne => ?_)
  obtain ⟨y₁, a₁, e₁⟩ := ho z hz
  have addBound_2 : ContinuousAt (fun w => eval w f' - eval w u * y₁ w) z :=
    (continuous_eval f').continuousAt.sub ((continuous_eval u).continuousAt.mul a₁.continuousAt)
  obtain ⟨u', f'', hHuIdentity, m'⟩ := evalLePow natDegreeBound smImpl hz g 0 a₁ (by
    filter_upwards [e₁, mem_nhdsWithin_of_mem_nhds (isOpenMemTarget n), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (addBound_2.eventually_ne (y := 0) (by rw [← e₁.self_of_nhdsWithin hz]; exact sub_ne_zero.2 ne))] with w a b d e
    have k := valuationBound_4 d.2 m
    rw [map_sub, map_mul, map_mul, fg w (vp w d b), a] at k
    rw [map_zero, zero_mul]
    exact (mul_eq_zero.1 (show eval w g * (eval w f' - eval w u * y₁ w) = 0 by linear_combination -k)).resolve_right e)
  rw [mul_zero, sub_zero] at m'
  exact hHuIdentity (vp z hz n _ ((pr.mem_or_mem (le m')).resolve_right g0Impl))

end ProjectiveVarieties
