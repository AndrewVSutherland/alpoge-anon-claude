import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.SmoothVarietyCounts.TransitionMap
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial ProjectiveVarieties.F.MapMonomialFinrankOfPiTheory

theorem isIntegralNeZeroMap : BGtProperSummandNaturalData → IdealSpanCondition_9 → AlgHomFilterCondition := by
  intro _ isIntegralInProof N n K _ _ O π I natDegreeBound pi smImpl st hom s' pr
  have hAlgebraMapNeZero_2 : π.1 ≠ 0 := fun z => pi.ne_zero (Subtype.ext z)
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ inrBound (I.comap (map O.subtype) ⊔ Ideal.span {C π}) := not_forall.1 fun h => pr.ne_top ((Ideal.eq_top_iff_one _).2 fun l =>
    (h l l).elim fun e q => ⟨e + 1, by rwa [mul_one, pow_succ]⟩)
  obtain ⟨j₀, h⟩ := isIntegralInProof N n K O π I natDegreeBound pi smImpl st hom s' _ ⟨pr, fun f q m l => (q l).imp fun e p => by
      obtain ⟨j, c, a, -, b⟩ := zMemRange hom p (e + m)
      rw [← hcmImpl (isHomogeneous_X_pow l e), b]
      exact add_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩)),
    fun f q l => ⟨0, by rwa [pow_zero, one_mul]⟩, ⟨l, hl⟩, 0, fun _ => 1, fun l => ⟨isHomogeneous_one _ _, by rw [pow_zero, sub_self]; exact zero_mem _,
      fun f q => by rwa [one_mul]⟩⟩ 1
  obtain ⟨P, -, p1, p2⟩ := smImpl.integral K (RingHom.id K)
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := valuationEqOne_4 (pow_ne_zero j₀ hAlgebraMapNeZero_2) fun a => bound (l := l) pi hom
    (fun f q => p2 f ((p1 f).2 fun l => ⟨0, by rw [pow_zero, one_mul]; exact (congrArg (· ∈ _) (map_id f)).mp (Ideal.mem_map_of_mem _ q)⟩))
    fun f e j u v => h f _ j u v fun w => hl (pr.mem_of_pow_mem e w)
  exact ⟨g, ⟨g1, g2⟩, fun a q i => ⟨⟨_, continuousLinearMapInProof _ (transitionMapImpl hAlgebraMapNeZero_2 hom g1 g2 q) i⟩, Subtype.ext (mul_inv_cancel_left₀ hAlgebraMapNeZero_2 _).symm⟩⟩

end ProjectiveVarieties.F
