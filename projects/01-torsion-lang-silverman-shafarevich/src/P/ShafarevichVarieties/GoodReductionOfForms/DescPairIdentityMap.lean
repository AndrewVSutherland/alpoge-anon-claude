import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
import P.ShafarevichVarieties.GoodReductionOfForms.Ext
set_option autoImplicit false

namespace SmoothHypersurfaces

theorem descPairIdentityMap : CharZeroValuationSubringCondition_3 → CharZeroAlgebraicClosureCondition_3 := by
  intro desc k K _ _ _ _ p m τ s m0 s0 mvPowerSeriesConstantCoeff_5
  obtain ⟨M, f, pairIdentity, hσ, e⟩ := MvPowerSeriesSliceCondition.norm (K := K) s0
  choose σ hσ using hσ
  refine ⟨m * (M.card + 1), f, pairIdentity, fun O Z h => ?_⟩
  obtain ⟨valuationSubringRatFunc_4, e₀⟩ := MvPowerSeriesSliceCondition.ext (L := AlgebraicClosure K) O
  have n : ∀ i, s * algebraMap K _ (ackMembership τ i) ≠ 0 := fun i => mul_ne_zero s0 ((map_ne_zero _).2 (Fin.cases one_ne_zero mvPowerSeriesConstantCoeff_5 i))
  have c : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (valuationSubringRatFunc_4.comap (g : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun g => by
    rw [← e₀]
    ext x
    show g (algebraMap K _ x) ∈ valuationSubringRatFunc_4 ↔ algebraMap K _ x ∈ valuationSubringRatFunc_4
    rw [g.commutes]
  have : Finite {t // t ∈ M} := M.finite_toSet
  obtain ⟨ρ, fr, hρ⟩ := desc k K (AlgebraicClosure K) (Fin (p + 1) ⊕ {t // t ∈ M}) p m O Z τ
    (Sum.elim (fun _ => valuationSubringRatFunc_4) fun t => valuationSubringRatFunc_4.comap (σ t.1 t.2 : AlgebraicClosure K →+* AlgebraicClosure K))
    (Sum.elim (fun i => s * algebraMap K _ (ackMembership τ i)) fun _ => s * algebraMap K _ (ackMembership τ 0)) m0 (by
      rintro (i | t)
      exacts [⟨e₀, n i, h _ e₀ i⟩, ⟨c _, n 0, h _ (c _) 0⟩])
  refine ⟨ρ, fr, fun i => ?_⟩
  have a : s * algebraMap K _ (ackMembership τ i) * algebraMap K _ ρ ^ m ∈ valuationSubringRatFunc_4 := hρ (.inl i)
  have b := MvPowerSeriesSliceCondition.pm valuationSubringRatFunc_4 (algebraMap K _ ρ ^ m) M fun t ht => by
    have q : σ t ht (s * algebraMap K _ 1 * algebraMap K _ ρ ^ m) ∈ valuationSubringRatFunc_4 := hρ (.inr ⟨t, ht⟩)
    rwa [map_one, mul_one, map_mul, map_pow, AlgEquiv.commutes, hσ] at q
  rw [← e₀]
  show algebraMap K (AlgebraicClosure K) _ ∈ valuationSubringRatFunc_4
  rw [map_mul, map_mul, map_pow, e, pow_mul, pow_succ]
  convert neg_mem (mul_mem a b) using 1
  ring

end SmoothHypersurfaces
