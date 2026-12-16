import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.TermF
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.TowerConst
import P.EllipticTranscendence.IsogenyEstimates.LogLeFinrank
set_option autoImplicit false

open CanonicalHeights.P.ToSubringRangeCondition in
theorem CanonicalHeights.P.canonicalHeights_11 : CanonicalHeights.FiniteDimensionalNumberField := by
  intro k Ω _ h0
  refine rangeEqIdeal (I := fun p s => ∃ v, CanonicalHeights.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => IsogenyEstimates.F.CountFilterOfPosExistsIsMaximalDvdTheory.discrLeFinrank_3) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := numberFieldEqOne
  have := Fact.mk hp
  by_contra n
  refine BotLtDvdMulTheory.discrDivisibility_2 (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := mvPolynomialIffValuation hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
