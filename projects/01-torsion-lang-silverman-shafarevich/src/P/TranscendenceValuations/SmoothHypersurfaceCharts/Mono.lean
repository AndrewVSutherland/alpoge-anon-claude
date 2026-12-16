import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DetNeLog

namespace ProjectiveVarieties.K
open Matrix IntermediateField Set UniformBounds UniformBoundedness.ReductionModP.J
open DynamicalSetting (AlgebraicClosureCarrier)

theorem primrecInProof_3.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : DerivationAckMembershipCondition k O Z τ π) : DerivationAckMembershipCondition k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem indBasMap : SmoothHypersurfacesProjectiveData → IsAlgebraicAdjoinCondition_2 → AlgebraicClosureValuationSubring → TrdegConditionValuationSubring_2 → NumberFieldMvPolynomialCondition_5 → CharZeroAlgebraicIndependent_4 → SubalgebraIsFractionRingCondition_5 := by
  intro o bkImpl tb rangeLeStar cbImpl lc K _ _ p m c A _ τ π fg indInProof ind hAlgebraMapNeZero_2 fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, pyImpl⟩ :=
    primrecInProof_3.algebraMapIdentity τ π ind (lc AlgebraicClosureCarrier K p m τ π fg ind fun O hO => primrecInProof_3.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := primrecInProof_3.trdegEqR fg E
  have hp : Algebra.trdeg AlgebraicClosureCarrier E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hIntermediateFieldIdentity_21 : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.vEqZero AlgebraicClosureCarrier E hIntermediateFieldIdentity_21 (Fin p) τ bas).1.exists
  choose ℬ coeffEqSign optionEquivLeftInProof_2 valuationLePow using fun ν => cbImpl AlgebraicClosureCarrier E K fg p r hp hr q τ D y (A ν) F (indInProof ν)
  obtain ⟨μ, fixedFieldMemIcc, tm, hasDerivAtEqEta⟩ := rangeLeStar AlgebraicClosureCarrier E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty pyImpl (finite_iUnion coeffEqSign)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (optionEquivLeftInProof_2 ν O h).2)
    (fun O hO => primrecInProof_3.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (optionEquivLeftInProof_2 ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, g0Impl, hg⟩ := bkImpl AlgebraicClosureCarrier E p q τ D y μ F fixedFieldMemIcc p τ alg
    (tb AlgebraicClosureCarrier E p q τ D y μ F fixedFieldMemIcc p m τ π primrecInProof_3.intermediateFieldInProof_68 alg (fun e => hAlgebraMapNeZero_2 (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, SmoothHypersurfaces.ackMembership (algebraMap E K ∘ τ) i = algebraMap E K (SmoothHypersurfaces.ackMembership τ i) ∧ SmoothHypersurfaces.ackMembership τ i ∈ insert 1 (range τ) ∧ SmoothHypersurfaces.ackMembership τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 g0Impl, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (SmoothHypersurfaces.ackMembership (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero g0Impl (one i).2.2
    obtain ⟨l, e, h, oMembership, -, hs⟩ := o.uniformBounds_49 AlgebraicClosureCarrier E hIntermediateFieldIdentity_21 (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := differentialEqAevalAeval F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (evalInProof D h / ∏ c, h c) :=
        primrecInProof_3.detNeLog (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => oMembership j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact valuationLePow ν μ M _ δ fixedFieldMemIcc (fun O h => hasDerivAtEqEta O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end ProjectiveVarieties.K
