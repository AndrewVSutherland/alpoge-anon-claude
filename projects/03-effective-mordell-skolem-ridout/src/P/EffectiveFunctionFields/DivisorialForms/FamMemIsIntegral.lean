module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}
theorem famMemIsIntegral {G : ℕ → ℕ} (hC : ValuationSubringIdealCondition_2 G) (E : FieldCharZeroCharZeroQuotData) (ψ : FractionRingSubalgebraOpensCarrier g →+* E.K) {s : ℕ}
    (hw : E.FamImpl s fun o => ψ (frameInProof_32 g M o)) :
    ∃ z : Fin (G s) → FractionRingSubalgebraOpensCarrier g, E.FamImpl (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ subfieldInProof_36 g M ∧ IsIntegral (subalgebraInProof_65 g M) (z i)) ∧
      ∀ x ∈ subfieldInProof_36 g M, IsIntegral (subalgebraInProof_65 g M) x →
        x ∈ Submodule.span (subalgebraInProof_65 g M) (Set.range z) := by
  classical
  set w := fun o => ψ (frameInProof_32 g M o)
  obtain ⟨z', finInfLeD, hz', hspanImpl⟩ := hC E s _ w hw
  set derivationIdentity_7 : FractionRingSubalgebraOpensCarrier g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ subfieldInProof_36 g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (subfieldInProof_36 g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨frameInProof_32 g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have hToRIdentity : ∀ r ∈ subalgebraInProof_65 g M, ψ r ∈ subalgebraInProof_16 w := by
    have hle : subalgebraInProof_65 g M ≤ (subalgebraInProof_16 w).comap derivationIdentity_7 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have hSubalgebraIdentity_71 : ∀ t ∈ subalgebraInProof_16 w, ∃ r ∈ subalgebraInProof_65 g M, ψ r = t := by
    have hle : subalgebraInProof_16 w ≤ (subalgebraInProof_65 g M).map derivationIdentity_7 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨frameInProof_32 g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : subalgebraInProof_65 g M →ₐ[ℚ] subalgebraInProof_16 w :=
    (derivationIdentity_7.comp (subalgebraInProof_65 g M).val).codRestrict _ fun r => hToRIdentity r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := hSubalgebraIdentity_71 t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (subalgebraInProof_16 w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (subalgebraInProof_65 g M) (FractionRingSubalgebraOpensCarrier g)) := RingHom.ext fun _ => rfl
  have hback : ∀ x, IsIntegral (subalgebraInProof_16 w) (ψ x) → IsIntegral (subalgebraInProof_65 g M) x := by
    rintro x ⟨p, hpmImpl, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) hpmImpl
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z iooCarrier_4 hDivNeZeroDistinct_2 using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (hDivNeZeroDistinct_2 i).symm
  refine ⟨z, finInfLeD, fun i => ⟨iooCarrier_4 i, hback _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : subfieldInProof_36 g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hspanImpl _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end Arithmetic.AbelianHeights.SizedThetaPresentations
