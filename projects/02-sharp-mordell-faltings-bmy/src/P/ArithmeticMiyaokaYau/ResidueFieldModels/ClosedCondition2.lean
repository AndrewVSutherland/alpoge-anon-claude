import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem closedCondition_6 : ClosedCondition_15 := by
  intro hk A B K _ _ _ _ δ φ hft isLocalRingResidue_6 hb hinj W hW
  obtain ⟨n, u, hu, hspanImpl⟩ := hk.fieldInProof_8 A B δ hft isLocalRingResidue_6
  have hex : ∃ l, φ (δ (u l)) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := hb
    have hm : δ b ∈ Ideal.span (Set.range fun l => δ (u l)) := by
      rw [hspanImpl]; exact Ideal.subset_span ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hm
    apply hb
    rw [← hc, map_sum]
    simp [h]
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := hex
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
    (fun j => W.valuation (φ (δ (u j)))) ⟨analyticAtInProof, Finset.mem_univ _⟩
  have hNeInProof : φ (δ (u l)) ≠ 0 := by
    intro h0
    have h1 := hl analyticAtInProof (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact hAlgebraMapNeZero ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have infinitePlaceInProof_41 : ∀ j, φ (δ (u j)) / φ (δ (u l)) ∈ W := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have hpos : W.valuation (φ (δ (u l))) ≠ 0 := (Valuation.ne_zero_iff _).2 hNeInProof
    rw [div_le_one₀ (zero_lt_iff.2 hpos)]
    exact hl j (Finset.mem_univ _)
  refine ⟨u l, ?_, hNeInProof, ?_⟩
  · intro h0
    apply hNeInProof
    have h2 : u l = 0 := hinj (by rw [h0, map_zero])
    rw [h2, map_zero, map_zero]
  · have hmem : u l ∈ Ideal.span (Set.range fun j => δ (u j)) := by
      rw [hspanImpl]; exact hu l
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hmem
    have hsum : φ (u l) = ∑ j, φ (c j) * φ (δ (u j)) := by
      rw [← hc, map_sum]; simp only [smul_eq_mul, map_mul]
    rw [hsum, Finset.sum_div]
    refine sum_mem (fun j _ => ?_)
    rw [mul_div_assoc]
    exact W.mul_mem _ _ (hW _) (infinitePlaceInProof_41 j)

end Arithmetic.Parshin.Scheme
