import P.CanonicalClassInequality.IntersectionPairing.SubLift

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem insertSupport : FamQuantitativeCondition_5 := by
  intro k l hF hM hP hG hL hE hJImpl hU hS modelInProof_49 L Ω K _ _ _ _ _ t x ht hx B hB C₀ ι _ s₀ hs₀ a ha D hD
  have hC := k.aevalEqAlgebraMap
  obtain ⟨n, m, φ₀, hn, hm, hφ₀, hV⟩ := hU L Ω K t x ht hx D hD
  obtain ⟨-, j2Impl, hValuationSubringGtPowerSeries⟩ := hJImpl Ω K x hx
  obtain ⟨C, j, -, hT, hj, -⟩ := hValuationSubringGtPowerSeries C₀ C₀ (insert φ₀ (D.support.biUnion fun T => T.1))
  obtain ⟨φ, rfl⟩ := hT φ₀ (Finset.mem_insert_self _ _)
  have hφ := (map_ne_zero _).1 hφ₀
  choose s' a1 _ a3 a4Impl using fun T : D.support => C.lift T.1 fun a h =>
    hT a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨T.1, T.2, h⟩))
  obtain ⟨d, -, -, d2⟩ := hE L Ω _ t ht _ j C₀.y (j2Impl C₀).1
  have ha' : ∀ Q, a ≤ affineHeightImpl L (j ∘ s₀) t Q := fun Q => by
    obtain ⟨P, hP⟩ := (d2 ι s₀ hs₀).1 Q
    exact hP ▸ ha P
  have hs : j ∘ s₀ ≠ 0 := valueNeZero_120 (j : C₀.F →+* C.F) hs₀
  rw [show algebraMap C₀.F K ∘ s₀ = algebraMap C.F K ∘ (j ∘ s₀) from funext fun i => (hj _).symm]
  generalize j ∘ s₀ = s at hs ha'
  obtain ⟨Φ₀, c₀⟩ := laLeOne hs
  choose Φ' c' using fun T => laLeOne (a3 T)
  have c1 := c₀.mono (Finset.subset_union_left (s₂ := Finset.univ.biUnion Φ'))
  have c2 := fun T => (c' T).mono ((Finset.subset_biUnion_of_mem Φ' (Finset.mem_univ T)).trans
    (Finset.subset_union_right (s₁ := Φ₀)))
  obtain ⟨σ, hσ, hz⟩ := jLeFinrank hP hG ht c1 (evalLePow Ω φ + ∑ T : D.support, m T • aMemB Ω (s' T)).support
  obtain ⟨e1, e2⟩ := hM L Ω _ t ht ι s hs D.support _ s' (fun T => m T) φ σ _ _ (fun _ => 1) c1 c2 hσ hφ rfl
    (fun y => or_iff_not_imp_left.2 fun h => hz y (Finsupp.mem_support_iff.2 h))
    (fun b => ⟨one_ne_zero, fun V h e he => by
      obtain ⟨V', hV'⟩ := hL _ K (algebraMap C.F K) V
      have := hV V' ((l.under L Ω t ht K V').1.2 ⟨b, fun c hc => by
        rw [IsScalarTower.algebraMap_apply Ω C.F K, hV']
        exact h c hc⟩) (fun T => (e T).1) fun T => ⟨(e T).2, a1 T _ ▸ (map_ne_zero _).2 (he T).1, fun u hu => by
          have := (hV' _).2 ((he T).2 ⟨u, hu⟩)
          rwa [map_div₀, a1, a1] at this⟩
      rw [← hV']
      simpa [a1] using this⟩) (by simpa [valueEqZero_15] using (InterCondition_2.aevalIff (k.meanInProof ht)).1)
  simp only [map_one, valueEqZero_15, (InterCondition_2.aevalIff (k.meanInProof ht)).2, zero_mul, add_zero] at e2
  have e3Impl : ((evalLePow Ω φ + ∑ T : D.support, m T • aMemB Ω (s' T)).asIdealEqP : ℝ) = ∑ T : D.support, m T * (aMemB Ω (s' T)).asIdealEqP := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 Ω _ φ hφ, zero_add]
    induction (Finset.univ : Finset D.support) using Finset.induction_on with
    | empty => simp [EqnLocallyOpensToBaseData.asIdealEqP]
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, Int.cast_add, ih,
        Int.cast_add]
  generalize evalLePow Ω φ + ∑ T : D.support, m T • aMemB Ω (s' T) = E at e1 e2 e3Impl
  have e4 : a * E.asIdealEqP ≤ E.sum fun y i => i * affineHeightImpl L s t y := by
    rw [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (ha' y) (Int.cast_nonneg (e1 y)))
  have lin : ∀ N, n * B N D = ∑ T : D.support, m T * B N (Finsupp.single T.1 1) := fun N => by
    rw [Finset.sum_coe_sort D.support fun T => m T * B N (Finsupp.single T 1)]
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_one (D T), ← smul_eq_mul (D T), ← Finsupp.smul_single, map_smul, Rat.smul_def, ← mul_assoc]
    congr 1
    exact_mod_cast (hm T).symm
  have r1 : finrank Ω⟮C.y⟯ C.F * (n * B (ringHomBound K t) D) = E.asIdealEqP := by
    rw [lin, e3Impl, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← a4Impl, modelInProof_49 L Ω K t x ht hx B hB C _ _ (a3 T), Int.cast_mul]
  have r2 : finrank Ω⟮C.y⟯ C.F * (n * B (idealInclusion (algebraMap C.F K ∘ s)) D) = ∑ T : D.support, m T * ackBound L t (s' T) s σ := by
    rw [lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← a4Impl, hS L Ω K t x ht hx B hB, hB.ackBound C c1 (c2 T) hσ]
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (j2Impl C).2)) (Nat.cast_pos.2 hn)
  rw [r2, mul_left_comm (n : ℝ), mul_left_comm, r1]
  exact e4.trans e2

theorem liftInProof_15 : FamCondition := by
  intro k hF hN hP hG hV hJImpl hS modelInProof_49 hK L Ω K _ _ _ _ _ t x ht hx B hB
  obtain ⟨⟨C₁⟩, j2Impl, hValuationSubringGtPowerSeries⟩ := hJImpl Ω K x hx
  refine ⟨hS L Ω K t x ht hx B hB, fun T D hD => ?_, fun F _ _ _ _ _ y hy ι _ s hs => ?_⟩
  · obtain ⟨C, -, -, hT, -⟩ := hValuationSubringGtPowerSeries C₁ C₁ T.1
    obtain ⟨s, -, -, a2, a3⟩ := C.lift T hT
    simpa [a3] using hK L Ω K t x ht hx B hB C _ s a2 0 (fun P => ((hF L Ω _ t ht _ s a2).1 P).2.2.2.2.2) D hD
  refine ⟨modelInProof_49 L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs, fun κ _ s' hs' => ?_, hK L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs,
    fun hd => ?_⟩
  · obtain ⟨Φ, c1, c2⟩ := existsElimCondition hs hs'
    obtain ⟨Z, z1Impl, z2Impl⟩ := hG L Ω F t ht ι s hs Φ ∅ c1
    refine ⟨Z, z1Impl, fun l hl σ e => ?_⟩
    have hσ : ValuationCondition L t Φ s σ := e ▸ (z2Impl l hl).1
    exact ⟨hσ.1, (spanRangeDegreeGt k hN ht hs hσ.1 hσ.2.1).1, hB.ackBound ⟨F, y, hy⟩ c1 c2 hσ⟩
  · obtain ⟨Φ, c1⟩ := laLeOne hs
    obtain ⟨σ, hσ, -⟩ := jLeFinrank hP hG ht c1 ∅
    obtain ⟨c, hc⟩ := hV L Ω F t ht ι s hs Φ σ c1 hσ hd
    exact ⟨c, fun n => ⟨hN L Ω F t ht ι s hs n, (hc n).trans_eq (by rw [← hB.ackBound ⟨F, y, hy⟩ c1 c1 hσ])⟩⟩

end Arithmetic.Parshin.Inter
