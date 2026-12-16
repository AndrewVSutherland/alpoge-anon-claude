import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem oneIdentity_211 {F : Type} [Field F] (w : Valuation F ℝ≥0) {e : F}
    (h : w (e - 1) < 1) : w e = 1 := by
  have h' : w (e - 1) < w 1 := by rwa [map_one]
  have := Valuation.map_add_eq_of_lt_left w h'
  rw [add_sub_cancel, map_one] at this
  exact this

theorem linearIndependentInProof_41 {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι]
    (w₀ : Valuation K ℝ≥0) (v : ι → Valuation F ℝ≥0) (hvImpl : ∀ i r, v i (algebraMap K F r) = w₀ r)
    (e : ι → F) (h1 : ∀ i, v i (e i - 1) < 1) (h0 : ∀ i j, j ≠ i → v i (e j) < 1) :
    LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨k, hk⟩ := hNeInProof
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => w₀ (g i)) ⟨k, Finset.mem_univ k⟩
  have hpos : 0 < w₀ (g j) :=
    lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hk) (hj k (Finset.mem_univ k))
  have htermImpl : ∀ i, v j (g i • e i) = w₀ (g i) * v j (e i) := by
    intro i
    rw [Algebra.smul_def, map_mul, hvImpl]
  have hrestImpl : v j (∑ i ∈ Finset.univ.erase j, g i • e i) < w₀ (g j) := by
    refine Valuation.map_sum_lt _ hpos.ne' ?_
    intro i hi
    rw [htermImpl]
    calc w₀ (g i) * v j (e i) ≤ w₀ (g j) * v j (e i) :=
          mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) zero_le
      _ < w₀ (g j) * 1 := mul_lt_mul_of_pos_left (h0 j i (Finset.ne_of_mem_erase hi)) hpos
      _ = w₀ (g j) := mul_one _
  have hmainImpl : v j (g j • e j) = w₀ (g j) := by
    rw [htermImpl, oneIdentity_211 _ (h1 j), mul_one]
  have hsum : v j (∑ i, g i • e i) = w₀ (g j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hmainImpl]; exact hrestImpl), hmainImpl]
  rw [hg, map_zero] at hsum
  exact hpos.ne' hsum.symm

theorem cardLeFinrank_24 (valuationInProof_95 : IsHomogeneousSubalgebraCondition) {L Ω F : Type} [Field L] [Field Ω] [Field F]
    [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0} (hb : ValuationCharCharZeroOffDiagData L b) {K : Type} [Field K]
    [Algebra K F] [FiniteDimensional K F] (w₀ : Valuation K ℝ≥0)
    (t : Finset (Valuation F ℝ≥0)) (ht : ∀ w ∈ t, StrictDerivationCondition b w ∧ ∀ r, w (algebraMap K F r) = w₀ r) :
    t.card ≤ finrank K F := by
  have happ := valuationInProof_95 L Ω F b hb t (fun i => i.1) Subtype.val_injective (fun i => (ht i.1 i.2).1)
  choose e he using fun j : t => happ (fun i => if i = j then 1 else 0) 1 one_pos
  have hli : LinearIndependent K e := by
    refine linearIndependentInProof_41 w₀ (fun i : t => i.1) (fun i => (ht i.1 i.2).2) e ?_ ?_
    · intro i
      simpa using he i i
    · intro i j hji
      simpa [Ne.symm hji] using he j i
  simpa using hli.fintype_card_le_finrank

theorem valuationAlgebraMap : ArithmeticCondition_335 := by
  intro valuationInProof_101 hHV_3 valuationInProof_95 L Ω F _ _ _ _ _ b hb K _ _ _ _ _ w₀ hw₀
  set S : Set (Valuation F ℝ≥0) := {w | ∀ r, w (algebraMap K F r) = w₀ r} with hSdef
  have fIdentity : ∀ w ∈ S, StrictDerivationCondition b w := fun w hw => hHV_3 L Ω F b hb K w₀ w hw₀ hw
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, htsImpl, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank K F + 1)
    have := cardLeFinrank_24 valuationInProof_95 hb w₀ t (fun w hw => ⟨fIdentity w (htsImpl hw), htsImpl hw⟩)
    omega
  obtain ⟨w₁, hw₁⟩ := valuationInProof_101 K F w₀
  have : Finite S := hfin
  have hNeInProof : Nat.card S ≠ 0 := by
    have : Nonempty S := ⟨⟨w₁, hw₁⟩⟩
    exact Nat.card_pos.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNeInProof
  let eq : S ≃ Fin (n + 1) := (Finite.equivFin S).trans (finCongr hn)
  refine ⟨n, fun k => (eq.symm k).1, Subtype.val_injective.comp eq.symm.injective, ?_⟩
  intro w
  constructor
  · intro hw
    exact ⟨eq ⟨w, hw⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (eq.symm i).2

end Arithmetic.FunctionFieldCurves.NodalReduction
