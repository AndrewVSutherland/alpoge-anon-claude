module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial Arithmetic.V.EffectiveForm Fintype

private theorem hspanDiteTrue_2 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : EffectiveAlgebra.MvPolynomialTermMonomialIhaCases g I) : EffectiveAlgebra.MvPolynomialTermMonomialIhaCases g' I := by
  obtain ⟨f, hf, hspanImpl⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (boundedDegree_2 σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded]⟩
  · obtain ⟨a, ha⟩ := hspanImpl F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem sizedCard_2 : LiftSizedConditionCondition_2 := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have realInProof_115 : card (T.cone.θ ⊕ T.cone.η) + card (CharZeroDerivationRankGermData g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.hConeEquivFrame]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (EvenCarrier g M) ≤ card (CharZeroDerivationRankGermData g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, arithmeticAbelianHeights_2]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.bLePow 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.mulLeMax (h.addLeMax 3 s) (h.addLeMax 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.add_memInProof (h.up h1 (by norm_num)) (h.mulLeMax h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → Bounded t P → Bounded (G' s) P :=
    fun {σ} {P} {t} ht hP => (boundedDegree_2 σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.formsImpl.1 f), fun E => mono hsG (hT.formsImpl.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (EvenCarrier g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      boundedDegree_2 (Option (CharZeroDerivationRankGermData g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.hConeEquiv a) e e' (T.hConeEquiv c)) 0
    obtain ⟨-, -, hX, -⟩ := boundedDegree_2 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.hConeEquiv a) e e').1 (T.hConeEquiv c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.formsImpl.2.2.2
    | some b => exact (boundedDegree_2 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.hConeEquiv.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, hsatImpl, -⟩ := hT.valuationConditionIff
    exact hspanDiteTrue_2 hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, hsatImpl⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.valuationConditionIff
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end Arithmetic.AbelianHeights.ThetaNullHeight
