module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AbcStatement

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.chart b)}

private lemma idealNeTopIffOne : P.ChartAsIdealCondition b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma isPrimeMulNotMem {y y' : P.K} (h : P.ChartAsIdealCondition b q y) (h' : P.ChartAsIdealCondition b q y') :
    P.ChartAsIdealCondition b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', hValuationLeOneIffIdentity_5⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.chart b).mul_mem hsy hValuationLeOneIffIdentity_5
  convert hmem using 1
  push_cast
  ring

private lemma prodMembership_11 {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.ChartAsIdealCondition b q (y i)) : P.ChartAsIdealCondition b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => isPrimeMulNotMem) idealNeTopIffOne fun i _ => h i

private lemma aevalConditionIdentity {z : P.K} (hz : P.ChartAsIdealCondition b q z) :
    ∃ u, P.AevalCondition_8 b q u ∧ P.ChartAsIdealCondition b q u ∧ ∀ j, P.aevalEqPolynomial j z = P.aevalEqPolynomial j u := by
  obtain ⟨s, hs, heightLeFinrank⟩ := hz
  set a : P.chart b := ⟨s * z, heightLeFinrank⟩ with mvPowerSeriesSlice
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have hasImpl : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have hsuImpl : (s : P.K) * (z + 1) = ((a + s : P.chart b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have hNeInProof : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.chart b) = 0 := Subtype.ext (by rw [← hsuImpl, h0, mul_zero]; rfl)
      exact hasImpl (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.ChartAsIdealCondition b q (z + 1) := ⟨s, hs, hsuImpl ▸ (a + s).2⟩
    have hinv : P.ChartAsIdealCondition b q (z + 1)⁻¹ := by
      refine ⟨a + s, hasImpl, ?_⟩
      rw [← hsuImpl, mul_inv_cancel_right₀ hNeInProof]
      exact s.2
    refine ⟨z + 1, ⟨hNeInProof, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have hNeInProof : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.ChartAsIdealCondition b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ hNeInProof]
      exact s.2
    refine ⟨z, ⟨hNeInProof, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, heightLeFinrank⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, heightLeFinrank⟩
    · rwa [pow_zero, one_mul]

private lemma matrixEqMatrixDet_2 (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.aevalEqPolynomial j (u i)).det = (∏ i, u i) * P.matrixDet u := by
  rw [Pair.matrixDet, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem prodMembershipPowZero : PairMatrixCondition := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg hderImpl using fun a e i => aevalConditionIdentity (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => isPrimeMulNotMem (hc a) (prodMembership_11 fun e => prodMembership_11 fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [hderImpl]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    matrixEqMatrixDet_2 (u a e) fun i => (hu a e i).1

end Arithmetic.V.SchemeSetting
