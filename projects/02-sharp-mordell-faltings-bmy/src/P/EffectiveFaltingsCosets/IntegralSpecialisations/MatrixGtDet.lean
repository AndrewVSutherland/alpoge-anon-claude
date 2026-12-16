module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.IntegralCondition_2
open AbcStatement

namespace MulNotMemDetRowAlternatingTheory

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.chart b)}

theorem isPrimeNeTop {y : P.K} (hy : y ∈ P.chart b) : P.ChartAsIdealCondition b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem isPrimeMulNotMem {y z : P.K} (hy : P.ChartAsIdealCondition b q y) (hz : P.ChartAsIdealCondition b q z) :
    P.ChartAsIdealCondition b q (y * z) := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, htzImpl⟩ := hz
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have e : ((s * t : P.chart b) : P.K) * (y * z) = (s * y) * (t * z) := by push_cast; ring
  rw [e]
  exact mul_mem hsy htzImpl

theorem prodMembership_11 {ι : Type*} (s : Finset ι) (f : ι → P.K) (hf : ∀ i ∈ s, P.ChartAsIdealCondition b q (f i)) :
    P.ChartAsIdealCondition b q (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => isPrimeMulNotMem) (isPrimeNeTop (one_mem _)) hf

theorem asIdealIdentity_11 (x : P.chart b) :
    ∃ w : P.chart b, w ∉ q.asIdeal ∧ ∀ D : Derivation ℚ P.K P.K, D w = D x := by
  by_cases hx : x ∈ q.asIdeal
  · refine ⟨1 + x, fun h => ?_, fun D => by simp⟩
    have h1 : (1 : P.chart b) ∈ q.asIdeal := by simpa using q.asIdeal.sub_mem h hx
    exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top h1
  · exact ⟨x, hx, fun _ => rfl⟩

theorem aevalCondition_6 {w : P.chart b} (hw : w ∉ q.asIdeal) : P.AevalCondition_8 b q w := by
  have h0 : (w : P.K) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  refine ⟨h0, fun j => ⟨0, ?_, ⟨w, hw, ?_⟩⟩⟩
  · simpa using isPrimeNeTop (q := q) w.2
  · rw [pow_zero, one_mul, mul_inv_cancel₀ h0]
    exact one_mem _

end MulNotMemDetRowAlternatingTheory

open MulNotMemDetRowAlternatingTheory in
theorem matrixGtDet_6 (P : Pair) (h : Fin P.n → Derivation ℚ P.K P.K → P.K)
    (hloc : ∀ b (q : PrimeSpectrum (P.chart b)) i, ∃ (t : ℕ) (R s : Fin t → P.K),
      (∀ a, P.ChartAsIdealCondition b q (R a)) ∧ (∀ a, s a ∈ P.chart b) ∧ ∀ D, h i D = ∑ a, R a * D (s a)) :
    P.AevalConditionMatrixDetCondition 1 0 (Matrix.of fun i j => h i (P.aevalEqPolynomial j)).det := by
  intro b q
  choose t R s hR hs hD using hloc b q
  choose w hw hDerivativeEqPos using fun i a => asIdealIdentity_11 (q := q) (⟨s i a, hs i a⟩ : P.chart b)
  have h0 : ∀ i a, (w i a : P.K) ≠ 0 := fun i a h =>
    hw i a (by rw [show w i a = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  let c : (i : Fin P.n) → Fin (t i) → P.K := fun i a => R i a * w i a
  let l : (i : Fin P.n) → Fin (t i) → Fin P.n → P.K := fun i a j => P.aevalEqPolynomial j (w i a) / w i a
  have mulLeAdd : (fun i j => h i (P.aevalEqPolynomial j)) = fun i => ∑ a, c i a • l i a := by
    funext i j
    rw [hD, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, l]
    rw [← hDerivativeEqPos i a, mul_assoc, mul_div_cancel₀ _ (h0 i a)]
  have hdetImpl : (Matrix.of fun i j => h i (P.aevalEqPolynomial j)).det =
      ∑ τ : (i : Fin P.n) → Fin (t i), (∏ i, c i (τ i)) * P.matrixDet fun i => (w i (τ i) : P.K) := by
    change (Matrix.detRowAlternating (n := Fin P.n) (R := P.K)).toMultilinearMap (fun i j => h i (P.aevalEqPolynomial j)) = _
    rw [mulLeAdd, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  let e := Fintype.equivFin ((i : Fin P.n) → Fin (t i))
  refine ⟨_, fun a => ∏ i, c i (e.symm a i), fun a _ i => (w i (e.symm a i) : P.K), fun a => ?_,
    fun a _ i => aevalCondition_6 (hw _ _), ?_⟩
  · exact prodMembership_11 _ _ fun i _ => isPrimeMulNotMem (hR i _) (isPrimeNeTop (w i _).2)
  · rw [pow_zero, div_one, hdetImpl, ← e.symm.sum_comp]
    simp

end Corollaries.LogCotangent.IntegralCondition_2
