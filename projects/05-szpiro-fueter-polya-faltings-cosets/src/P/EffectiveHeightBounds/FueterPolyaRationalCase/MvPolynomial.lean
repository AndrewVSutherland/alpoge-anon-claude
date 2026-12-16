module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

namespace Arithmetic.Deduction.RationalValues

namespace FrameGenusCondition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def mvPolynomialInProof_103 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem matrixEqMvPolynomial_5 {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = mvPolynomialInProof_103 D φ j c := by
  simp [Matrix.mulVec, dotProduct, mvPolynomialInProof_103, mul_comm]

theorem mvPolynomialIdentity_631 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (mvPolynomialInProof_103 D φ j c) =
      mvPolynomialInProof_103 D φ j (fun i => D (c i)) + mvPolynomialInProof_103 D φ (j + 1) c := by
  simp only [mvPolynomialInProof_103, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem mvPolynomialIdentity_659 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    mvPolynomialInProof_103 D φ j (fun i => a * c i) = a * mvPolynomialInProof_103 D φ j c := by
  simp only [mvPolynomialInProof_103, Finset.mul_sum, mul_assoc]

theorem mvPolynomialIdentity_528 {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    mvPolynomialInProof_103 D φ j c =
      mvPolynomialInProof_103 D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [mvPolynomialInProof_103, Fin.sum_univ_castSucc]

theorem mvPolynomialEqZero_90 {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : mvPolynomialInProof_103 D φ j c = 0 := by
  induction j with
  | zero => simpa [mvPolynomialInProof_103] using h
  | succ j ih =>
    have := mvPolynomialIdentity_631 D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [mvPolynomialInProof_103] using this.symm

theorem sumIdentity_641 : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, hNeInProof⟩ := sumIdentity_641 n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => hNeInProof (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, mvPolynomialInProof_103 D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [matrixEqMvPolynomial_5 D]
          simpa [mvPolynomialIdentity_528, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, mvPolynomialInProof_103 D φ j v = 0 := fun j hj => by
        have := congr_fun hvImpl ⟨j, hj⟩
        rwa [matrixEqMvPolynomial_5 D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        hv0Impl (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with hCEqAdd
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, mvPolynomialInProof_103 D φ j c = 0 := fun j hj => by
        rw [hCEqAdd, mvPolynomialIdentity_659, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := mvPolynomialIdentity_631 D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [mvPolynomialInProof_103] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end FrameGenusCondition

open FrameGenusCondition in
theorem addZeroUnfold : FrameGenusCondition := by
  intro K _ _ D n φ
  constructor
  · intro h hdetImpl
    obtain ⟨c, hc, hsum, hNeInProof⟩ := sumIdentity_641 D n φ hdetImpl
    exact hNeInProof (h c hc hsum)
  · intro hdetImpl c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero hdetImpl (funext fun j => ?_)
    rw [matrixEqMvPolynomial_5 D]
    exact mvPolynomialEqZero_90 D φ c hc hsum j

end Arithmetic.Deduction.RationalValues
