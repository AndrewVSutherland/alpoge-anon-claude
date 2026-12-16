module
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open Arithmetic.V.EffectiveForm MvPolynomial

namespace MonomialZeroEqZeroOfAevalEqZeroTheory

variable (σ : Type) [Fintype σ] (e : ℕ)

open scoped Classical in
def piFinsetRange_3 : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

open scoped Classical in
def mvPolynomialInProof_368 : Finset (MvPolynomial σ ℤ) :=
  (Fintype.piFinset fun _ : piFinsetRange_3 σ e => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).image
    fun f => ∑ m : piFinsetRange_3 σ e, monomial (m : σ →₀ ℕ) (f m)

variable {σ e}

theorem cardBound_182 : (piFinsetRange_3 σ e).card ≤ (e + 1) ^ Fintype.card σ := by
  classical
  unfold piFinsetRange_3
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

theorem mvPolynomialLeCard_4 : (mvPolynomialInProof_368 σ e).card ≤ (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  unfold mvPolynomialInProof_368
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
  have h1 : ((2 : ℤ) ^ e + 1 - -2 ^ e).toNat = 2 ^ (e + 1) + 1 := by
    have : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
    rw [this, pow_succ]
    generalize 2 ^ e = a
    omega
  rw [h1]
  exact Nat.pow_le_pow_right (by positivity) cardBound_182

theorem hMemMvPolynomial {H : MvPolynomial σ ℤ} (hH : Bounded e H) : H ∈ mvPolynomialInProof_368 σ e := by
  classical
  have hsupp : H.support ⊆ piFinsetRange_3 σ e := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    have h := ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hH.1
    rw [Finset.mem_range]
    omega
  unfold mvPolynomialInProof_368
  refine Finset.mem_image.2 ⟨fun m => H.coeff m, Fintype.mem_piFinset.2 fun m => ?_, ?_⟩
  · rw [Finset.mem_Icc, ← abs_le]
    by_cases hm : (m : σ →₀ ℕ) ∈ H.support
    · have h := (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    · rw [notMem_support_iff.1 hm]
      simp
  · conv_rhs => rw [H.as_sum]
    rw [Finset.sum_coe_sort (piFinsetRange_3 σ e) (fun m => monomial m (H.coeff m))]
    exact (Finset.sum_subset hsupp fun m _ hm => by rw [notMem_support_iff.1 hm, monomial_zero]).symm

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem addBound_223 {G : ℕ → ℕ} (hG : ValuationCondition G) (e n : ℕ) :
    (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ G^[3] (e + n) := by
  set b := e + n
  have key : (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ (2 ^ (b + 2)) ^ ((b + 2) ^ (b + 2) + 1) := by
    rw [pow_succ (2 ^ (b + 2)) ((b + 2) ^ (b + 2))]
    have h2 : 2 ^ (e + 1) + 1 ≤ 2 ^ (b + 2) := by
      have := Nat.one_le_two_pow (n := e + 1)
      have h3 : 2 ^ (e + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_succ 2 (e + 1)] at h3
      omega
    have h4 : (e + 1) ^ n ≤ (b + 2) ^ (b + 2) :=
      (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h5 : e ≤ 2 ^ (b + 2) :=
      e.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity) h4)) h5
  have h1 : (b + 2) ^ (b + 2) ≤ G b := hG.2 b
  have h2 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
  have h6Impl : G (G b) < G (G (G b)) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)).trans_le (hG.2 (G (G b)))
  calc (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ (2 ^ (b + 2)) ^ ((b + 2) ^ (b + 2) + 1) := key
    _ ≤ (G b + 2) ^ ((b + 2) ^ (b + 2) + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G b) := hG.2 _
    _ ≤ G^[3] b := h6Impl.le

end MonomialZeroEqZeroOfAevalEqZeroTheory

open MonomialZeroEqZeroOfAevalEqZeroTheory in
theorem aevalNeZero_18 {G : ℕ → ℕ} (hG : ValuationCondition G) (e : ℕ) (σ : Type) [Fintype σ] :
    ∃ Q : MvPolynomial σ ℤ, Bounded (G^[3] (e + Fintype.card σ)) Q ∧
      (∀ {F : Type} [CommRing F] (t : σ → F), aeval t Q ≠ 0 → ¬ Exceptional e t) ∧
      ∀ {K : Type} [Field K] [CharZero K] (t : σ → K), AlgebraicIndependent ℚ t → aeval t Q ≠ 0 := by
  classical
  set S := (mvPolynomialInProof_368 σ e).filter fun H => H ≠ 0 ∧ Bounded e H
  refine ⟨∏ H ∈ S, H, ?_, ?_, ?_⟩
  · have hprodImpl : Bounded (S.card * e) (∏ H ∈ S, H) :=
      ((boundedDegree_2 σ (MvPolynomial σ ℤ) e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S id
        fun H hH => (Finset.mem_filter.1 hH).2.2).2
    refine boundedDegree hprodImpl ?_
    calc S.card * e ≤ (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card σ * e :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans mvPolynomialLeCard_4)
      _ ≤ G^[3] (e + Fintype.card σ) := addBound_223 hG e _
  · intro F _ t hQ ⟨H, hH0, boundedDegree_138, hHt⟩
    have hmem : H ∈ S := Finset.mem_filter.2 ⟨hMemMvPolynomial boundedDegree_138, hH0, boundedDegree_138⟩
    have hdvd := map_dvd (aeval t) (Finset.dvd_prod_of_mem (fun H : MvPolynomial σ ℤ => H) hmem)
    rw [hHt, zero_dvd_iff] at hdvd
    exact hQ hdvd
  · intro K _ _ t ht
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun H hH h0 => (Finset.mem_filter.1 hH).2.1 ?_
    rw [← aeval_map_algebraMap ℚ] at h0
    exact map_injective _ (algebraMap ℤ ℚ).injective_int
      (by rw [ht.eq_zero_of_aeval_eq_zero _ h0, map_zero])

end Corollaries.LogCotangent.GPointConditionCondition
