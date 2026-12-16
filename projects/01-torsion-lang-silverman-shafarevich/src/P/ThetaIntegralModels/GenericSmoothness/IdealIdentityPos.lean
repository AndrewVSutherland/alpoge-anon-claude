module
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial
public import P.ThetaIntegralModels.GenericSmoothness.ExpIdealCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

namespace GenRootAlgebraMapWeightedData

variable (P : GenRootAlgebraMapWeightedData g M)

private theorem mulMemI_2 {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem idealIdentityPos_3 {α : Type*} (F : α → subalgebraSubalgebraOpens g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F f).1)
    {y : subalgebraSubalgebraOpens g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.CardCarrier ℤ}
    (hq : aeval P.cardCarrier q = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.totalDegreeEqAeval_3 (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with hLdef
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.CardCarrier ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with hPInProof_3
  have hH : ∀ i ∈ a.support, aeval P.cardCarrier (H i) =
      L * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [hPInProof_3, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : subalgebraSubalgebraOpens g M →+* FractionRingSubalgebraOpensCarrier g :=
    (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp (subalgebraSubalgebraOpens g M).val.toRingHom
  have hφ : ∀ z : subalgebraSubalgebraOpens g M, φ z = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.CardCarrier ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with hQEqAdd
  have hQ : Q ∈ P.idealIdentity_3 := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.cardCarrier (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : FractionRingSubalgebraOpensCarrier g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [hQEqAdd, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.idealIdentity_3 ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [hQEqAdd, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem idealIdentityPos (hradImpl : ExpIdealCondition g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ,
      (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
        aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → subalgebraSubalgebraOpens g M := fun k => ∑ σ, (n k σ : subalgebraSubalgebraOpens g M) * expInProof_16 M σ
  have hy : ∀ k, aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (y k).1 := by
    intro k
    rw [hnq k, subalgebraOpens_6]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (subalgebraSubalgebraOpens g M)),
      (∀ σ, ArithmeticAbelianHeightsCondition_9 σ → expInProof_16 M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have hSubmoduleEqValuationSubring : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.idealIdentityPos_3 (fun f => ⟨subalgebraOpens_3 M f, subalgebraOpensMembership M f⟩) hc W hW
      (hmem k _ fun σ hσ => (hradImpl.1 σ hσ).1) (hy k)
  have hValueEqZero_19 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.idealIdentityPos_3 (fun E => ⟨subalgebraOpens_4 M E, subalgebraOpensMembership_2 M E⟩) hc D hD
      (hmem k _ fun σ hσ => (hradImpl.1 σ hσ).2) (hy k)
  choose submonoidInProof_7 hNW submonoidInProof_38 using hSubmoduleEqValuationSubring
  choose PolynomialEvalCondition transcendentalZMod radicalInProof using hValueEqZero_19
  refine ⟨∏ k, submonoidInProof_7 k * PolynomialEvalCondition k, Finset.prod_pos fun k _ => Nat.mul_pos (hNW k) (transcendentalZMod k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => submonoidInProof_7 k * PolynomialEvalCondition k) (Finset.mem_univ k)
  constructor
  · have h := mulMemI_2 (PolynomialEvalCondition k * e) (submonoidInProof_38 k)
    rwa [← mul_assoc, ← he] at h
  · have h := mulMemI_2 (submonoidInProof_7 k * e) (radicalInProof k)
    rwa [← mul_assoc, mul_comm (PolynomialEvalCondition k), ← he] at h

end GenRootAlgebraMapWeightedData

end Arithmetic.AbelianHeights
