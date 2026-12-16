module

public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real

private theorem mulBoundInProof_138 (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

private theorem nLePow_3 {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem hcoefRange : CorollariesUpdateConditionCondition_15 := by
  classical
  intro C separableInProof_20 argumentInProof_19 cardCondition_62 r A a b z hz X hX f u v D t₀ H hf hdegImpl hcoefImpl hrootsInProof_8 ht₀ hBB hH
  have hT := hX
  simp only [rangeInProof_33] at hT
  push_cast at hT
  set j₀ : ℕ := corollariesUpdateCondition_22 r A a with hzposInProof
  set J : ℕ := corollariesUpdateCondition_31 r A a b with hJdef
  set η : ℝ := 1 / ((a : ℝ) + 1) with antidiagonalTupleInProof_5
  set B : ℝ := (b : ℝ) + 1 with hBdefImpl
  have hB : 0 < B := by positivity
  have hIdealEqBy : (0 : ℝ) < J := by
    have : 0 < J := by rw [hJdef, corollariesUpdateCondition_31]; omega
    exact_mod_cast this
  have hRangeEqCastNonneg : (0 : ℝ) ≤ (rangeInProof_30 C r a J : ℝ) := Nat.cast_nonneg _
  have hCastNonnegIdentity_44 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have hInfinitePlace_5 : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have hMultiplicativeIdentity : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg hCastNonnegIdentity_44 _
  have hPowEqPowNonneg_9 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg hInfinitePlace_5 _
  have hsbImpl : (rangeInProof_30 C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have hPowIdentity_510 : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have hValuationIdentity_7 : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have hClosedBallMembership : 0 < X := by linarith
  have hCastNonnegIdentity_8 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have maxNonnegative_9 : (z : ℝ) ≤ X ^ (η / 2) :=
    nLePow_3 hCastNonnegIdentity_44 (2 * (a + 1)) (by omega)
      (by rw [antidiagonalTupleInProof_5, div_div]; push_cast; congr 1; ring) hPowIdentity_510
  have hRatFuncEqHahnSeries : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    nLePow_3 hInfinitePlace_5 (a + 1) (by omega) (by rw [antidiagonalTupleInProof_5]; push_cast; ring) hValuationIdentity_7
  have hLogLeR_2 : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((corollariesUpdateCondition_23 r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [corollariesUpdateCondition_23] at this
    push_cast at this
    linarith
  have hz1Impl : 1 ≤ z := by
    have : 0 < corollariesUpdateCondition_23 r b := by rw [corollariesUpdateCondition_23]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hz1Impl
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((corollariesUpdateCondition_31 r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [corollariesUpdateCondition_31, hBdefImpl]; push_cast; ring
    rw [hJdef, this]
    linarith
  have hUnderIdentity : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add hClosedBallMembership]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle maxNonnegative_9 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hSdef
  have h1 := separableInProof_20 f u v D hrootsInProof_8 t₀ H z hz1Impl
  have hCardEqCardLe : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply mulBoundInProof_138 f hf r J hdegImpl
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have hScIdentity_5 : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have hLtOfLtOfLeIdentity_2 : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at hScIdentity_5 hLtOfLtOfLeIdentity_2
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have hcountImpl := cardCondition_62 r A a J X hsbImpl f u v D m hf hdegImpl hcoefImpl hrootsInProof_8 habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans hcountImpl)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨hIMemRange, hiS⟩ := hi
      rw [hSdef, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, hpD, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using hIMemRange, p, hp, hUnderIdentity p hHp, hpD, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have hAddBound_18 := argumentInProof_19 S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    hAddBound_18.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCardEqCardLe) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have hSLeMul : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 hCastNonnegIdentity_8, mul_le_mul_of_nonneg_left (hRatFuncEqHahnSeries.trans hH)
        hIdealEqBy.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk hIdealEqBy
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hMdefImpl
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have mulRightInProof : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast hdegImpl
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left hLogLeR_2 (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨hmI, p, hp, hPowEqPolynomial_2, hpD, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [hMdefImpl, mem_filter]
      exact ⟨hmI, p, hp, hPowEqPolynomial_2, hpz, fun h => hpD (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [hSdef, mem_filter]
      exact ⟨hmI, p, hp, hPowEqPolynomial_2, not_le.1 hpz, hpD, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end Corollaries.PowerFreeValues
