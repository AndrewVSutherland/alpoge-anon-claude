module
public import P.DiophantineApplications.ProgressionPerfectPowers.RangeDivisibility
public import P.DiophantineApplications.ProgressionPerfectPowers.NaturalRadicalLeMul
public import P.DiophantineApplications.ProgressionPerfectPowers.IcoLePow
public import P.DiophantineApplications.ProgressionPerfectPowers.PrimeLeIcc
public import P.DiophantineApplications.ProgressionPerfectPowers.MaxLeNaturalRadical
public import P.DiophantineApplications.ProgressionPerfectPowers.ProdLeFilter

@[expose] public section

noncomputable section

namespace Corollaries

open AbcStatement

private lemma naturalRadicalLeOne : naturalRadical 1 ≤ 1 := by
  simp [naturalRadical]

private lemma naturalRadicalBound (x y : ℕ) : naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  have hpos : ∀ m : ℕ, 0 < naturalRadical m := fun m =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h0 : naturalRadical 0 = 1 := by simp [naturalRadical]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul, h0, one_mul]
    exact hpos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mul_zero, h0, mul_one]
    exact hpos x
  have hu := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hi : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← hu]
  exact Nat.le_mul_of_pos_right _ hi

theorem mulLtPow_2 (hF : CastRingHomSeparableCondition_10) : ∃ k₁ : ℕ, ∀ n d k y l : ℕ,
    IsPerfectPowerProgression n d k y l → k₁ ≤ k → corollariesInProof_22 n d k * corollariesInProof_22 n d k < k ^ 3 := by
  obtain ⟨c, hc, hcb⟩ := maxLeNaturalRadical hF 600 30 (ε := 1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := prodLeFilter
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℝ) ^ 55 / c ^ 2)
  refine ⟨max K (max B 1), fun n d k y l h hk => ?_⟩
  have ⟨hn, hd, hnd, _, _⟩ := h
  have hKBound_3 : K ≤ k := le_of_max_le_left hk
  have topInProof_63 : B ≤ k := (le_max_left B 1).trans (le_of_max_le_right hk)
  have hk1Impl : 1 ≤ k := (le_max_right B 1).trans (le_of_max_le_right hk)
  by_contra hlt
  rw [not_lt] at hlt
  set H := corollariesInProof_22 n d k with hPInProof_3
  have hCastRingHomNeMapZero : ∀ i < k, n + i * d ≤ H := fun i hi => by
    simp only [hPInProof_3, corollariesInProof_22]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) n
  have hkH : k ≤ H := by
    have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
    simp only [hPInProof_3, corollariesInProof_22]
    omega
  set a := k - k / 2 with ha
  have hak : a + k / 2 = k := by omega
  set r : ℕ → ℕ := fun i => primeFactorsFilter_3 k (n + i * d) with hr
  have hCompletionIdentityEqUnfold : ∀ i, 0 < r i := fun i =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
  have hprodImpl : ∏ i ∈ Finset.Ico a k, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k := by
    have := icoLePow k a (k / 2) hnd
    rwa [hak] at this
  have hcard : (Finset.Ico a k).card = k / 2 := by
    rw [Nat.card_Ico]
    omega
  have hgood := hK k hKBound_3 (Finset.Ico a k) r hcard (fun i _ => hCompletionIdentityEqUnfold i) hprodImpl
  set G := (Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6) with hG
  obtain ⟨j, hj, hPrimrec_5⟩ := primeLeIcc (G := G) (a := a) (b := k) (W := 600) (N := 30)
    (by norm_num) (Finset.filter_subset _ _) (by
      have : (k - a) / 600 = k / 1200 := by
        rw [show k - a = k / 2 by omega, Nat.div_div_eq_div_mul]
      rw [this]
      simpa using hgood)
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hPrimrec_5
  have hT : ∀ i ∈ T, i < k ∧ r i ^ 5 ≤ k ^ 6 ∧ j ≤ i ∧ i < j + 600 := by
    intro i hi
    have := hTsub hi
    simp only [hG, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1.2, this.1.2, this.2⟩
  set s := T.image (fun i => i - j) with hs
  have hinj : Set.InjOn (fun i => i - j) T := by
    intro x hx z hz hxz
    have := (hT x hx).2.2.1
    have := (hT z hz).2.2.1
    simp only at hxz
    omega
  have hscard : s.card = 30 := by
    rw [hs, Finset.card_image_of_injOn hinj, hTcard]
  have hsWImpl : s ⊆ Finset.range 600 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have := hT i hi
    rw [Finset.mem_range]
    omega
  set a' := n + j * d with ha'
  have hPrimrec_2 : 0 < a' := by omega
  have hcop : a'.Coprime d := (Nat.coprime_add_mul_right_left n d j).2 hnd
  have hlowImpl := hcb s hsWImpl hscard a' d hPrimrec_2 hd hcop
  have hProdIdentity_7 : ∏ t ∈ s, (a' + t * d) = ∏ i ∈ T, (n + i * d) := by
    rw [hs, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (hT i hi).2.2.1
    rw [ha', add_assoc, ← add_mul, Nat.add_sub_cancel' this]
  set R := naturalRadical (∏ i ∈ T, (n + i * d)) with hR
  have hradImpl : ∀ i ∈ T, naturalRadical (n + i * d) ^ 10 ≤ k ^ 6 * H ^ 5 := by
    intro i hi
    obtain ⟨hik, hri, -, -⟩ := hT i hi
    have hsq := naturalRadicalLeMul (K := k) (m := n + i * d) (by omega)
      (fun p hp hkp hpd => powDvdAdd_2 h hp hkp hik hpd)
    calc naturalRadical (n + i * d) ^ 10 = (naturalRadical (n + i * d) ^ 2) ^ 5 := by ring
      _ ≤ (r i * H) ^ 5 := Nat.pow_le_pow_left (hsq.trans (Nat.mul_le_mul_left _ (hCastRingHomNeMapZero i hik))) 5
      _ = r i ^ 5 * H ^ 5 := by ring
      _ ≤ k ^ 6 * H ^ 5 := Nat.mul_le_mul_right _ hri
  have hP : (∏ i ∈ T, naturalRadical (n + i * d)) ^ 10 ≤ (k ^ 6 * H ^ 5) ^ 30 := by
    rw [← Finset.prod_pow, ← hTcard, ← Finset.prod_const]
    exact Finset.prod_le_prod hradImpl
  have hR1 : R ≤ ∏ i ∈ T, naturalRadical (n + i * d) :=
    Finset.le_prod_of_submultiplicative naturalRadical naturalRadicalLeOne naturalRadicalBound T _
  have hPowIdentity_344 : k ^ 180 ≤ H ^ 120 :=
    calc k ^ 180 = (k ^ 3) ^ 60 := by ring
      _ ≤ (H * H) ^ 60 := Nat.pow_le_pow_left hlt 60
      _ = H ^ 120 := by ring
  have hupImpl : R ^ 10 ≤ (H ^ 27) ^ 10 :=
    calc R ^ 10 ≤ (∏ i ∈ T, naturalRadical (n + i * d)) ^ 10 := Nat.pow_le_pow_left hR1 10
      _ ≤ (k ^ 6 * H ^ 5) ^ 30 := hP
      _ = k ^ 180 * H ^ 150 := by ring
      _ ≤ H ^ 120 * H ^ 150 := Nat.mul_le_mul_right _ hPowIdentity_344
      _ = (H ^ 27) ^ 10 := by ring
  have nhdsInProof : R ≤ H ^ 27 := le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hupImpl
  have hexpImpl : ((30 : ℕ) : ℝ) - 2 - 1 / 2 = (55 / 2 : ℝ) := by norm_num
  rw [hexpImpl, hProdIdentity_7] at hlowImpl
  set M := max (a' : ℝ) (d : ℝ) with hM
  have hM0Impl : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0Impl]
    norm_num
  have sqrtCard_3 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast nhdsInProof
  have h1 : c ^ 2 * M ^ 55 ≤ (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ c * M ^ (55 / 2 : ℝ) := mul_nonneg hc.le (Real.rpow_nonneg hM0Impl _)
    have := pow_le_pow_left₀ hlhs (hlowImpl.trans sqrtCard_3) 2
    calc c ^ 2 * M ^ 55 = (c * M ^ (55 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hsq]
      _ ≤ ((H : ℝ) ^ 27) ^ 2 := this
      _ = (H : ℝ) ^ 54 := by ring
  have h2aImpl : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [hPInProof_3, corollariesInProof_22, ha']
    nlinarith
  have hMulEqBy_107 : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h2aImpl
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : c ^ 2 * (H : ℝ) ^ 55 ≤ 2 ^ 55 * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) hMulEqBy_107 55
    calc c ^ 2 * (H : ℝ) ^ 55 ≤ c ^ 2 * (2 * M) ^ 55 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ 55 * (c ^ 2 * M ^ 55) := by ring
      _ ≤ 2 ^ 55 * (H : ℝ) ^ 54 := by gcongr
  have realInProof_46 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : c ^ 2 * (H : ℝ) ≤ 2 ^ 55 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (c ^ 2 * (H : ℝ)) * (H : ℝ) ^ 54 ≤ 2 ^ 55 * (H : ℝ) ^ 54 :=
      calc (c ^ 2 * (H : ℝ)) * (H : ℝ) ^ 54 = c ^ 2 * (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have hCoeffBound : (B : ℝ) ≤ H := by exact_mod_cast topInProof_63.trans hkH
  have hc2Impl : 0 < c ^ 2 := by positivity
  rw [div_lt_iff₀ hc2Impl] at hB
  nlinarith

end Corollaries
