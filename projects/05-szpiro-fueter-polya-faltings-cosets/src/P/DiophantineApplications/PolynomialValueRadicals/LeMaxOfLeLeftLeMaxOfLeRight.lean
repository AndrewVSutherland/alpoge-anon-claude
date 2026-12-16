module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial AbcStatement

private lemma naturalRadicalPos (a : ℕ) : 0 < naturalRadical a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadicalLeN {a : ℕ} (ha : 0 < a) : naturalRadical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma naturalRadicalBound (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (naturalRadicalPos b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (naturalRadicalPos a)
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma naturalRadicalBound_2 {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : naturalRadical a ≤ naturalRadical b :=
  Nat.le_of_dvd (naturalRadicalPos b) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb))

private lemma naturalRadicalLeA {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : naturalRadical (a ^ k) ≤ a := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow a hk]
  exact naturalRadicalLeN ha

private lemma naturalRadicalLeMul_3 {u v k : ℕ} (hu : 0 < u) (hvImpl : 0 < v) (hk : k ≠ 0) :
    naturalRadical (u * v ^ k) ≤ u * v :=
  (naturalRadicalBound _ _).trans (Nat.mul_le_mul (naturalRadicalLeN hu) (naturalRadicalLeA hvImpl hk))

private lemma addEqNaturalRadical {K : ℕ} (hK : NaturalInequalityAt (1 / 20) K) : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ K ^ 20 * (naturalRadical A * B * naturalRadical C) ^ 21 := by
  intro A B C hA hB hC
  have hg0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a, hAa⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b, hBBound_6⟩ := Nat.gcd_dvd_right A B
  set g := Nat.gcd A B with hg
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := B) hg0
    rwa [← hg, hAa, hBBound_6, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hAa ▸ hA)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hBBound_6 ▸ hB)
  have hCc : C = g * (a + b) := by rw [← hC, hAa, hBBound_6, mul_add]
  have h := hK a b (a + b) ha hb hcop rfl
  set r : ℝ := (naturalRadical (a * b * (a + b)) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast Nat.add_pos_left ha b
  have memComplSingletonIff : ((a + b : ℕ) : ℝ) ^ 20 ≤ (K : ℝ) ^ 20 * r ^ 21 := by
    calc ((a + b : ℕ) : ℝ) ^ 20 ≤ ((K : ℝ) * r ^ (1 + 1 / 20 : ℝ)) ^ 20 := pow_le_pow_left₀ hc0.le h 20
      _ = (K : ℝ) ^ 20 * r ^ 21 := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0]
        norm_num
  have hR : naturalRadical (a * b * (a + b)) ≤ naturalRadical A * b * naturalRadical C := by
    calc naturalRadical (a * b * (a + b)) ≤ naturalRadical a * naturalRadical b * naturalRadical (a + b) :=
          (naturalRadicalBound _ _).trans (Nat.mul_le_mul_right _ (naturalRadicalBound _ _))
      _ ≤ naturalRadical A * b * naturalRadical C := by
          gcongr
          · exact naturalRadicalBound_2 ⟨g, by rw [hAa, mul_comm]⟩ hA.ne'
          · exact naturalRadicalLeN hb
          · exact naturalRadicalBound_2 ⟨g, by rw [hCc, mul_comm]⟩ (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have key : ((C ^ 20 : ℕ) : ℝ) ≤ ((K ^ 20 * (naturalRadical A * B * naturalRadical C) ^ 21 : ℕ) : ℝ) := by
    calc ((C ^ 20 : ℕ) : ℝ) = (g : ℝ) ^ 20 * ((a + b : ℕ) : ℝ) ^ 20 := by rw [hCc]; push_cast; ring
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * r ^ 21) := by gcongr
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * ((naturalRadical A * b * naturalRadical C : ℕ) : ℝ) ^ 21) := by
          gcongr
          rw [hr]; exact_mod_cast hR
      _ ≤ (g : ℝ) ^ 21 * ((K : ℝ) ^ 20 * ((naturalRadical A * b * naturalRadical C : ℕ) : ℝ) ^ 21) := by
          gcongr
          norm_num
      _ = ((K ^ 20 * (naturalRadical A * B * naturalRadical C) ^ 21 : ℕ) : ℝ) := by rw [hBBound_6]; push_cast; ring
  exact_mod_cast key

private lemma powLeQ_4 {b f k Q : ℕ} (hb : 1 ≤ b) (h : b ^ (f + k) ≤ Q * b ^ f) : b ^ k ≤ Q := by
  rw [pow_add, mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma kLtPow_3 {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k < b ^ k :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb k)

private lemma rangeEqPow_15 {x a : ℕ} (ha : x = a + 1) (k : ℕ) : (∑ i ∈ Finset.range k, x ^ i) * a + 1 = x ^ k := by
  subst ha; exact geom_sum_mul_add a k

private lemma powLeRange_4 {x i k : ℕ} (hi : i < k) : x ^ i ≤ ∑ j ∈ Finset.range k, x ^ j :=
  Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

def corollariesInProof_419 (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

private lemma unfoldGcongrLe_11 {P P' : ℕ} (h : P ≤ P') :
    corollariesInProof_419 P ≤ corollariesInProof_419 P' := by
  unfold corollariesInProof_419
  gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma xLePow_54 {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (naturalRadical A * B * naturalRadical C) ^ 21) {x y m n : ℕ} (hs : IsGoormaghtighSolution x y m n) (hn : 4 ≤ n) :
    x ≤ corollariesInProof_419 (M * 2 ^ 42) ∧ y ≤ corollariesInProof_419 (M * 2 ^ 42) ∧
      m ≤ corollariesInProof_419 (M * 2 ^ 42) ∧
      n ≤ corollariesInProof_419 (M * 2 ^ 42) := by
  unfold corollariesInProof_419
  obtain ⟨hx2, hxy, -, hnm, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨d, hy⟩ : ∃ d, y = a + d + 1 := ⟨y - x, by omega⟩
  have ha1Impl : 1 ≤ a := by omega
  have hd1Impl : 1 ≤ d := by omega
  set S := ∑ i ∈ Finset.range n, y ^ i with hS
  have hxS : S * a + 1 = x ^ m := by rw [← hsum]; exact rangeEqPow_15 ha m
  have hyS : S * (a + d) + 1 = y ^ n := rangeEqPow_15 (by rw [hy]) n
  have hAC : a * y ^ n + d = (a + d) * x ^ m := by rw [← hxS, ← hyS]; ring
  have habc := hM (a * y ^ n) d ((a + d) * x ^ m) (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega) hAC
  have hR : naturalRadical (a * y ^ n) * d * naturalRadical ((a + d) * x ^ m) ≤ (2 * a) ^ 2 * y ^ 3 := by
    calc naturalRadical (a * y ^ n) * d * naturalRadical ((a + d) * x ^ m) ≤ (a * y) * d * ((a + d) * x) := by
          gcongr
          · exact naturalRadicalLeMul_3 (by omega) (by omega) (by omega)
          · exact naturalRadicalLeMul_3 (by omega) (by omega) (by omega)
      _ ≤ (2 * a) * y * y * (y * (2 * a)) := by gcongr <;> omega
      _ = (2 * a) ^ 2 * y ^ 3 := by ring
  have hC : a * y ^ n ≤ (a + d) * x ^ m := by rw [← hAC]; exact Nat.le_add_right _ _
  have key0Impl : (a * y ^ n) ^ 20 ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 :=
    (Nat.pow_le_pow_left hC 20).trans (habc.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hR 21)))
  have key1Impl : y ^ (20 * n) ≤ M * 2 ^ 42 * (a ^ 22 * y ^ 63) := by
    have : a ^ 20 * y ^ (20 * n) ≤ a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by
      calc a ^ 20 * y ^ (20 * n) = (a * y ^ n) ^ 20 := by ring
        _ ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 := key0Impl
        _ = a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by ring
    exact le_of_mul_le_mul_left this (pow_pos ha1Impl 20)
  generalize M * 2 ^ 42 = P at key1Impl ⊢
  have hPowEqBy_258 : y ^ (20 * n) ≤ P * y ^ 85 := by
    refine key1Impl.trans ?_
    have : a ^ 22 ≤ y ^ 22 := Nat.pow_le_pow_left (by omega) 22
    calc P * (a ^ 22 * y ^ 63) ≤ P * (y ^ 22 * y ^ 63) := by gcongr
      _ = P * y ^ 85 := by ring
  have hnN : n ≤ 85 + P := by
    by_contra h
    have h1 : y ^ (85 + (P + 1)) ≤ P * y ^ 85 :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hPowEqBy_258
    have h2 : P + 1 ≤ y ^ (P + 1) := (kLtPow_3 (by omega) _).le
    rw [pow_add] at h1
    have h3 : y ^ 85 * (P + 1) ≤ y ^ 85 * y ^ (P + 1) := Nat.mul_le_mul_left _ h2
    have h4 : 0 < y ^ 85 := pow_pos (by omega) _
    nlinarith
  have hPowIdentity_590 : x ^ n ≤ S := by rw [← hsum]; exact powLeRange_4 hnm
  have key2Impl : x ^ n * y ≤ 2 * y ^ n := by
    have h1 : S * y ≤ 2 * (S * (a + d)) := by
      rw [hy]
      have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
      nlinarith
    calc x ^ n * y ≤ S * y := Nat.mul_le_mul_right _ hPowIdentity_590
      _ ≤ 2 * (S * (a + d)) := h1
      _ ≤ 2 * y ^ n := by omega
  have hyP : y ≤ 2 ^ 22 * (P) ^ n := by
    have e4 : y ^ (85 * n) * y ≤ y ^ (20 * n * n + 22) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have e5 : y ^ (20 * n * n + 22) ≤ y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by
      calc y ^ (20 * n * n + 22) = (y ^ (20 * n)) ^ n * y ^ 22 := by ring
        _ ≤ (P * (a ^ 22 * y ^ 63)) ^ n * y ^ 22 := by gcongr
        _ = (P) ^ n * y ^ (63 * n) * ((a ^ n) ^ 22 * y ^ 22) := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * ((x ^ n) ^ 22 * y ^ 22) := by
            gcongr; omega
        _ = (P) ^ n * y ^ (63 * n) * (x ^ n * y) ^ 22 := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * (2 * y ^ n) ^ 22 := by gcongr
        _ = y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by ring
    exact le_of_mul_le_mul_left (e4.trans e5) (pow_pos (by omega) _)
  have hYEqSingle : y ≤ 2 ^ 22 * (P + 1) ^ (85 + P) := by
    refine hyP.trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hnN)
  have hmSImpl : x ^ (m - 1) ≤ S := by rw [← hsum]; exact powLeRange_4 (by omega)
  have hSubMembership : S ≤ y ^ n := by
    have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
    omega
  have hynImpl : y ^ n ≤ (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) :=
    (Nat.pow_le_pow_left hYEqSingle n).trans (Nat.pow_le_pow_right (by omega) hnN)
  have hm : m - 1 < x ^ (m - 1) := kLtPow_3 hx2 _
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma sumIdentity_151 (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

def corollariesInProof_459 (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

private lemma addBound_756 {M M' : ℕ} (h : M ≤ M') :
    corollariesInProof_459 (M + 1) ≤ corollariesInProof_459 (M' + 1) := by
  unfold corollariesInProof_459
  gcongr
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma xBound_29 {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (naturalRadical A * B * naturalRadical C) ^ 21) {x y m n : ℕ} (hs : IsGoormaghtighSolution x y m n) (hn : n = 3)
    (hm : 6 ≤ m) :
    x ≤ corollariesInProof_459 M ∧ y ≤ corollariesInProof_459 M ∧ m ≤ corollariesInProof_459 M ∧
      n ≤ corollariesInProof_459 M := by
  unfold corollariesInProof_459
  subst hn
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  have ha1Impl : 1 ≤ a := by omega
  have hxS : (1 + y + y ^ 2) * a + 1 = x ^ m := by rw [← sumIdentity_151, ← hsum]; exact rangeEqPow_15 ha m
  have hidImpl : a * (2 * y + 1) ^ 2 + (3 * x + 1) = 4 * x ^ m := by rw [← hxS, ha]; ring
  have habc := hM (a * (2 * y + 1) ^ 2) (3 * x + 1) (4 * x ^ m) (by positivity) (by omega) hidImpl
  have hR : naturalRadical (a * (2 * y + 1) ^ 2) * (3 * x + 1) * naturalRadical (4 * x ^ m) ≤
      a * (2 * y + 1) * (3 * x + 1) * (4 * x) := by
    have h1 := naturalRadicalLeMul_3 (u := a) (v := 2 * y + 1) (k := 2) (by omega) (by omega) (by omega)
    have h2 := naturalRadicalLeMul_3 (u := 4) (v := x) (k := m) (by omega) (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  have hsq : (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 ≤ 1024 * x ^ (m + 5) := by
    have hZImpl : a * (2 * y + 1) ^ 2 ≤ 4 * x ^ m := by omega
    calc (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 =
        a * (a * (2 * y + 1) ^ 2) * (3 * x + 1) ^ 2 * (16 * x ^ 2) := by ring
      _ ≤ x * (4 * x ^ m) * (4 * x) ^ 2 * (16 * x ^ 2) := by gcongr <;> omega
      _ = 1024 * x ^ (m + 5) := by ring
  have key : x ^ (21 * m + 105 + (19 * m - 105)) ≤ M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by
    have e : 21 * m + 105 + (19 * m - 105) = 40 * m := by omega
    rw [e]
    calc x ^ (40 * m) ≤ 4 ^ 40 * x ^ (40 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = ((4 * x ^ m) ^ 20) ^ 2 := by ring
      _ ≤ (M * (naturalRadical (a * (2 * y + 1) ^ 2) * (3 * x + 1) * naturalRadical (4 * x ^ m)) ^ 21) ^ 2 := by gcongr
      _ ≤ (M * (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 21) ^ 2 := by gcongr
      _ = M ^ 2 * ((a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2) ^ 21 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ M ^ 2 * (1024 * x ^ (m + 5)) ^ 21 := by gcongr
      _ = M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by ring
  have hk := powLeQ_4 (by omega) key
  have hxQ : x ≤ M ^ 2 * 1024 ^ 21 := (le_self_pow (by omega) (by omega)).trans hk
  have hMLeIntermediateField : 19 * m - 105 < M ^ 2 * 1024 ^ 21 := (kLtPow_3 hx2 _).trans_le hk
  have hxm : x ^ m ≤ (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) :=
    (Nat.pow_le_pow_left hxQ m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hy : y ≤ 4 * x ^ m := by
    have : 2 * y + 1 ≤ (2 * y + 1) ^ 2 := le_self_pow (by omega) (by omega)
    have : (2 * y + 1) ^ 2 ≤ a * (2 * y + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

def maxInProof_66 (K : ℕ → ℕ) : ℕ :=
  max (corollariesInProof_419 ((K 19 ^ 20 + 1) * 2 ^ 42)) (corollariesInProof_459 (K 19 ^ 20 + 1))

theorem xLeMax_2 {K : ℕ → ℕ} (hK : ∀ t : ℕ, NaturalInequalityAt (1 / ((t : ℝ) + 1)) (K t)) {x y m n : ℕ}
    (hs : IsGoormaghtighSolution x y m n) (hn : 4 ≤ n ∨ (n = 3 ∧ 6 ≤ m)) :
    x ≤ maxInProof_66 K ∧ y ≤ maxInProof_66 K ∧ m ≤ maxInProof_66 K ∧
      n ≤ maxInProof_66 K := by
  have e : (1 : ℝ) / (((19 : ℕ) : ℝ) + 1) = 1 / 20 := by norm_num
  have memComplSingletonIff := hK 19
  rw [e] at memComplSingletonIff
  have hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
      C ^ 20 ≤ (K 19 ^ 20 + 1) * (naturalRadical A * B * naturalRadical C) ^ 21 :=
    fun A B C hA hB hC => (addEqNaturalRadical memComplSingletonIff A B C hA hB hC).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold maxInProof_66
  rcases hn with hn | ⟨hn, hm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := xLePow_54 hM hs hn
    exact ⟨le_max_of_le_left h1, le_max_of_le_left h2, le_max_of_le_left h3, le_max_of_le_left h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := xBound_29 hM hs hn hm
    exact ⟨le_max_of_le_right h1, le_max_of_le_right h2, le_max_of_le_right h3, le_max_of_le_right h4⟩

theorem maxBound_76 {K K' : ℕ → ℕ} (h : ∀ t, K t ≤ K' t) :
    maxInProof_66 K ≤ maxInProof_66 K' := by
  have memComplSingletonIff_6 : K 19 ^ 20 ≤ K' 19 ^ 20 := Nat.pow_le_pow_left (h 19) 20
  exact max_le_max (unfoldGcongrLe_11 (Nat.mul_le_mul_right _ (Nat.succ_le_succ memComplSingletonIff_6)))
    (addBound_756 memComplSingletonIff_6)

end Corollaries
