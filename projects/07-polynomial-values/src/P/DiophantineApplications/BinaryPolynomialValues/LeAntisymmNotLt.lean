module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace MemOfPredEqEtaTheory
open Finset

theorem rangeEqAdd_29 (m : ℕ) : ∑ n ∈ range m, 4 * (n + 1) = 2 * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

theorem leAntisymmNotLt (F : ℕ → ℕ → ℚ) (e : ℕ × ℕ ≃ ℕ) (hF : ∀ x y, F x y = (e (x, y) : ℚ)) (K : ℕ)
    (hlowImpl : ∀ x y : ℕ, ((x : ℚ) + y) ^ 2 + 2 * x * y - K * (x + y) - K ≤ 2 * F x y) : False := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 20 * (K + 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = L + 2 * K + 3 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 32 * L ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 7 * L + M := ⟨_, rfl⟩
  have hbig : ∀ x y : ℕ, F x y ≤ N → x + y < S := by
    intro x y hxy
    by_contra hc
    have hn : ((8 * L + 2 * K + 3 : ℕ) : ℚ) ≤ (x : ℚ) + y := by
      exact_mod_cast (by omega : 8 * L + 2 * K + 3 ≤ x + y)
    have h1 := hlowImpl x y
    have hxy0 : (0 : ℚ) ≤ x * y := by positivity
    have hLogBound_45 : (N : ℚ) = 32 * (L : ℚ) ^ 2 := by rw [hN]; push_cast; ring
    push_cast at hn
    have hK : (0 : ℚ) ≤ K := by positivity
    have hL0Impl : (0 : ℚ) ≤ L := by positivity
    have hprodImpl : ((8 * L + 2 * K + 3 : ℚ)) * (8 * L + K + 3) ≤ ((x : ℚ) + y) * ((x : ℚ) + y - K) :=
      mul_le_mul hn (by linarith) (by positivity) (by linarith)
    nlinarith
  have hmid : ∀ x y : ℕ, 7 * L ≤ x + y → x + y ≤ 4 * x → x + y ≤ 4 * y → (N : ℚ) < F x y := by
    intro x y h7 hx hy
    have hMulLeMulOfNonnegLeftIdentity : ((7 * L : ℕ) : ℚ) ≤ (x : ℚ) + y := by exact_mod_cast h7
    have hx' : ((x + y : ℕ) : ℚ) ≤ ((4 * x : ℕ) : ℚ) := by exact_mod_cast hx
    have hy' : ((x + y : ℕ) : ℚ) ≤ ((4 * y : ℕ) : ℚ) := by exact_mod_cast hy
    push_cast at hMulLeMulOfNonnegLeftIdentity hx' hy'
    have h1 := hlowImpl x y
    have hLogBound_45 : (N : ℚ) = 32 * (L : ℚ) ^ 2 := by rw [hN]; push_cast; ring
    have hLamIdentity_4 : (L : ℚ) = 20 * ((K : ℚ) + 1) := by rw [hL]; push_cast; ring
    have hK : (0 : ℚ) ≤ K := by positivity
    have hPowEqBy_615 : 3 * ((x : ℚ) + y) ^ 2 ≤ 16 * x * y := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hy')]
    have hprodImpl : (7 * (L : ℚ)) * (77 * L - 8 * K) ≤ ((x : ℚ) + y) * (11 * ((x : ℚ) + y) - 8 * K) :=
      mul_le_mul hMulLeMulOfNonnegLeftIdentity (by linarith) (by rw [hLamIdentity_4]; nlinarith) (by positivity)
    nlinarith
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ), P = (range S ×ˢ range S).filter (fun p => F p.1 p.2 ≤ N) :=
    ⟨_, rfl⟩
  have hCardEqBy_76 : N + 1 ≤ P.card := by
    have hsub : (range (N + 1)).map e.symm.toEmbedding ⊆ P := by
      intro p hp
      simp only [mem_map, mem_range, Equiv.coe_toEmbedding] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hvImpl : F (e.symm k).1 (e.symm k).2 ≤ N := by
        rw [hF, Prod.mk.eta, Equiv.apply_symm_apply]; exact_mod_cast (by omega : k ≤ N)
      have := hbig _ _ hvImpl
      simp only [hP, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, hvImpl⟩
    simpa using card_le_card hsub
  have hSLeUniv : P.card = ∑ n ∈ range S, (P.filter (fun p => p.1 + p.2 = n)).card :=
    card_eq_sum_card_fiberwise fun p (hp : p ∈ P) => by
      rw [hP, mem_filter] at hp
      exact mem_range.2 (hbig _ _ hp.2)
  have honeImpl : ∀ n ∈ range S, 4 * (P.filter (fun p => p.1 + p.2 = n)).card ≤
      if n < 7 * L then 4 * (n + 1) else 2 * n + 8 := by
    intro n _
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.filter (fun p => p.1 + p.2 = n) := ⟨_, rfl⟩
    rw [← hQ]
    have hinj : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) := by
      intro p hp q hq hpq
      simp only [hQ, coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext hpq (by omega)
    have hcard : Q.card = (Q.image Prod.fst).card := (card_image_of_injOn hinj).symm
    split_ifs with h7
    · have hsub : Q.image Prod.fst ⊆ range (n + 1) := by
        intro x hx
        simp only [mem_image, hQ, mem_filter] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact mem_range.2 (by omega)
      have := card_le_card hsub
      simp only [card_range] at this
      omega
    · have hsub : Q.image Prod.fst ⊆ range (n / 4 + 1) ∪ Icc (n - n / 4) n := by
        intro x hx
        simp only [mem_image, hQ, mem_filter, hP] at hx
        obtain ⟨p, ⟨⟨_, coprimeCard⟩, hpn⟩, rfl⟩ := hx
        have : ¬ (n ≤ 4 * p.1 ∧ n ≤ 4 * p.2) := fun h =>
          absurd coprimeCard (not_le.2 (hmid p.1 p.2 (by omega) (by omega) (by omega)))
        simp only [mem_union, mem_range, mem_Icc]
        omega
      have h1 := card_le_card hsub
      have h2 := card_union_le (range (n / 4 + 1)) (Icc (n - n / 4) n)
      simp only [card_range, Nat.card_Icc] at h1 h2
      omega
  have hsum : 4 * P.card ≤ 2 * (7 * L) * (7 * L + 1) + M * (2 * (7 * L + M) + 8) := by
    rw [hSLeUniv, mul_sum]
    refine (sum_le_sum honeImpl).trans ?_
    rw [hS, sum_range_add]
    have h1 : ∑ n ∈ range (7 * L), (if n < 7 * L then 4 * (n + 1) else 2 * n + 8) =
        ∑ n ∈ range (7 * L), 4 * (n + 1) :=
      sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn)
    have h2 : ∑ j ∈ range M, (if 7 * L + j < 7 * L then 4 * (7 * L + j + 1)
        else 2 * (7 * L + j) + 8) ≤
        ∑ j ∈ range M, (2 * (7 * L + M) + 8) :=
      sum_le_sum fun j hj => by
        have := mem_range.1 hj
        rw [ite_eq_right (by omega)]
        omega
    rw [h1, rangeEqAdd_29]
    simp only [sum_const, card_range, smul_eq_mul] at h2
    omega
  have : 4 * (N + 1) ≤ 2 * (7 * L) * (7 * L + 1) + M * (2 * (7 * L + M) + 8) := by omega
  rw [hN, hM, hL] at this
  nlinarith

end MemOfPredEqEtaTheory
end Arithmetic.Deduction.BinaryValues
