module
public import P.DiophantineApplications.PolynomialValueRadicals.LogLePadicValNat
public import P.DiophantineApplications.PolynomialValueRadicals.NaturalRadicalLePow
public import P.DiophantineApplications.PolynomialValueRadicals.ALePadicValNat

@[expose] public section

namespace Corollaries

private theorem logLePadicValNat_2 (t : ℝ) (c : ℕ)
    (hc : ∀ a, a ≤ c → Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * t) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ c) →
      Real.log ((l.map Nat.factorial).prod : ℝ) ≤ (padicValNat 2 (l.map Nat.factorial).prod : ℝ) * t
  | [], _ => by simp
  | a :: l, hl => by
    have ih := logLePadicValNat_2 t c hc l fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hc a (hl a List.mem_cons_self)
    have hQ : (l.map Nat.factorial).prod ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hQ' : ((l.map Nat.factorial).prod : ℝ) ≠ 0 := by exact_mod_cast hQ
    have hA : (a.factorial : ℝ) ≠ 0 := by positivity
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Real.log_mul hA hQ', padicValNat.mul (Nat.factorial_ne_zero a) hQ, Nat.cast_add]
    linarith

def corollariesInProof_286 : ℕ := 2 * (2 ^ 11000 + 4) ^ 2 + 4 ^ 50

private theorem logLogPow (B : ℕ) (hB : ∀ b : ℕ, B ≤ b → ∀ a : ℕ, a ≤ b →
      Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10))
    (n m b : ℕ) (l : List ℕ) (hn : 2 * (B + 4) ^ 2 + 4 ^ 50 ≤ n) (hMulLtN : 2 * m < n)
    (hbmImpl : b + m ≤ n) (differentiableOnEqExp : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (hprodImpl : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  have hLogEqBy_4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hConstantZeroEqNormNonneg : B + 4 ≤ n := by nlinarith [Nat.zero_le (4 ^ 50)]
  have hmn : m ≤ n := by lia
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  set L := Real.log n with hLdef
  have hL : 100 * Real.log 2 ≤ L := by
    have h4 : ((4 : ℕ) : ℝ) ^ 50 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 50 ≤ n by lia)
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set lam := L / Real.log 2 with hlam
  have hLogEqBy_24 : Real.logb 2 n = lam := rfl
  rw [hLogEqBy_24] at differentiableOnEqExp
  have hLamNonneg_2 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hLogEqBy_87 : lam ≤ 3 / 2 * L := by
    rw [hlam, div_le_iff₀ (by linarith)]; nlinarith
  have hk : (Nat.log 2 n : ℝ) ≤ lam := by
    have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by lia)
    have := Real.log_le_log (by positivity) h1
    push_cast at this
    rw [Real.log_pow] at this
    rw [hlam, le_div_iff₀ (by linarith)]; linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set P := n.descFactorial m with hP
  have hP0 : P ≠ 0 := by rw [hP, Ne, Nat.descFactorial_eq_zero_iff_lt]; lia
  set K := padicValNat 2 P with hK
  have hKle : K ≤ m + Nat.log 2 n := padicValNatLeLog hmn
  have hMulDistinct_2 : (K : ℝ) ≤ m + lam := by
    have : (K : ℝ) ≤ m + Nat.log 2 n := by exact_mod_cast hKle
    linarith
  set c := max b (B + 4) with hc
  have hCBound_2 : B ≤ c := by omega
  have hc4Impl : (4 : ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
  have hcnImpl : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  set t := Real.log c - 9 / 10 with ht
  have hLogEqBy_240 : 2 * Real.log 2 ≤ Real.log c := by
    rw [← hLogEqBy_4]; exact Real.log_le_log (by norm_num) hc4Impl
  have ht0Impl : 0 ≤ t := by linarith
  have eNNRealOfReal_9 : t ≤ L - 9 / 10 := by
    have := Real.log_le_log (by linarith) hcnImpl
    linarith
  have hupImpl : Real.log (P : ℝ) ≤ K * t := by
    have := logLePadicValNat_2 t c (fun a ha => hB c hCBound_2 a ha) l
      (fun a ha => le_trans (hl a ha).2 (le_max_left _ _))
    rwa [hprodImpl] at this
  have hlowImpl : m * (L - Real.log 2) ≤ Real.log (P : ℝ) := by
    have h1 : ((n + 1 - m) ^ m : ℕ) ≤ P := Nat.pow_sub_le_descFactorial n m
    have h1Impl : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ (P : ℝ) := by exact_mod_cast h1
    have h2 : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]; push_cast
      have : (2 * m : ℝ) < n := by exact_mod_cast hMulLtN
      linarith
    have h3 : ((n : ℝ) / 2) ^ m ≤ (P : ℝ) := le_trans (pow_le_pow_left₀ (by positivity) h2 m) h1Impl
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_div hn0Impl.ne' (by norm_num)] at this
  have hE : m * (L - Real.log 2) ≤ (m + lam) * t :=
    le_trans hlowImpl (le_trans hupImpl (mul_le_mul_of_nonneg_right hMulDistinct_2 ht0Impl))
  have hF : (m + lam) * t ≤ (m + lam) * (L - 9 / 10) := mul_le_mul_of_nonneg_left eNNRealOfReal_9 (by linarith)
  have hDvdIdentity : (m : ℝ) ≤ 5 * lam * L := by
    have h1 : m * (9 / 10 - Real.log 2) ≤ lam * (L - 9 / 10) := by nlinarith
    have h2 : lam * (L - 9 / 10) ≤ lam * L := by nlinarith
    nlinarith
  have hG : L - Real.log 2 ≤ 11 / 10 * t := by
    have h1 : (m + lam) * t ≤ (11 / 10 * m) * t := mul_le_mul_of_nonneg_right (by linarith) ht0Impl
    have h2 : (m : ℝ) * (L - Real.log 2) ≤ m * (11 / 10 * t) := by nlinarith
    exact le_of_mul_le_mul_left h2 hm0
  rcases lt_or_ge b (B + 4) with hStepEqLeISup | hStepEqLeISup
  ·
    have hUnivEqBy_2 : c = B + 4 := by omega
    have hnB : ((2 * (B + 4) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (B + 4) ^ 2 ≤ n by lia)
    have := Real.log_le_log (by positivity) hnB
    push_cast at this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [hUnivEqBy_2] at hLogEqBy_240 ht
    push_cast at this hLogEqBy_240 ht
    linarith
  ·
    have hcb : c = b := by omega
    rw [hcb] at ht hLogEqBy_240
    have hb0Impl : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hdvd : b.factorial ∣ P := by
      rw [← hprodImpl]; exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
    have hvb : padicValNat 2 b.factorial ≤ K :=
      (padicValNat_dvd_iff_le hP0).1 (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).2 le_rfl).trans hdvd)
    have hlb : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by lia)
    have isIntegralAdjoin_72 : b ≤ m + 2 * Nat.log 2 n + 1 := by
      have := aLePadicValNat b
      lia
    have finiteIndexInProof_16 : (b : ℝ) ≤ m + 2 * Nat.log 2 n + 1 := by exact_mod_cast isIntegralAdjoin_72
    have hL1Impl : 1 ≤ L := by linarith
    have hAlgebraMapEqLL : lam * L ≤ 3 / 2 * L * L := mul_le_mul_of_nonneg_right hLogEqBy_87 (by linarith)
    have hLogLeL : (m : ℝ) ≤ 5 * (lam * L) := by linarith
    have hlength : L ≤ L * L := le_mul_of_one_le_right (by linarith) hL1Impl
    have hPowEqBy_22 : (b : ℝ) ≤ 12 * L ^ 2 := by rw [sq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg L
    have hsL : s ^ 2 = L := hs ▸ Real.sq_sqrt (by linarith)
    have hPowEqInvAnti_2 : 8 ≤ s := by
      by_contra hlt
      have h8Impl : s * s < 8 * 8 := mul_self_lt_mul_self hs0 (lt_of_not_ge hlt)
      rw [sq] at hsL
      linarith
    have hLogBound_53 : Real.log b ≤ Real.log 12 + 4 * Real.log s := by
      have h1 : (b : ℝ) ≤ 12 * s ^ 4 := by
        have : s ^ 4 = L ^ 2 := by rw [← hsL]; ring
        rw [this]; exact hPowEqBy_22
      have := Real.log_le_log hb0Impl h1
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hss : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hPowEqInvAnti_2 hs0
    have hMemReverseDistinct : s * s = L := by rw [← hsL, sq]
    linarith

theorem hprodInProof_2 (n m b : ℕ) (l : List ℕ) (hn : corollariesInProof_286 ≤ n) (hMulLtN : 2 * m < n)
    (hbmImpl : b + m ≤ n) (differentiableOnEqExp : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (hprodImpl : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  exact logLogPow (2 ^ 11000) (fun _ hc _ ha => logLePadicValNat hc ha) n m b l hn hMulLtN hbmImpl differentiableOnEqExp
    hl hbl hprodImpl

end Corollaries
