module
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.LiftCondition_10
open Matrix Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

def elimLog (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem elimLogNeZero (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : elimLog n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [elimLog, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [elimLog, Option.elim]
    split_ifs <;> simp [this]

private def primesInProof_22 (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem primesIff_4 {n : ℕ} {q : Nat.Primes} : q ∈ primesInProof_22 n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def primesInProof_18 (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((primesInProof_22 n).map Function.Embedding.some)

private theorem wMemPrimes {n M : ℕ} {w : Option Nat.Primes} (h : elimLog n M w ≠ 1) :
    w ∈ primesInProof_18 n := by
  rcases w with _ | q
  · simp [primesInProof_18]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [elimLog, hq])
    simp [primesInProof_18, primesIff_4, hq]

theorem supportGtElimLog (n M : ℕ) : (Function.support fun w => elimLog n M w - 1).Finite := by
  refine (primesInProof_18 n).finite_toSet.subset fun w hw => wMemPrimes (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem oneIdentity_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  rcases w with _ | q <;> simp [elimPadicNorm]

private theorem padicNormEqPow (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem primesLeAdd_3 (n : ℕ) : (primesInProof_22 n).card ≤ n + 1 :=
  calc (primesInProof_22 n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem logBound_529 {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (elimPadicNorm (some q) (elimLog n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have hq1Impl : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have hvalImpl : Real.log (elimPadicNorm (some q) (elimLog n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [elimPadicNorm, elimLog, Option.elim, hq, ↓reduceIte, padicNormEqPow]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hpowImpl : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) hpowImpl
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [hvalImpl]
  push_cast
  linarith

theorem logBound_344 (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (elimPadicNorm w (elimLog n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have hMDivisibility_2 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (elimPadicNorm w (elimLog n M w))) ⊆ ↑(primesInProof_18 n) := by
    intro w hw
    refine wMemPrimes (M := M) fun h => hw ?_
    simp [h, oneIdentity_62]
  rw [finsum_eq_sum_of_support_subset _ hsub, primesInProof_18, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (elimPadicNorm none (elimLog n M none)) = -(2 * Real.log M) := by
    simp only [elimPadicNorm, elimLog, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((primesInProof_22 n).card : ℝ) * (-T) ≤
      ∑ q ∈ primesInProof_22 n, Real.log (elimPadicNorm (Function.Embedding.some q) (elimLog n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => logBound_529 hM (primesIff_4.1 hq)
  have hcard : ((primesInProof_22 n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast primesLeAdd_3 n) (by positivity)
  rw [hnone]
  nlinarith

private theorem mulIdentity_181 (w : Option Nat.Primes) (s t : ℚ) : elimPadicNorm w (s * t) = elimPadicNorm w s * elimPadicNorm w t := by
  rcases w with _ | q
  · simp [elimPadicNorm, abs_mul]
  · simp [elimPadicNorm, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem padicNormPadicNormPOfPrimeEq : elimPadicNorm (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [elimPadicNorm, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem oneBound_296 {t : ℚ} (h : 0 ≤ padicValRat q t) : elimPadicNorm (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [elimPadicNorm, ht]
  simp only [elimPadicNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem padicValRatIdentity_3 {t : ℚ} (ht : t ≠ 0) : elimPadicNorm (some q) t = elimPadicNorm (some q) (q : ℕ) ^ padicValRat q t := by
  rw [padicNormPadicNormPOfPrimeEq]
  simp only [elimPadicNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem padicValRatNonneg_5 {t : ℚ} (h : elimPadicNorm (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have hq0Impl : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [padicValRatIdentity_3 q (mul_ne_zero hq0Impl ht), padicNormPadicNormPOfPrimeEq, padicValRat.mul hq0Impl ht, padicValRat.self q.2.one_lt] at h
  have hq1Impl : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ hq1Impl).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem oneLeMul_11 {j : ℕ} (hj : j ≠ 0) : 1 ≤ elimPadicNorm (some q) j * (j : ℝ) := by
  have hq0Impl : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [elimPadicNorm, Option.elim]
  exact_mod_cast key

end Prime

theorem existsCoeffConditionElimLog (hP : PlaceDeterminants.NumberFieldPlaceCondition) (hB : PrimesMatrixCondition_2) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.AbsoluteValueCastCondition n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : CoeffCondition_6 w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.mvPolynomialIffEval u f)) :
    ∃ y' : κ → ℚ, CoeffCondition_6 w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.mvPolynomialIffEval v ξ + (elimLog n M w • y) ᵥ* 𝒢.mvPolynomialIffEval u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, hSumEqBy_3⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (PlaceDeterminants.surjectiveIffValuation none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ elimPadicNorm none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [elimPadicNorm, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (hSumEqBy_3 none 1 _).2 fun l => ?_⟩
      have hs : elimLog n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [elimLog]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mulIdentity_181]
      have hvalImpl : elimPadicNorm none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [elimPadicNorm]
      rw [hvalImpl, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hq0Impl : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases hqnImpl : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (PlaceDeterminants.surjectiveIffValuation (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, elimPadicNorm (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.mvPolynomialIffEval u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mulIdentity_181, padicNormPadicNormPOfPrimeEq, inv_mul_le_iff₀ hq0Impl,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using oneLeMul_11 q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (hSumEqBy_3 (some q) 1 _).2 fun l => ?_⟩
      have hs : elimLog n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [elimLog, hqnImpl, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mulIdentity_181]
      have hvalImpl : elimPadicNorm (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [elimPadicNorm, padicNormEqPow]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [hvalImpl, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : elimLog n M (some q) = 1 := by simp [elimLog, hqnImpl]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (PlaceDeterminants.surjectiveIffValuation (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : elimPadicNorm (some q) (q : ℕ) < 1 := by
      rw [padicNormPadicNormPOfPrimeEq]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (oneBound_296 q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), padicValRatIdentity_3 q (hf l), oneBound_296 q (hc l)⟩
    exact ⟨C', c, hc0, fun l => padicValRatNonneg_5 q ((hC' l).2 _ (padicValRatIdentity_3 q (hξ l)))⟩

end Arithmetic.V.SharpForm.LiftCondition_10
