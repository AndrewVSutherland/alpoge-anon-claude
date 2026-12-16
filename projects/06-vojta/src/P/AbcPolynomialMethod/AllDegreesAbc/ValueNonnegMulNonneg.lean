import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem valueNonneg_329 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJImpl : 0 < J)
    (h : ConstantTuple.EvalPairwiseCondition s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ intLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem powNonneg_17 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJImpl : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : ConstantTuple.EvalPairwiseCondition s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, hValueNonneg_24, hγ⟩ := h.2.2 j hj
  refine ⟨hValueNonneg_24, ?_⟩
  have htermImpl : ∀ f, (g j f : ℝ) * (intLogHeight (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ intLogHeight (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : intLogHeight (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ hJImpl]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 hJImpl.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (intLogHeight (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => htermImpl f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have hk1Impl : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem powIdentity_204 (n k : ℕ) : (mvPolynomialSupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold mvPolynomialSupport
  push_cast
  ring

theorem mulLePow_45 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(mvPolynomialSupport n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [powIdentity_204]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem powBoundInProof_432 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : arithmeticInProof_15 n k γ i ≤ 3 * k ^ 5 := by
  have hc := mulLePow_45 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold arithmeticInProof_15
  linarith

theorem mulBoundInProof_116 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hValueNonneg_24 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : subgroupInProof_14 n k * (arithmeticInProof_15 n k γ i : ℝ) ≤ inrAevalIff_2 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hR0Impl : (0 : ℝ) < (mvPolynomialSupport n k : ℝ) := by rw [powIdentity_204]; positivity
  have hr0 : (0 : ℝ) ≤ (mvPolynomialSupport n k : ℝ) * γ i := mul_nonneg hR0Impl.le hValueNonneg_24
  have hD1 : (arithmeticInProof_15 n k γ i : ℝ) ≤ (mvPolynomialSupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold arithmeticInProof_15
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hD2Impl : (arithmeticInProof_15 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast powBoundInProof_432 hk hn hγ
  have hA : 1 / (mvPolynomialSupport n k : ℝ) * (arithmeticInProof_15 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (mvPolynomialSupport n k : ℝ) * (arithmeticInProof_15 n k γ i : ℝ)
        ≤ 1 / (mvPolynomialSupport n k : ℝ) * ((mvPolynomialSupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [powIdentity_204]
          field_simp
  have hB : mvPolynomialSupport_3 k * (arithmeticInProof_15 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ mvPolynomialSupport_3 k := by unfold mvPolynomialSupport_3; positivity
    calc mvPolynomialSupport_3 k * (arithmeticInProof_15 n k γ i : ℝ) ≤ mvPolynomialSupport_3 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hD2Impl hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold mvPolynomialSupport_3
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) * (arithmeticInProof_15 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (mvPolynomialSupport_2 k : ℝ) := by unfold mvPolynomialSupport_2; push_cast; positivity
  unfold subgroupInProof_14 inrAevalIff_2
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (mvPolynomialSupport_2 k : ℝ) - (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) * (arithmeticInProof_15 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) * (arithmeticInProof_15 n k γ i : ℝ)) / (mvPolynomialSupport_2 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem valueNonnegMulNonneg : CardMvPolynomialCondition_19 := by
  intro ι κ φ _ _ _ n s k hφ hn hnk AevalIdentitySubmoduleSystem J z ρ u g τ γ hJImpl h
  have hk : 1 ≤ k := by omega
  have hk0Impl : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := valueNonneg_329 hJImpl h l
    have hr0 : (0 : ℝ) ≤ (mvPolynomialSupport n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold zilberPinkHeightsIdentity
    apply Nat.ceil_le.2
    rw [powIdentity_204]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨hValueNonneg_24, hγ⟩ := powNonneg_17 hJImpl hφ h hi
    refine ⟨hValueNonneg_24, hγ, ?_, ?_, mulBoundInProof_116 hk hnk hValueNonneg_24 hγ⟩
    · unfold arithmeticInProof_15
      push_cast
      linarith [Nat.le_ceil ((mvPolynomialSupport n k : ℝ) * γ i)]
    · have hc := mulLePow_45 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hk0Impl (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hk0Impl (by norm_num)
      have e : arithmeticInProof_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithmeticInProof_29 mvPolynomialSupport; ring
      rw [e]
      unfold arithmeticInProof_15
      linarith
  · have b1Impl : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have b2Impl : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk0Impl (by norm_num)
    have b3Impl : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hk0Impl (by norm_num)
    have e : arithmeticInProof_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithmeticInProof_29 mvPolynomialSupport; ring
    rw [e]
    unfold traceEqMul
    linarith

end Arithmetic.E.ConstantHAbcStatementCondition
