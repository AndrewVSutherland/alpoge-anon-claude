import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open Arithmetic.E.ConstantHAbcStatementCondition (mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul subgroupInProof_14 inrAevalIff_2 arithmeticInProof_15 arithmeticInProof_29 mvPolynomialSupport_3 mvPolynomialSupport_2)

private theorem powIdentity_204 (n k : ℕ) : (mvPolynomialSupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold mvPolynomialSupport
  push_cast
  ring

private theorem mulLePow_45 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(mvPolynomialSupport n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [powIdentity_204]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem powBoundInProof_432 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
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

private theorem mulBoundInProof_116 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hValueNonneg_24 : 0 ≤ γ i)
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

theorem unfoldMulNonneg : ArithmeticAllDegreesFormCondition_59 := by
  intro ι n s k τ γ g hn hnk hτ hCardLeG_3
  have hk : 1 ≤ k := by omega
  have hk0Impl : 0 < k := by omega
  have e : arithmeticInProof_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithmeticInProof_29 mvPolynomialSupport; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (mvPolynomialSupport n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold zilberPinkHeightsIdentity
    apply Nat.ceil_le.2
    rw [powIdentity_204]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, hValueNonneg_24, hγ⟩ := hCardLeG_3 i hi
    refine ⟨?_, ?_, mulBoundInProof_116 hk hnk hValueNonneg_24 hγ⟩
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
    rw [e]
    unfold traceEqMul
    linarith

end Arithmetic.AllDegreesForm.WeightedHomogenization
