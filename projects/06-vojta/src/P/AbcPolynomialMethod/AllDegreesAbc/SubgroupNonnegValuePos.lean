import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup supportSup)

namespace SupportXCeilLeTheory

theorem powIdentity_111 (n k : ℕ) : (mvPolynomialSupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolynomialSupport]

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity
  rw [Nat.ceil_le, powIdentity_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem valuePos_74 (k : ℕ) (hk : 1 ≤ k) : 0 < mvPolynomialSupport_3 k ∧ mvPolynomialSupport_3 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6Impl : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold mvPolynomialSupport_3
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem valuePos_87 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (mvPolynomialSupport n k : ℝ) ∧ 1 / (mvPolynomialSupport n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8Impl : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [powIdentity_111]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8Impl⟩

theorem castMulCastOfNatLe (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ mvPolynomialSupport_2 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [mvPolynomialSupport_2, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem valueNonneg_253 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / mvPolynomialSupport_2 k ∧ a / mvPolynomialSupport_2 k ≤ 1 / 4 := by
  have h4 := castMulCastOfNatLe k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem subgroupNonneg_2 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ subgroupInProof_14 n k ∧ subgroupInProof_14 n k ≤ 1 / 4 := by
  have := valuePos_74 k hk
  have := valuePos_87 n k hk
  exact valueNonneg_253 k hk (by linarith) (by linarith)

theorem subgroupLeMul (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have extInProof_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold subgroupInProof_14 mvPolynomialSupport_3 mvPolynomialSupport_2
    rw [powIdentity_111]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := valueNonneg_253 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [mvPolynomialSupport_2] using this.2

theorem subgroupNonneg {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ∧ (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ≤ 1 / 4 := by
  have ht := subgroupNonneg_2 n k hk
  have hκ : (zilberPinkHeightsIdentity n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast powLePowRightLeTransLe n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := subgroupLeMul n k hk hnk

theorem supportSupIdentity {ι : Type} (w : ι → ℕ) (i : ι) : supportSup w (X i : MvPolynomial ι ℤ) = w i := by
  simp [supportSup, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end SupportXCeilLeTheory

open SupportXCeilLeTheory in
theorem subgroupNonnegValuePos : MvPolynomialCondition_3 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := subgroupNonneg_2 n k hk
  have he := valuePos_74 k hk
  have hr := valuePos_87 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, powLePowRightLeTransLe n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact subgroupNonneg n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [mvPolynomialInProof_70, inlSubgroup, mvPolynomialInProof_138, supportSupIdentity] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [castMulCastOfNatLe k hk])
      · simpa [one_div] using subgroupNonneg n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / 4 + mvPolynomialSupport_3 k) (by linarith) (by linarith)
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) (by linarith) (by linarith)
  · simp [mvPolynomialInProof_70, inlSubgroup, inrInProof, mvPolynomialInProof_138, supportSupIdentity]

end Arithmetic.AllDegreesForm.WeightedHomogenization
