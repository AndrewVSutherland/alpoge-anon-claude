import P.SiegelModularVarieties.ThetaSeriesAnalysis.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g M : ℕ} {w w' : submoduleInProof_9 g → ℝ} {f f' : submoduleInProof_9 g → ℂ} {n n' a b c : ℤ} {F F' : submoduleInProof_9 g → Pt g} {v : submoduleInProof_9 g}

namespace AlgebraicNumbersCondition

theorem addLeNonnegative_2 (g : ℕ) : 2 * g + 16 ≤ nonnegativeInProof g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem nonnegativeBound_4 (g : ℕ) : (2 : ℝ) * g ≤ nonnegativeInProof g ∧ (16 : ℝ) ≤ nonnegativeInProof g := by
  have := addLeNonnegative_2 g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem mulMemOfReal (h : submoduleInProof_23 g M) : iteratedTower 2 (g + 8) ≤ M / 2 ∧ nonnegativeInProof g ^ 16 ≤ M / 2 := by
  have a : iteratedTower 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (iteratedTower 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [nonnegativeInProof, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem symEqTop (v : submoduleInProof_9 g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def submoduleInProof_100 : submoduleInProof_9 g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem matrixPos_8 (hvImpl : v ∈ mvPowerSeries g) (i : Fin g) : 0 < matrixInProof_43 v i i ∧ 1 ≤ (nonnegativeInProof g : ℝ) ^ (2 : ℤ) * matrixInProof_43 v i i ^ 2 := by
  have h := hvImpl.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(nonnegativeBound_4 g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end AlgebraicNumbersCondition
end SiegelOptimalBounds.P
