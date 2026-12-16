module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.AevalIdentityNonneg

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

theorem pairIdentityEqAevalIdentity_3 (γ e : ℝ) (N : ℕ) : pairIdentity_3 γ e (N + 1) = aevalIdentity_4 γ e (pairIdentity_3 γ e N) :=
  Function.iterate_succ_apply' (aevalIdentity_4 γ e) N 0

theorem pairIdentityEqZero_9 (γ e : ℝ) : pairIdentity_3 γ e 0 = 0 := rfl

theorem pairIdentityNonneg_2 (γ e : ℝ) (N : ℕ) : 0 ≤ pairIdentity_3 γ e N := by
  cases N with
  | zero => rw [pairIdentityEqZero_9]
  | succ N => rw [pairIdentityEqAevalIdentity_3]; exact valueNonneg_50 _ _ _

theorem monotoneGtPairIdentity (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => pairIdentity_3 γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [pairIdentityEqZero_9, pairIdentityEqZero_9]
  | succ N ih => rw [pairIdentityEqAevalIdentity_3, pairIdentityEqAevalIdentity_3]; exact aevalIdentityBound_4 h ih

theorem pairIdentityEqZero_3 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : pairIdentity_3 γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pairIdentityEqAevalIdentity_3, ih]
    funext i
    simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3, prevImpl_2, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem pairIdentityIdentity_3 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : pairIdentity_3 (τ * γ) (τ * e) N = τ • pairIdentity_3 γ e N := by
  induction N with
  | zero => rw [pairIdentityEqZero_9, pairIdentityEqZero_9, smul_zero]
  | succ N ih => rw [pairIdentityEqAevalIdentity_3, pairIdentityEqAevalIdentity_3, ih, sumGtIsomorphicEq hτ]

theorem pairIdentityNonneg_5 (γ e : ℝ) (N i : ℕ) :
    0 ≤ pairIdentity_3 γ e N i - pairIdentity_3 γ e N (i + 1) ∧ pairIdentity_3 γ e N i - pairIdentity_3 γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [pairIdentityEqZero_9]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [pairIdentityEqAevalIdentity_3]; exact aevalIdentityNonneg_4 ih i

theorem antitonePairIdentity_2 (γ e : ℝ) (N : ℕ) : Antitone (pairIdentity_3 γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(pairIdentityNonneg_5 γ e N i).1]

theorem continuousGtPairIdentity (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => pairIdentity_3 γ e N i := by
  induction N generalizing i with
  | zero => simp only [pairIdentityEqZero_9, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [pairIdentityEqAevalIdentity_3, aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3, prevImpl_2]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end ZeroFreeHalfPlane.DepTauCardDepData
