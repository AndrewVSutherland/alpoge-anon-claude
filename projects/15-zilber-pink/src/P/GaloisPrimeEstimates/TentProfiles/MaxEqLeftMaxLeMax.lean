module
public import P.GaloisPrimeEstimates.TentProfiles.PairIdentityMax

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

namespace AddOneNeZeroIterateZeroTheory

def maxInProof_81 (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem valueNonneg_50 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ aevalIdentity_4 γ e om i := by
  have h₁ := le_max_right ((prevImpl_2 γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  linarith

theorem aevalIdentityBound_4 {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om vMembership_5 : ℕ → ℝ} (h : ∀ j, om j ≤ vMembership_5 j) (i : ℕ) :
    aevalIdentity_4 γ e om i ≤ aevalIdentity_4 γ' e vMembership_5 i := by
  have hp : prevImpl_2 γ om i ≤ prevImpl_2 γ' vMembership_5 i := by
    unfold prevImpl_2
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : toNNRealInProof_2 γ e om i ≤ toNNRealInProof_2 γ' e vMembership_5 i := by
    unfold toNNRealInProof_2
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : toNNRealInProof_3 e om i ≤ toNNRealInProof_3 e vMembership_5 i := by
    unfold toNNRealInProof_3
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [aevalIdentity_4]
  linarith

theorem prevEqMax_2 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    prevImpl_2 (2 * e * (2 * B - 1)) (maxInProof_81 e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [prevImpl_2, ↓reduceIte, maxInProof_81, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [prevImpl_2, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, maxInProof_81, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem aevalIdentityEqMax {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    aevalIdentity_4 (2 * e * (2 * B - 1)) e (maxInProof_81 e B) i = maxInProof_81 e B i := by
  have hp := prevEqMax_2 he hB i
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  rw [hp]
  simp only [maxInProof_81, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have hClosedBallMembership : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have hY0Impl : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left hClosedBallMembership, max_eq_left hY0Impl]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem maxNonneg_13 {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ maxInProof_81 e B i := by
  unfold maxInProof_81
  positivity

theorem pairIdentityNonneg_3 {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ pairIdentity_3 γ e N i ∧ pairIdentity_3 γ e N i ≤ maxInProof_81 e B i := by
  induction N with
  | zero => intro i; simp only [pairIdentity_3, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, maxNonneg_13 he B i⟩
  | succ N ih =>
    intro i
    have hrunImpl : pairIdentity_3 γ e (N + 1) = aevalIdentity_4 γ e (pairIdentity_3 γ e N) := by
      simp only [pairIdentity_3]
      exact Function.iterate_succ_apply' _ _ _
    rw [hrunImpl]
    refine ⟨valueNonneg_50 _ _ _ _, ?_⟩
    calc aevalIdentity_4 γ e (pairIdentity_3 γ e N) i ≤ aevalIdentity_4 (2 * e * (2 * B - 1)) e (maxInProof_81 e B) i :=
          aevalIdentityBound_4 hγ (fun j => (ih j).2) i
      _ = maxInProof_81 e B i := aevalIdentityEqMax he hB i

end AddOneNeZeroIterateZeroTheory

theorem pairIdentityEqZero {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    pairIdentity_3 γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := AddOneNeZeroIterateZeroTheory.pairIdentityNonneg_3 he hB hγ' N i
  have hz : AddOneNeZeroIterateZeroTheory.maxInProof_81 (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [AddOneNeZeroIterateZeroTheory.maxInProof_81]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory
