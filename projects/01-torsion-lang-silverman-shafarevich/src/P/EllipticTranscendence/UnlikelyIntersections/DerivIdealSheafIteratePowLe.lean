import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ContainsSpecialLinear

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds

theorem addIdentity_19 (a b x : ℕ) : iteratedTower a (iteratedTower b x) = iteratedTower (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [addEqPow, ih, show a + 1 + b = (a + b) + 1 by omega, addEqPow]

theorem addBound_253 (k x : ℕ) : iteratedTower k x ≤ iteratedTower (k + 1) x := by
  rw [addEqPow]; exact Nat.lt_two_pow_self.le

theorem monotoneNatOfLeSuccAddBoundLe {a b : ℕ} (h : a ≤ b) (x : ℕ) : iteratedTower a x ≤ iteratedTower b x :=
  monotone_nat_of_le_succ (f := fun k => iteratedTower k x) (fun k => addBound_253 k x) h

theorem xBound (k x : ℕ) : x ≤ iteratedTower k x := monotoneNatOfLeSuccAddBoundLe (Nat.zero_le k) x

theorem succPowLePowRightLe (k : ℕ) {x y : ℕ} (h : x ≤ y) : iteratedTower k x ≤ iteratedTower k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [addEqPow, addEqPow]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem ContainsSpecialLinearImpl.mono {M M' : ℕ} (h : ContainsSpecialLinearImpl M) (h' : M ≤ M') : ContainsSpecialLinearImpl M' := le_trans h h'

theorem ContainsSpecialLinearImpl.mapDomainEqDegree {M : ℕ} (h : ContainsSpecialLinearImpl M) (k : ℕ) : ContainsSpecialLinearImpl (iteratedTower k M) := h.mono (xBound k M)

theorem ContainsSpecialLinearImpl.isNonarchimedeanIff {M : ℕ} (h : ContainsSpecialLinearImpl M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem ContainsSpecialLinearImpl.derivIdealSheafIterate_pow_le {M : ℕ} (h : ContainsSpecialLinearImpl M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have hExp_8 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q hExp_8)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : ContainsSpecialLinearImpl M) (hc : c ≤ 1000) (ha : a ≤ iteratedTower k M ^ c) : a ≤ iteratedTower (k + 1) M :=
  le_trans ha (by rw [addEqPow]; exact (h.mapDomainEqDegree k).derivIdealSheafIterate_pow_le hc)

theorem powLeAdd_3 {M k c a b : ℕ} (h : ContainsSpecialLinearImpl M) (hc : c ≤ 999) (ha : a ≤ iteratedTower (k + 1) M)
    (hb : b ≤ iteratedTower k M ^ c) : a ^ b ≤ iteratedTower (k + 2) M := by
  rw [addEqPow] at ha
  calc a ^ b ≤ (2 ^ iteratedTower k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (iteratedTower k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ iteratedTower (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = iteratedTower (k + 2) M := (addEqPow _ _).symm

theorem minIdentity (M : ℕ) : T 0 M = M := rfl
theorem addIdentity_647 (a b M : ℕ) : T a (iteratedTower b M) = T (a + b) M := by unfold T; rw [addIdentity_19]
theorem addEqMax (k M : ℕ) : T (k + 1) M = 2 ^ iteratedTower k M := by unfold T; rw [addEqPow]; push_cast; rfl
theorem mulLeSubring_3 {M : ℕ} (h : ContainsSpecialLinearImpl M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.mapDomainEqDegree k).isNonarchimedeanIff
theorem unfoldContainsSpecialLinearLe_2 {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast monotoneNatOfLeSuccAddBoundLe h M
theorem unfoldContainsSpecialLinearLe (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast succPowLePowRightLe k h
theorem powLeAdd_38 {M k c : ℕ} (h : ContainsSpecialLinearImpl M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem expLeAdd_5 {M k c : ℕ} {x : ℝ} (h : ContainsSpecialLinearImpl M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ iteratedTower (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.mapDomainEqDegree (k + 1))
  have h1 : 3 ^ (iteratedTower k M ^ c) ≤ iteratedTower (k + 2) M := powLeAdd_3 h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (iteratedTower k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (iteratedTower k M ^ c) := h2
    _ ≤ 3 ^ (iteratedTower k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end ModularRelationBounds
