module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

structure toAffinePoint_2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem subIff_6 : ∀ᶠ s : Sc in subIff_2, toAffinePoint_2 s := by
  filter_upwards [evalEqDep 100, aevalIdentity_9 100 2, lamBound 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace toAffinePoint_2
variable {s : Sc} (h : toAffinePoint_2 s)
include h
theorem valuePos_5 : 0 < s.t := by linarith [h.t]
theorem mulLePow_10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem factorialBound : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem logBound_2 : 1 ≤ s.lam := by linarith [h.factorialBound]
theorem lamStrictBound : 0 < s.lam := by linarith [h.factorialBound]
theorem valuePos_4 (a : ℕ) : 0 < s.erImpl a := pow_pos (inv_pos.2 h.valuePos_5) a
theorem valuePos_21 (c : ℕ) : 0 < s.tiImpl c := pow_pos (inv_pos.2 h.lamStrictBound) c
theorem powLePowOfLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.erImpl b ≤ s.erImpl a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.valuePos_5.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem powLePowOfLeOneInvPosLe_2 {a b : ℕ} (hab : a ≤ b) : s.tiImpl b ≤ s.tiImpl a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.lamStrictBound.le) (inv_le_one_of_one_le₀ h.logBound_2) hab
theorem oneBound_14 (c : ℕ) : s.tiImpl c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.lamStrictBound.le) (inv_le_one_of_one_le₀ h.logBound_2)
theorem lamEqOne : s.lam * s.tiImpl 1 = 1 := by
  rw [Sc.tiImpl, pow_one, mul_inv_cancel₀ h.lamStrictBound.ne']
theorem powIdentity_20 (r a : ℕ) : s.t ^ r * s.erImpl (a + r) = s.erImpl a := by
  rw [Sc.erImpl, Sc.erImpl, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valuePos_5.ne', one_pow,
    mul_one]
theorem addBound_26 (a : ℕ) : 100 * s.erImpl (a + 1) ≤ s.erImpl a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.valuePos_5]; exact h.t
  rw [Sc.erImpl, Sc.erImpl, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.valuePos_5) a]
theorem mulBoundInProof_8 {a b : ℕ} (hab : a < b) : 100 * s.erImpl b ≤ s.erImpl a :=
  (mul_le_mul_of_nonneg_left (h.powLePowOfLeOneInvPosLe hab) (by norm_num)).trans (h.addBound_26 a)
theorem mulLeOne_2 {a : ℕ} (ha : 0 < a) : 100 * s.erImpl a ≤ 1 := by
  simpa [Sc.erImpl] using h.mulBoundInProof_8 ha
theorem derivIdealSheafIterate_pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBound_2 hab
theorem lamBound_7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.derivIdealSheafIterate_pow_le hab; rw [pow_succ'] at this; nlinarith [h.factorialBound, pow_pos h.lamStrictBound a]
theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBound_2
theorem lamBound_8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBound_7 ha, h.lamBound_7 hb, pow_pos h.lamStrictBound m]
theorem lamBound_10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBound]
theorem powBoundInProof_52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBound_2.trans h.J) (by norm_num)
theorem powBoundInProof_72 : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.logBound_2.trans h.J) two_ne_zero, sq_nonneg s.J]

end toAffinePoint_2

theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, 1 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [cBound 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ k ≤ m,
    400 * Real.log (s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow_2 n h, oneBound_58 n h, evalEqDep (800 + 400 * m * ((n + 4) * C₀ + 21)), evalEqDep 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := by exact_mod_cast hb
  have heightLeFinrank : ((s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.algebraMapIdentity n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) heightLeFinrank
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.logSubIff] at hm
  nlinarith

theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : submoduleInProof_12 C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : EvalGtNcardCondition ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcardCondition ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem coordInProof_3 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : IsUniformLocal (coordVar q l) :=
  ExportDependsOnTheory.injInjective (coordInProof hq l)
    ((ExportDependsOnTheory.cardEqQ hq l).trans (ZMod.card q).symm)
theorem locInProof_13 {q : ℕ} {X : MixedSampleSpace → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
theorem qBound {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem indepEquiv {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X)
    (hi : Indep X V) : IsUniformLocal (mvPolynomialPolynomial_2 X V) :=
  (hi.mvPolynomialDvdAeval hX fun v => Equiv.addRight (v : ZMod q)).1
theorem eIdentity {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := by
  rw [← ExportDependsOnTheory.locIdentity_4, inv_mul_cancel]; rfl
theorem zIdentity_4 {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g (moveVar g⁻¹ Z) = Z := by
  rw [← ExportDependsOnTheory.locIdentity_4, mul_inv_cancel]; rfl
theorem mDistinct (q : ℕ) (m : MixedAlphabetIndex) : ∃ l, m ≠ coordIndex q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem existsValuationCondition {Y : Type*} {St : ℕ → Y → Prop} {ValuationCondition : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValuationCondition y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ ValuationCondition y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, hOneStrictBound_7⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
