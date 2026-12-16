import P.BombieriLangHeights.SearchProcedures.Option

noncomputable section

namespace Arithmetic.EffectiveFormImpl

structure AbsInvData where
  val : ℝ

abbrev inlEqOne (x : ℝ) : AbsInvData := ⟨x⟩

instance : CardNatAbsCondition AbsInvData := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace lamInProof
variable {α : Type} [CardNatAbsCondition α]

theorem lamGt_13 {f : α → ℝ} (h : lamInProof f) (h' : lamInProof fun a => (f a)⁻¹) : lamInProof fun a => inlEqOne (f a) := h.evalEqZero h'

@[fun_prop] theorem lamGt_22 {f : α → AbsInvData} (h : lamInProof f) : lamInProof fun a => (f a).val :=
  h.lamInProof_14 fun _ => Nat.le_add_right _ _

theorem lamGt_9 {f : α → AbsInvData} (h : lamInProof f) : lamInProof fun a => (f a).val⁻¹ := h.lamInProof_14 fun _ => Nat.le_add_left _ _

theorem lamGt_10 {f : α → ℝ} {g : α → AbsInvData} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a / (g a).val :=
  hf.lamGtMul hg.lamGt_9

theorem lamGt_15 (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : lamInProof fun a => (f a)⁻¹ := (const (1 : ℝ)).lamInProof_28 fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem lamGt_17 (f : α → ℕ) : lamInProof fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).lamInProof_28 fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem lamGt_6 {f : α → AbsInvData} {g : α → ℝ} (hf : lamInProof f) (hg : lamInProof g) (h : ∀ a, 1 ≤ g a) :
    lamInProof fun a => inlEqOne ((f a).val / g a) :=
  lamGt_13 (hf.lamGt_22.lamGtMul (lamGt_15 g h)) (by simpa using hg.lamGt_10 hf)

theorem choose {β : Type} [CardNatAbsCondition β] {Q : α → β → Prop} {B : α → ℕ} (hB : lamInProof B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, lamInProof c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.lamInProof_14 h1, h2⟩

end lamInProof

end Arithmetic.EffectiveFormImpl
