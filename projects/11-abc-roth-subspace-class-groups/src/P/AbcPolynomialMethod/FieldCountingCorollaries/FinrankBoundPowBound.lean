import Mathlib.Computability.Partrec
import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith2
import P.AbcPolynomialMethod.FieldCountingCorollaries.MalleUpperWith
import Mathlib.Order.CompletePartialOrder

section

namespace ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
open CountingFields _root_.NumberField Module

theorem primrecInProof : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computableLamIdentity {C : ℕ → ℕ} (h : Computable C) : Computable (lamIdentity_6 C) :=
  h.comp (primrecInProof.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computableTorsionBound {C : ℕ → ℕ} (h : Computable C) : Computable (torsionBoundImpl C) :=
  Primrec.nat_mul.to_comp.comp
    (primrecInProof.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (primrecInProof.comp Primrec.id (Primrec.const 2)).to_comp)

theorem finrankBound_16 (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem powBoundInProof_1718 (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem finrankBoundCountingFieldsBounds_4 {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) : AtMostFinrankCondition_4 :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := finrankBound_16 d 0 hε
  exact ⟨C g, fun m hm => CountingFieldsBounds.ArithmeticCondition_3.atMost (h g d hd m hm) subset_rfl
      (powBoundInProof_1718 _ (by exact_mod_cast hm) hg)⟩

theorem finrankBoundCountingFieldsBounds {C : ℕ → ℕ} (h : DiscriminantMultiplicityWith C) :
    AtMostFinrankCondition_6 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := finrankBound_16 d 0 hε
  exact ⟨C g, fun D hD => CountingFieldsBounds.ArithmeticCondition_3.atMost (h g d hd D hD) subset_rfl
      (powBoundInProof_1718 _ (by exact_mod_cast hD) hg)⟩

theorem finrankBoundCountingFieldsBounds_2 {C : ℕ → ℕ} (h : NearlyLinearWith C) : AtMostFinrankCondition_2 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := finrankBound_16 d 0 hε
  exact ⟨C g,
      fun X hX => CountingFieldsBounds.ArithmeticCondition_3.atMost (h g d hd X hX) subset_rfl
          (powBoundInProof_1718 _ hX (by linarith))⟩

theorem finrankBoundCountingFieldsBounds_3 {C : ℕ → ℕ} (h : MalleUpperWith C) : AtMostFinrankCondition_5 := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := finrankBound_16 d 0 hε
  exact ⟨C g, fun X hX => CountingFieldsBounds.ArithmeticCondition_3.atMost (h g d a hd ha X hX) subset_rfl
      (powBoundInProof_1718 _ hX (by linarith))⟩

theorem finrankBoundPowBound {C : ℕ → ℕ} (h : ClassGroupTorsionWith C) : NumberFieldFinrankCondition_170 :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := finrankBound_16 d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (powBoundInProof_1718 _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
