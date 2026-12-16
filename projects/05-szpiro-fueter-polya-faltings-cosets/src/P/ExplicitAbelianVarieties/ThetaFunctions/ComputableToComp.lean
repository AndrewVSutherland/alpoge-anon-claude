import P.ExplicitAbelianVarieties.ThetaFunctions.PullbackCategory

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.NatRecIntEquivNatTheory.NumberFieldFinrankCondition_5

open NumberField Matrix Complex

def ComputableMonotoneCondition_6 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end ExplicitBounds.NatRecIntEquivNatTheory.NumberFieldFinrankCondition_5

end

namespace ExplicitBounds.NatRecIntEquivNatTheory.NatRecNatMulTheory

open NumberField Polynomial Module IntermediateField

theorem computableGtPow_15 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := EncodablePrimcodableTheory.primrecGtPow.to_comp.comp hf hg

theorem computableGtAdd_9 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computableGtMul_7 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end ExplicitBounds.NatRecIntEquivNatTheory.NatRecNatMulTheory

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.NatRecIntEquivNatTheory.NumberFieldFinrankCondition_5

open NumberField Matrix Complex

def ComputableMonotoneCondition_5 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem ComputableMonotoneCondition_6.computableInProof_45 (h : ComputableMonotoneCondition_6 f) : ComputableMonotoneCondition_5 f := ⟨h.1, h.2.1⟩

theorem kGt_2 (k : ℕ) : ComputableMonotoneCondition_5 fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem nGt : ComputableMonotoneCondition_5 fun n => n := ⟨.id, monotone_id⟩

theorem ComputableMonotoneCondition_5.add (h : ComputableMonotoneCondition_5 f) (k : ComputableMonotoneCondition_5 g) :
    ComputableMonotoneCondition_5 fun n => f n + g n :=
    ⟨NatRecNatMulTheory.computableGtAdd_9 h.1 k.1, h.2.add k.2⟩

theorem ComputableMonotoneCondition_5.mul (h : ComputableMonotoneCondition_5 f) (k : ComputableMonotoneCondition_5 g) :
    ComputableMonotoneCondition_5 fun n => f n * g n :=
  ⟨NatRecNatMulTheory.computableGtMul_7 h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem ComputableMonotoneCondition_5.pow (h : ComputableMonotoneCondition_5 f) (k : ComputableMonotoneCondition_5 g) :
    ComputableMonotoneCondition_5 fun n => (f n + 1) ^ g n :=
  ⟨NatRecNatMulTheory.computableGtPow_15 (NatRecNatMulTheory.computableGtAdd_9 h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end ExplicitBounds.NatRecIntEquivNatTheory.NumberFieldFinrankCondition_5

end

namespace ExplicitBounds.NatRecIntEquivNatTheory.NumberFieldFinrankCondition_5

open NumberField Matrix Complex

theorem existsRecMonotone_2 {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, ComputableMonotoneCondition_6 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end ExplicitBounds.NatRecIntEquivNatTheory.NumberFieldFinrankCondition_5
