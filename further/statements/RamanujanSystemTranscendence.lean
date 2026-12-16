import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Transcendence for solutions of Ramanujan's system: over a differential field whose constants form an
algebraically closed field `C` of characteristic 0, for finitely many solutions `(t i, P i, Q i, R i)` of Ramanujan's
system with `D (t i) ≠ 0` and `Q i ^ 3 ≠ R i ^ 2`, `trdeg_C (t) + trdeg_C (j(t)) ≥ #ι + 1`, unless two distinct indices
have both their `t`-pair and their `j`-pair algebraically dependent over `C`.
Proved in the source as `UnlikelyIntersections.ArithmeticCondition_6.ramanujanTrdegSum` (project 01). -/

namespace RamanujanSystemTranscendence

noncomputable section

def setTrdeg (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def jInvariant {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def RamanujanTrdegSum : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ setTrdeg C (Set.range t) + setTrdeg C (Set.range (jInvariant Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ setTrdeg C {t i, t k} ≤ 1 ∧ setTrdeg C {jInvariant Q R i, jInvariant Q R k} ≤ 1

def Statement : Prop := RamanujanTrdegSum

end

end RamanujanSystemTranscendence
