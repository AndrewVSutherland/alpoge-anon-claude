module
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def AntiCondition (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubmoduleSystem.subalgebraEnd) : Prop := ∀ j, (P j).subInProof_3 f ≤ P (j - n)

namespace AntiCondition
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem mono (anti : Antitone P) (h : AntiCondition P m f) (hmn : m ≤ n) : AntiCondition P n f :=
  fun j => (h j).trans (anti (by omega))

theorem ackMembership : AntiCondition P 0 1 := fun j => by rw [(P j).aIdentity_4, Nat.cast_zero, sub_zero]

theorem aevalIff : AntiCondition P n 0 := fun j => (P j).botIdentity.trans_le bot_le

theorem add (hf : AntiCondition P n f) (hg : AntiCondition P n g) : AntiCondition P n (f + g) :=
  fun j => ((P j).addBound_11 f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : AntiCondition P n f) : AntiCondition P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : AntiCondition P m f) (hg : AntiCondition P n g) : AntiCondition P (m + n) (f * g) := fun j => by
  rw [(P j).mulIdentity_15, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (SubmoduleSystem.Sub.monotoneLLe f (hg j)).trans (hf (j - n))
end AntiCondition

variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {P : ℤ → M.Sub Unit}

theorem sumMembership_36 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, AntiCondition P n (G.instMulIdentityCard (f a))) :
    AntiCondition P n (G.instMulIdentityCard (∑ a ∈ s, f a)) := by
  have h0 : G.instMulIdentityCard 0 = 0 := by simpa using G.smulMulAssocMulIdentityEq 0 0
  exact Finset.sum_induction f (fun g => AntiCondition P n (G.instMulIdentityCard g))
    (fun a b ha hb => G.addIdentity_109 a b ▸ ha.add hb) (h0 ▸ AntiCondition.aevalIff) h

theorem stabEqOne (a b : ℤ) : stabInProof_2 K a b 0 = 1 :=
  funext fun i => by delta stabInProof_2; simp

theorem addIdentity_211 (n : ℕ) : stabInProof_2 K (-1) 0 (n + 1) = stabInProof_2 K (-1) (-1) n + stabInProof_2 K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta stabInProof_2
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem addEqRange_7 (n : ℕ) : stabInProof_2 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), stabInProof_2 K 1 1 a * stabInProof_2 K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta stabInProof_2
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem oneIdentityAckMembership (anti : Antitone P) (h : ∀ n, AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))) (n : ℕ) :
    AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) := by
  cases n with
  | zero => rw [stabEqOne, G.oneIdentity_22]; exact AntiCondition.ackMembership
  | succ n => rw [addIdentity_211, G.addIdentity_109]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem strongInductionOnOneIdentity (h : ∀ n, AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))) (n : ℕ) :
    AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [stabEqOne, G.oneIdentity_22]; exact AntiCondition.ackMembership
    | succ n =>
      rw [addEqRange_7, G.smulMulAssocMulIdentityEq]
      refine AntiCondition.smul _ (sumMembership_36 G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.mulIdentity_91] at this

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
