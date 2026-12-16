module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem measureRealMonoMeasureNeTopLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun ω hω => h ω hω

theorem addBound_33 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem addIdentity_252 {A B : MixedSampleSpace → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    eventProbability (fun ω => A ω ∨ B ω) = eventProbability A + eventProbability B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurableSetInProof_2 hB)

theorem univEqRange {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v hvImpl
    simp only [Finset.mem_filter, Finset.mem_range] at hvImpl
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt hvImpl.1, hvImpl.2], ZMod.val_cast_of_lt hvImpl.1⟩

theorem rangeIdentity_24 {r : ℕ} [NeZero r] {X : MixedSampleSpace → ZMod r} (hX : IsUniformLocal X) (P : ℕ → Prop) [DecidablePred P] :
    eventProbability (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [filterIdentityUnivGt hX (fun x => P x.val), ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
  congr 2
  convert univEqRange (r := r) P using 2
  ext x
  simp

theorem rangeIdentityRangeLt {r t : ℕ} [NeZero r] {X : MixedSampleSpace → ZMod r} (hX : IsUniformLocal X) (ht : t ≤ r) :
    eventProbability (fun ω => (X ω).val < t) = t / r := by
  rw [rangeIdentity_24 hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem subIdentity_28 {r t : ℕ} [NeZero r] {X : MixedSampleSpace → ZMod r} (hX : IsUniformLocal X) (ht : t ≤ r) :
    eventProbability (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [rangeIdentity_24 hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem rangeEqU {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v hvImpl
      simp only [Finset.mem_filter, Finset.mem_range] at hvImpl
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul hvImpl.1), ?_⟩
      rw [← hvImpl.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem divLeDivIffLe {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory
