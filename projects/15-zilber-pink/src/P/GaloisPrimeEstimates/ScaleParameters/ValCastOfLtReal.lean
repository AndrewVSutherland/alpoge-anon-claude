module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {m : ℕ} [NeZero m]

theorem ZModCondition_2.mono {τ τ' : ℝ} {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V) (hτ : τ ≤ τ') : ZModCondition_2 τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem ZModCondition_2.valuationIdentity_2 {τ : ℝ} {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V) : IsUniformLocal E :=
  h.1

theorem ZModCondition_2.integralBoundEqZero {τ τ' : ℝ} {E E' : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V) (h' : ZModCondition_2 τ' E' V) :
    eventProbability (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ submoduleInProof_2 m V ω} ∪ {ω | E' ω ≠ submoduleInProof_2 m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc eventProbability (fun ω => E ω ≠ E' ω) = productUniformMeasure.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ productUniformMeasure.real ({ω | E ω ≠ submoduleInProof_2 m V ω} ∪ {ω | E' ω ≠ submoduleInProof_2 m V ω}) := measureReal_mono hsub
    _ ≤ productUniformMeasure.real {ω | E ω ≠ submoduleInProof_2 m V ω} + productUniformMeasure.real {ω | E' ω ≠ submoduleInProof_2 m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem zModLePow {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    ∃ E : MixedSampleSpace → ZMod m, ZModCondition_2 ((m : ℝ) / q) E (lieLeNorm X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, hZImpl, setoidInProof_19⟩ := isRatLeSqrt (ZMod m) hX.1
  have hXZ : Indep X Z := setoidInProof_19.symm
  set k := q / m with hk
  have injRingHom : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : MixedSampleSpace → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have hcardB : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have hcountImpl : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 injRingHom
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have hMulIdentity_37 : eventProbability (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [filterIdentityUnivGt hX B, ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
    congr 2
    convert hcardB
  have hZModIdentity_18 : ∀ c : ZMod m, eventProbability (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [filterIdentityUnivGt hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
    congr 2
    convert hcountImpl c
  have hloc : Loc E := (hX.1.evalEqZero hZImpl.1).rootSharpMordellConjecture fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      measurableSetInProof_2 (hX.1.rootSharpMordellConjecture (dependsOnGt X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := mulIdentity_56 hXZ B (fun z => z = c)
    have hZc := hZImpl.2 c
    calc eventProbability (fun ω => E ω = c) = productUniformMeasure.real {ω | E ω = c} := rfl
      _ = productUniformMeasure.real {ω | B (X ω) ∧ Z ω = c} + productUniformMeasure.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = eventProbability (fun ω => B (X ω)) * eventProbability (fun ω => Z ω = c) +
          eventProbability (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [hMulIdentity_37, hZc, hZModIdentity_18 c, ZMod.card, Nat.cast_sub injRingHom, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', submoduleInProof_2, lieLeNorm, Int.cast_natCast]
    calc eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) = productUniformMeasure.real {ω | E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω} := rfl
      _ ≤ productUniformMeasure.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := hMulIdentity_37
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end ZeroFreeHalfPlane
