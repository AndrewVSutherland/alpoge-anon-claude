module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RevInjImageUnivOfSurjectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun o ho => h o ho)

theorem addBound_10 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem sumBound_4 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  unfold eventProbability
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem cardBound_134 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ContinuousDifferentiableCondition.degreeOfEqMinpoly P ≤ (s.card : ℝ) / n := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem subLeAdd_27 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {D : ℝ} (hD : 0 ≤ D) :
    eventProbability (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have hComputableGt : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have hDrestrict : D ≤ c := Nat.le_ceil D
  rw [ExportDependsOnTheory.filterIdentityUnivGt hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (cardBound_134 (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le hDrestrict))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def univFilter_64 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : AffineHeightSubfieldCondition (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem univFilterHb {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : UnivFilterCondition_2 K Q) {b : ℤ} (hb : |b| ≤ 2) (X : AffineHeightSubfieldCondition (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((univFilter_64 b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((univFilter_64 b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold univFilter_64
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hvImpl : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((univFilter_64 b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem univFilterZMod_2 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : AffineHeightSubfieldCondition (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    existsEquivPerm b X (k, i) = ((((X (k, i)).val : ℤ) + univFilter_64 b X k i : ℤ) : ZMod (Q i)) := by
  simp only [existsEquivPerm, univFilter_64]
  push_cast
  simp

theorem univFilterZMod {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : AffineHeightSubfieldCondition (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + univFilter_64 b X k i)
    (h1 : ((X (k, i)).val : ℤ) + univFilter_64 b X k i < Q i) :
    ((existsEquivPerm b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + univFilter_64 b X k i := by
  rw [univFilterZMod_2, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem univFilterPosOfNeZero {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : UnivFilterCondition_2 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q} (hB : IsUniformLocal B) (k : Fin κ)
    (i : Fin (m + 1)) :
    eventProbability (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + univFilter_64 b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + univFilter_64 b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : IsUniformLocal fun o => B o (k, i) := (iffCardSubmoduleIndep.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ eventProbability (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine unfoldMeasureRealMonoLe_2 fun o ho => ?_
        have hs := univFilterHb hK.le hF hb (B o) k i
        have hs' : |((univFilter_64 b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((univFilter_64 b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((univFilter_64 b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := subLeAdd_27 hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem neZeroMatrix {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : UnivFilterCondition_2 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q} (hB : IsUniformLocal B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : matrixInProof_2 κ m → MixedSampleSpace → ZMod M} (hE : SubmoduleCondition_2 τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    eventProbability (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
             submoduleInProof_2 M (lieLeNorm fun o => existsEquivPerm b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ eventProbability (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ submoduleInProof_2 M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + univFilter_64 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + univFilter_64 b (B o) k i < Q i)) := by
        refine unfoldMeasureRealMonoLe_2 fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [submoduleInProof_2] at hl
        simp only [submoduleInProof_2, lieLeNorm]
        rw [univFilterZMod b (B o) k i h0 h1, univFilterZMod_2 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [univFilter_64]
        push_cast
        simp [hl]
    _ ≤ eventProbability (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ submoduleInProof_2 M (fun o => ((B o (k, l)).val : ℤ)) o) +
        eventProbability (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + univFilter_64 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + univFilter_64 b (B o) k i < Q i)) := addBound_10 _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (sumBound_4 _).trans ?_
          calc ∑ l : Fin (m + 1), eventProbability (fun o => E (k, l) o ≠ submoduleInProof_2 M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact univFilterPosOfNeZero hK hF hb hB k i

end ArtinLSeries.RevInjImageUnivOfSurjectiveTheory
