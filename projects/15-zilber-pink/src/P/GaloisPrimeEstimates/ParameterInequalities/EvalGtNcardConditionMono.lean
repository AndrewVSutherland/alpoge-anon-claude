module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisReductionEstimates.PrimeDigitCones.Mono
public import P.BoxTileEstimates.ModulusFrames.XLeRange

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace TotalDegreeRegularCondition
variable (ω : TotalDegreeRegularCondition)

theorem sumEqOne {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  exact RevertTautoTheory.sumEqOne ω h

theorem EvalGtNcardCondition.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.EvalGtNcardCondition ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.EvalGtNcardCondition ε' Q' := by
  exact RevertTautoTheory.EvalGtNcardCondition.mono ω h hε hQ

theorem arithmeticInProof_4 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.EvalGtNcardCondition 0 Q := by
  exact RevertTautoTheory.arithmeticInProof_4 ω h

theorem EvalGtNcardCondition.depGt {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.EvalGtNcardCondition ε Q) (h' : ω.EvalGtNcardCondition ε' Q') :
    ω.EvalGtNcardCondition (ε + ε') fun P => Q P ∧ Q' P := by
  exact RevertTautoTheory.EvalGtNcardCondition.depGt ω h h'

theorem inductionOnEmptyMem {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.EvalGtNcardCondition (ε i) (Q i)) : ω.EvalGtNcardCondition (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  exact RevertTautoTheory.inductionOnEmptyMem ω s ε Q h

theorem mulGt (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.EvalGtNcardCondition (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  unfold EvalGtNcardCondition
  have hMulEqLtOfLtOfLe : 0 < K * ω.Λ := mul_pos hK ω.hValuePos_5
  have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (Finset.sum_le_sum (g := fun P => f P * Real.log P / (K * ω.Λ)) fun P hP => ?_) ?_
  · rw [Finset.mem_filter] at hP
    have hfK : K ≤ f P := not_lt.mp hP.2
    calc ω.w P ≤ Real.log P / ω.Λ := ω.addLeCard_3 P hP.1
      _ = K * Real.log P / (K * ω.Λ) := by field_simp
      _ ≤ f P * Real.log P / (K * ω.Λ) := by gcongr
  · rw [← Finset.sum_div]
    gcongr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hB
    intro P _ _
    exact mul_nonneg (hf P) (differentiableOnEqExp P)

theorem EvalGtNcardCondition.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.EvalGtNcardCondition ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra hNeInProof
  push_neg at hNeInProof
  unfold EvalGtNcardCondition at h
  rw [Finset.filter_true_of_mem (fun P hP => hNeInProof P hP), ω.expLeAdd] at h
  linarith

theorem EvalGtNcardCondition.sumBound_12 {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.EvalGtNcardCondition ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra hNeInProof
  push_neg at hNeInProof
  unfold EvalGtNcardCondition at h
  have hsplit := Finset.sum_filter_add_sum_filter_not ω.S Q ω.w
  rw [ω.expLeAdd] at hsplit
  have hUnivGtGood : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε := by convert h
  have hgood : 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P := by linarith
  have hAddIdentity_27 : 0 < 1 - ε := by linarith
  have hsub : ∑ P ∈ ω.S.filter Q, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (ω.nonneg P) (hg P)
  rcases lt_or_ge B 0 with hB0 | hB0
  · have : 0 ≤ ∑ P ∈ ω.S, ω.w P * g P := Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)
    linarith
  · obtain ⟨P₀, hP₀, hw₀⟩ : ∃ P ∈ ω.S.filter Q, 0 < ω.w P := by
      by_contra hallImpl
      push_neg at hallImpl
      have : ∑ P ∈ ω.S.filter Q, ω.w P ≤ 0 := Finset.sum_nonpos hallImpl
      linarith
    have hlt : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
      apply Finset.sum_lt_sum
      · intro P hP
        rw [Finset.mem_filter] at hP
        exact mul_le_mul_of_nonneg_left (hNeInProof P hP.1 hP.2).le (ω.nonneg P)
      · refine ⟨P₀, hP₀, ?_⟩
        rw [Finset.mem_filter] at hP₀
        exact mul_lt_mul_of_pos_left (hNeInProof P₀ hP₀.1 hP₀.2) hw₀
    have hc : B ≤ ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) := by
      rw [← Finset.sum_mul]
      calc B = (1 - ε) * (B / (1 - ε)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hgood (div_nonneg hB0 hAddIdentity_27.le)
    linarith

theorem sumLeB_3 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  exact RevertTautoTheory.sumLeB_3 ω h

end TotalDegreeRegularCondition

theorem mulIff_8 {x : ℝ} (hx : 10 ^ 6 ≤ x) : ∃ ω : TotalDegreeRegularCondition,
    ω.S = primesInProof_8 x (4 * x) ∧ ω.Λ = ∑ P ∈ primesInProof_8 x (4 * x), Real.log P ∧ x ≤ ω.Λ ∧
    (∀ P ∈ ω.S, ω.w P = Real.log P / ω.Λ) ∧ ω.LowStepFtopData x (4 * x) ∧
    ∀ (ε : ℝ) (Q : Nat.Primes → Prop), ω.EvalGtNcardCondition ε Q ↔ PrimesCardCondition_2 x (4 * x) ε Q := by
  classical
  set Λ₀ := ∑ P ∈ primesInProof_8 x (4 * x), Real.log P with hRestrictScalarsEqBy
  have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hmem : ∀ P : Nat.Primes, P ∈ primesInProof_8 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primesInProof_10 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primesInProof_10 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : Λ₀ = ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
      Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  have hENNRealGt : x ≤ Λ₀ := by
    rw [heq]
    exact ZeroFreeHalfPlane.ThetaGeThetaLeLog4MulXTheory.xLeRange hx
  have hLtOfLtOfLeIdentity_4 : 0 < Λ₀ := by linarith
  refine ⟨⟨primesInProof_8 x (4 * x), fun P => if P ∈ primesInProof_8 x (4 * x) then Real.log P / Λ₀ else 0, Λ₀, hLtOfLtOfLeIdentity_4,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, hENNRealGt, ?_, ?_, ?_⟩
  · intro P hP
    rw [hmem] at hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith [hP.2]
    exact_mod_cast h7
  · intro P
    split_ifs
    · exact div_nonneg (differentiableOnEqExp P) hLtOfLtOfLeIdentity_4.le
    · exact le_refl 0
  · intro P hP
    rw [if_neg hP]
  · show ∑ P ∈ primesInProof_8 x (4 * x), (if P ∈ primesInProof_8 x (4 * x) then Real.log P / Λ₀ else 0) = 1
    rw [Finset.sum_ite_of_true (fun P hP => hP), ← Finset.sum_div, ← hRestrictScalarsEqBy, div_self hLtOfLtOfLeIdentity_4.ne']
  · intro P hP
    rw [if_pos hP]
  · intro P hP
    exact if_pos hP
  · intro P hP
    rw [hmem] at hP
    refine ⟨hP.2, ?_⟩
    have h1 : (P : ℕ) ≤ ⌊4 * x⌋₊ := by omega
    have h2 : ((P : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ 4 * x by linarith)
    linarith
  · intro ε Q
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition PrimesCardCondition_2
    show ∑ P ∈ (primesInProof_8 x (4 * x)).filter (fun P => ¬ Q P),
        (if P ∈ primesInProof_8 x (4 * x) then Real.log P / Λ₀ else 0) ≤ ε ↔
      ∑ P ∈ (primesInProof_8 x (4 * x)).filter (fun P => ¬ Q P), Real.log P ≤ ε * Λ₀
    rw [Finset.sum_ite_of_true (fun P hP => (Finset.mem_filter.mp hP).1), ← Finset.sum_div,
      div_le_iff₀ hLtOfLtOfLeIdentity_4]

end ZeroFreeHalfPlane
