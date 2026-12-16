module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeDist
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sLeLog {c S T n BsImpl : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hT0Impl : 0 ≤ T) (hT : T ≤ S ^ 2)
    (hn0Impl : 0 ≤ n) (hn : n ≤ S) (hBs : BsImpl ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ BsImpl + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg hS1
  have differentiableOnEqExp : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h1 : S ≤ S ^ 2 := by nlinarith
  have memComplSingletonIff_5 : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have dualCondition_5 : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 0 ≤ S ^ 5 := by positivity
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    rw [show S ^ 7 = S ^ 2 * S ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h2 h5
  have hK0 : 0 ≤ 70 * c * (T + 2) * Real.log S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) hLogNonneg
  have hstepImpl : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ hK0 hS0.le
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)) differentiableOnEqExp hLogNonneg
      (by positivity)
  have hValueNonneg_70 : BsImpl ≤ S ^ 2 := by
    calc BsImpl ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have hexpImpl : S * (70 * S * (S ^ 2 + 2) * S) = 70 * S ^ 5 + 140 * S ^ 3 := by ring
  rw [hexpImpl] at hstepImpl
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem algebraMapNonneg_4 (w : PairMemDomUpperData L) : 0 ≤ w.algebraMapInProof :=
  le_trans (Nat.cast_nonneg _) w.algebraMapInProof_5.finrankPos

private theorem polynomialIdentityIdentity_28 (w : PairMemDomUpperData L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.polynomialIdentity P (c • y) = c • w.polynomialIdentity P y := by
  unfold PairMemDomUpperData.polynomialIdentity
  split_ifs with hP
  · exact DepSubalgebraEndDegreeDepData.resIdentity _ c y
  · first
    | exact (RadialMetricAction.valueEqZero_10 c).symm
    | exact (_root_.valueEqZero_10 c).symm

theorem distNonpos (w : PairMemDomUpperData L) (P : Nat.Primes) : dist (w.polynomialIdentity P 0) 0 ≤ 0 := by
  unfold PairMemDomUpperData.polynomialIdentity
  split_ifs with hP
  · show radius (w.resInProof _ 0) ≤ 0
    rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData _ 0).2, valueEqZero_8]
  · simp

theorem isRatLeDist_5 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ T : ℝ} (hS : 100 ≤ S)
    (hc : w.algebraMapInProof ≤ S) (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (hNatDegreeBound_2 : N * δ ≤ 1)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (hT2Impl : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ y, w.IsRat y (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (70 * w.algebraMapInProof * (T + 2) * Real.log S)) ∧
      dist y (ResidueGeometry.succBoxMem u j) ≤ j * δ ∧
      ω.EvalGtNcardCondition (j * δ) fun P => dist (w.polynomialIdentity P y) (ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := algebraMapNonneg_4 w
  have hR0Impl : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.sizeLePow w.W.mass
  have hT0Impl : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => hR0Impl i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.aevalIff (h := w.toExt)
    · simp [ResidueGeometry.succBoxMem]
    · simpa [ResidueGeometry.succBoxMem] using
        TotalDegreeRegularCondition.arithmeticInProof_4 ω (Q := fun P => dist (w.polynomialIdentity P 0) 0 ≤ 0) fun P _ => distNonpos w P
  | succ j ih =>
    intro hj
    obtain ⟨v, hvImpl, hd, hm⟩ := ih (by omega)
    have hAddLeN : j < N := by omega
    have hjSImpl : (j : ℝ) ≤ S := le_trans (by exact_mod_cast hAddLeN.le) hN
    have hMemRangeIdentity : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) hValueNonneg) hNatDegreeBound_2
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => hR0Impl i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have hIsRat := hR0Impl j hAddLeN
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans hAddLeN)
      simpa using this
    obtain ⟨extInProof_4, coefficientNormInProof, htargetInProof⟩ := sLeLog hS hc0 hc hT0Impl hT2Impl (Nat.cast_nonneg j) hjSImpl hBs
    have hRangeEqSumNonneg : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => hR0Impl i ((Finset.mem_range.1 hi).trans hAddLeN)
    obtain ⟨v', hv', hd', hm'⟩ := isRatLeDist w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (70 * w.algebraMapInProof * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j hAddLeN]) htargetInProof (by linarith [hB j hAddLeN]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hvImpl (hu j hAddLeN)
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 * w.algebraMapInProof * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          70 * w.algebraMapInProof * (T + 2) * Real.log S := by
        calc 10 * w.algebraMapInProof * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S)
            = (70 * w.algebraMapInProof * Real.log S) * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) := by ring
          _ ≤ (70 * w.algebraMapInProof * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) hLogNonneg)
          _ = 70 * w.algebraMapInProof * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (ResidueGeometry.succBoxMem u (j + 1)) ≤ dist v' (v ⊞₂ u j) + dist (v ⊞₂ u j) (ResidueGeometry.succBoxMem u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist v (ResidueGeometry.succBoxMem u j) + dist (u j) (u j)) := add_le_add hd' (distBound _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (w.polynomialIdentity P v') (ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) (j + 1))
          ≤ dist (w.polynomialIdentity P v') (w.polynomialIdentity P v ⊞₂ w.polynomialIdentity P (u j)) +
            dist (w.polynomialIdentity P v ⊞₂ w.polynomialIdentity P (u j)) (ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) j ⊞₂ w.polynomialIdentity P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (w.polynomialIdentity P v) (ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) j) +
            dist (w.polynomialIdentity P (u j)) (w.polynomialIdentity P (u j))) := add_le_add hP.2.1 (distBound _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem sumLeIsRat (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (hT2Impl : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.algebraMapInProof * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.EvalGtNcardCondition (l.length * δ) fun P =>
          dist (w.polynomialIdentity P y) ((l.map fun i => w.polynomialIdentity P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := algebraMapNonneg_4 w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.aevalIff (h := w.toExt)
    · simp
    · simpa using
        TotalDegreeRegularCondition.arithmeticInProof_4 ω (Q := fun P => dist (w.polynomialIdentity P 0) 0 ≤ 0) fun P _ => distNonpos w P
  | cons a l ih =>
    intro hlen hLogLePow_21 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen hLogLePow_21 hsum ⊢
    push_cast at hlen hLogLePow_21 ⊢
    obtain ⟨hua, hRLeA, hOneLePow⟩ := hl a (List.mem_cons_self ..)
    have hRangeIdentity_8 : 0 ≤ R a := hua.range.sizeLePow w.W.mass
    have hl' : ∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hAddEqBy_6 : (l.length : ℝ) ≤ S := by linarith
    have hMulIdentity_49 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, hvImpl, hd, hm⟩ := ih hAddEqBy_6 hMulIdentity_49 hl' (by linarith)
    have hSumEqSumNonneg : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.sizeLePow w.W.mass
    have hT0Impl : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨extInProof_4, coefficientNormInProof, htargetInProof⟩ := sLeLog hS hc0 hc hT0Impl hT2Impl (Nat.cast_nonneg _) hAddEqBy_6 hBs
    have hAlgebraMapNeValuation : 0 ≤ (l.map R).sum + l.length * δ := hvImpl.range.sizeLePow w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := isRatLeDist w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.algebraMapInProof * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) htargetInProof
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hvImpl
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 * w.algebraMapInProof * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.algebraMapInProof * (T + 2) * Real.log S := by
        calc 10 * w.algebraMapInProof * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.algebraMapInProof * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.algebraMapInProof * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) hLogNonneg)
          _ = 70 * w.algebraMapInProof * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (distBound _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.polynomialIdentity P v') (w.polynomialIdentity P (u a) ⊞₂ (l.map fun i => w.polynomialIdentity P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.polynomialIdentity P v') (w.polynomialIdentity P (u a) ⊞₂ w.polynomialIdentity P v) +
            dist (w.polynomialIdentity P (u a) ⊞₂ w.polynomialIdentity P v)
              (w.polynomialIdentity P (u a) ⊞₂ (l.map fun i => w.polynomialIdentity P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.polynomialIdentity P (u a)) (w.polynomialIdentity P (u a)) +
            dist (w.polynomialIdentity P v) ((l.map fun i => w.polynomialIdentity P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (distBound _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem isRatLeDist_6 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 200 * w.algebraMapInProof * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist y (ResidueGeometry.succBoxMem u N) ≤ δ ∧
      ω.EvalGtNcardCondition δ fun P => dist (w.polynomialIdentity P y) (ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := algebraMapNonneg_4 w
  have hR0Impl : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.sizeLePow w.W.mass
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hsnInProof : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with inlInr | inlInr
  · subst inlInr
    refine ⟨0, (Ext.IsRat.aevalIff (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [ResidueGeometry.succBoxMem]; linarith, ?_⟩
    exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω
      (TotalDegreeRegularCondition.arithmeticInProof_4 ω (Q := fun P => dist (w.polynomialIdentity P 0) 0 ≤ 0) fun P _ => distNonpos w P) hValueNonneg.le
      fun P _ h => show dist (w.polynomialIdentity P 0) 0 ≤ δ by linarith
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast inlInr
    have hPowBound_86 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   hsnInProof
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ hValueNonneg.le hδ hNpos hN
    have hCardEqLeTrans_2 : δ / N ≤ 1 := le_trans (div_le_self hValueNonneg.le (Nat.one_le_cast.2 inlInr)) hδ₁
    have hNatDegreeBound_2 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨v, hvImpl, hd, hm⟩ := isRatLeDist_5 w ω hω hS hc hPowBound_86 hCardEqLeTrans_2 hN (by rw [hNatDegreeBound_2]; exact hδ₁) hu hR
      hB le_rfl hTS hΛ N le_rfl
    rw [hNatDegreeBound_2] at hd hm
    refine ⟨v, hvImpl.mono (by rw [hNatDegreeBound_2]) ?_, hd, hm⟩
    have hRangeEqSumNonneg : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => hR0Impl i (Finset.mem_range.1 hi)
    have h1 : 70 * w.algebraMapInProof * (∑ i ∈ Finset.range N, R i + 2) ≤ 200 * w.algebraMapInProof * (∑ i ∈ Finset.range N, R i + 1) := by
      nlinarith [mul_nonneg hc0 hRangeEqSumNonneg]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hNpos.le hLogNonneg)
    nlinarith

theorem isRatLeDist_2 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.algebraMapInProof * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (boxSum s u) ≤ δ ∧ ω.EvalGtNcardCondition δ fun P => dist (w.polynomialIdentity P y) (boxSum s fun i => w.polynomialIdentity P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := algebraMapNonneg_4 w
  have hR0Impl : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.sizeLePow w.W.mass
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hsnInProof : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have hSMemR : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs0
  · have constantZeroNumberField : s = ∅ := Finset.card_eq_zero.1 hs0
    subst constantZeroNumberField
    refine ⟨0, (Ext.IsRat.aevalIff (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [ResidueGeometry.boxSum]; linarith, ?_⟩
    exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω
      (TotalDegreeRegularCondition.arithmeticInProof_4 ω (Q := fun P => dist (w.polynomialIdentity P 0) 0 ≤ 0) fun P _ => distNonpos w P) hValueNonneg.le
      fun P _ h => by simpa [ResidueGeometry.boxSum] using h.trans hValueNonneg.le
  · have hNpos : (0 : ℝ) < s.card := by exact_mod_cast hs0
    have hPowBound_86 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := hsnInProof
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ hValueNonneg.le hδ hNpos hs
    have hCardEqLeTrans_2 : δ / s.card ≤ 1 := le_trans (div_le_self hValueNonneg.le (Nat.one_le_cast.2 hs0)) hδ₁
    have hNatDegreeBound_2 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨v, hvImpl, hd, hm⟩ := sumLeIsRat w ω hω (u := u) (R := R) (B := B) hS hc hPowBound_86 hCardEqLeTrans_2 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, hNatDegreeBound_2]; exact hδ₁) hl (by rw [hSMemR])
    rw [hlen, hNatDegreeBound_2, hSMemR, hsB] at hvImpl
    rw [hlen, hNatDegreeBound_2] at hd hm
    refine ⟨v, hvImpl.mono le_rfl ?_, hd, hm⟩
    have hRangeEqSumNonneg : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg hR0Impl
    have h1 : 70 * w.algebraMapInProof * (∑ i ∈ s, R i + 2) ≤ 200 * w.algebraMapInProof * (∑ i ∈ s, R i + 1) := by
      nlinarith [mul_nonneg hc0 hRangeEqSumNonneg]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hNpos.le hLogNonneg)
    nlinarith

theorem isRatLeDist_4 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.algebraMapInProof * N * (R + 1) * Real.log S) ∧ dist y (ResidueGeometry.spanToList u N) ≤ δ ∧
      ω.EvalGtNcardCondition δ fun P => dist (w.polynomialIdentity P y) (ResidueGeometry.spanToList (fun i => w.polynomialIdentity P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := algebraMapNonneg_4 w
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have hR0Impl : 0 ≤ R := (hu 0 hN₀).range.sizeLePow w.W.mass
  obtain ⟨v, hvImpl, hd, hm⟩ := isRatLeDist_6 w ω hω (R := fun _ => R) (B := fun _ => B) hS hc hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hvImpl
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hcc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • v, (hvImpl.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self hValueNonneg.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 200 * w.algebraMapInProof * N * (N * R + 1) * Real.log S) =
        B + 200 * w.algebraMapInProof * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * w.algebraMapInProof * Real.log S)
    nlinarith
  · show dist (c • v) (c • ResidueGeometry.succBoxMem u N) ≤ δ
    rw [RadialMetricAction.distIdentity]
    nlinarith [dist_nonneg (x := v) (y := ResidueGeometry.succBoxMem u N)]
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.polynomialIdentity P (c • v)) (c • ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) N) ≤ δ
    rw [polynomialIdentityIdentity_28, RadialMetricAction.distIdentity]
    nlinarith [dist_nonneg (x := w.polynomialIdentity P v) (y := ResidueGeometry.succBoxMem (fun i => w.polynomialIdentity P (u i)) N)]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
