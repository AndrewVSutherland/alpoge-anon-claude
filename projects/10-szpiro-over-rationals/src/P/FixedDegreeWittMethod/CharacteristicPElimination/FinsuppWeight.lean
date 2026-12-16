module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.Count

@[expose] public section

noncomputable section
open scoped ENNReal

namespace Arithmetic.WittVectorMethod.CharPAuxiliary.TsumMulRightTsumMulLeftTheory

variable (p : ℕ) [Fact p.Prime]

open Classical in
def finsuppWeight_11 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0

theorem eNNRealEqFinsuppWeight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    eNNReal_3 p x A = ∑' b, finsuppWeight_11 p x A b := rfl

theorem valueNeZero_236 {s m : ℕ} (v : Fin s × Fin m) : analyticAtMatrix p v ≠ 0 := by
  simp [analyticAtMatrix, (Fact.out : p.Prime).ne_zero]

theorem finsuppBound_2 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (valueNeZero_236 p v) b).trans hb

theorem countEqENNReal {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * countImpl {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ A b} = eNNReal_3 p x A * (1 - x)⁻¹ := by
  simp only [countImpl, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, eNNRealEqFinsuppWeight, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [finsuppWeight_11, if_pos hA, ← sumEqPow_2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [finsuppWeight_11, Set.indicator_apply, hA]

theorem powStrictBound_32 {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  have e : ((l : ℤ) + t) * (p : ℤ) ^ m = l * p ^ m + t * p ^ m := add_mul _ _ _
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

theorem countLeENNReal {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1) (hxTImpl : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l t w b} ≤
      (∑ i, (eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => (l + t) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) +
          eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (mvPolynomialWittVector_3 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w *
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l t w b}.indicator 1 b := by
        simp only [countImpl, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (finsuppWeight_11 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) b +
            finsuppWeight_11 p x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b) +
          2⁻¹ ^ t * finsuppWeight_11 p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases intermediateFieldAdjoin_54 : ∀ i, |(Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l t w b
                · have h3 : Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 (by unfold FinsuppWeightCondition; exact ⟨intermediateFieldAdjoin_54, hw.1, by omega⟩)
                  simp [Set.indicator_apply, hw, h3]
                · simp [Set.indicator_apply, hw]
            _ = x ^ (Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ := sumEqPow_2 _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l) := powBoundInProof_244 hx1 (Nat.le_succ _)
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b := by rw [pow_add, pow_mul', hxTImpl, mul_comm]
                  _ ≤ _ := by rw [finsuppWeight_11, if_pos trivial]; exact le_add_self
        · push_neg at intermediateFieldAdjoin_54
          obtain ⟨i, hi⟩ := intermediateFieldAdjoin_54
          have hud := powStrictBound_32 p (not_le.2 hi)
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (analyticAtMatrix p) b ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l t w b
                · simp [Set.indicator_apply, hw, hw.1]
                · simp [Set.indicator_apply, hw]
            _ = x ^ Finsupp.weight (analyticAtMatrix p) b * (1 - x)⁻¹ := sumEqPow_2 _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  finsuppWeight_11 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) b +
                    finsuppWeight_11 p x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases hud with h | h <;> simp [finsuppWeight_11, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, eNNRealEqFinsuppWeight]

theorem finsuppWeight_26 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1)
    (hxTImpl : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) (t : ℕ) :
    ∑' w, x ^ w * countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l t w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) := by
  set Z := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (countLeENNReal p hx1 hxTImpl t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine mulBoundInProof_68 ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) := powBoundInProof_244 (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => add_le_add (aLePow_4 (htail i t).1)
          ((aLePow_4 (htail i t).2).trans (mulBoundInProof_56 hq _)))
          (by rw [mul_comm]; exact mulBoundInProof_56 hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

theorem htailENNReal_2 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hxTImpl : x ^ p ^ 2 ^ l = 2⁻¹)
    (hMem_26 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) {c' : ℕ} (depCondition_6 : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCondition p l (4 * c') w b} := by
  set Z' := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCondition p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w *
      countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l (4 * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ True} :=
      (countEqENNReal p x (fun _ => True)).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine mulBoundInProof_56 ?_ _
    simp only [countImpl]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    by_cases hS : FinsuppWeightCondition p l (4 * c') w b <;> by_cases hW : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [hS, hW]
  have h2 : ∑' w, x ^ w *
      countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (finsuppWeight_26 p hs hx1 hxTImpl htail (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      powBoundInProof_124 (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    simp only [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) = ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by
          ring
      _ ≤ 2⁻¹ * Z' := mulBoundInProof_68 h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) hMem_26) h4

theorem sumLePow_28 {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine powBoundInProof_124 ?_
          have h3 := powBoundInProof_351 (a := 4) (by norm_num) hs y
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) := Nat.mul_le_mul_right _ h3
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · exact absurd (by omega) h2
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, sumEqPow_4]
    _ = _ := by push_cast; ring

theorem natAbsLePow_12 (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine powBoundInProof_244 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sumIdentity_33 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact natAbsBound_3
    _ = _ := mul_comm _ _

theorem finsuppWeight_25 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hxTImpl : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCondition p l y w b ∧ ¬ FinsuppWeightCondition p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCondition p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y => ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCondition p l y w b ∧ ¬ FinsuppWeightCondition p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤ ∑' y, α y * countImpl (D (y - 1) w) := by
    intro w
    refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine mulBoundInProof_56 ((ncardLeCount _).trans (countBound fun b hb => ?_)) _
      simp only [Set.mem_setOf_eq, D, FinsuppWeightCondition] at hb ⊢
      exact ⟨hb.1.2.1, hb.2⟩
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * countImpl (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => mulBoundInProof_56 (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * countImpl (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun w => ?_
        ring
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y =>
          mulBoundInProof_56 (finsuppWeight_26 p hs hx1 hxTImpl htail (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') := mulBoundInProof_56 (sumLePow_28 hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem sumGeENNReal {s l : ℕ} (x : ℝ≥0∞) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
            countImpl {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
              (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mulBoundInProof_56 ?_ _
        refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact mulBoundInProof_56 (ncardLeCount _) _
    _ = _ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← countEqENNReal, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring

theorem finsuppWeight_28 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) * (1 - x)⁻¹) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), eNNReal_3 p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := aLePow_4 (htail i₀ (4 * c' + ∑ i, (e i).natAbs)).1
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine powBoundInProof_124 ?_
    have h := powBoundInProof_351 (a := 1) (by norm_num) hs c'
    simp only [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ htailInProof_5 : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mulBoundInProof_56 (mulBoundInProof_68 (hq e i₀) _) _
    _ = (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          (8 ^ s * 2⁻¹ ^ (2 * c')) := mulBoundInProof_56 (natAbsLePow_12 s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := mulBoundInProof_56 hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

end Arithmetic.WittVectorMethod.CharPAuxiliary.TsumMulRightTsumMulLeftTheory

open Arithmetic.WittVectorMethod.CharPAuxiliary.TsumMulRightTsumMulLeftTheory in
theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_6 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.NcardConditionCondition_4 p := by
  intro p _ hM s g n₀ l c' hs hg hn₀ hl hc'
  intro m c
  obtain ⟨x, _, hx1, hxTImpl, hZ0, hZtop, htail⟩ := hM s l hl
  obtain ⟨hK, depCondition_6⟩ := logBound_107 hs hg hn₀ hc'
  have hToRealEqENNReal_3 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hZ0 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hENNRealNeTop : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hZtop (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine existsPushNegENNReal (x := x)
    (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') (b := 2⁻¹)
    _ _ (mul_ne_zero hp0 hToRealEqENNReal_3) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hENNRealNeTop)
    ?_ ?_ ?_
  · refine (sumLeAdd_3 (finsuppWeight_25 p hs hx1.le hxTImpl htail g c') ((sumGeENNReal p x g c').trans (finsuppWeight_28 p hs htail g c'))).trans
      (le_of_eq ?_)
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (powLeNcard _ (fun w => (finsuppBound_2 p w).subset fun b hb => by
      simp only [Set.mem_setOf_eq, FinsuppWeightCondition] at hb ⊢
      exact hb.2.1) _ _ (htailENNReal_2 p hs hx1.le hxTImpl hENNRealNeTop htail depCondition_6))
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := powBoundInProof_104 h1
    omega
