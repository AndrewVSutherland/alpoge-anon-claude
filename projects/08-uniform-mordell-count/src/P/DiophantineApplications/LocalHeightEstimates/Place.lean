module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory
open NumberField Module Arithmetic.V AbcStatement

section Values
variable {L F : Type} [Field L] [Field F] (z : PointImpl L F)

theorem pointEq {x : L} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [PointImpl.val, hx]

theorem valueEqZero_148 {x : L} (hx : x ∉ z.A) : z.val x = 0 := by
  simp [PointImpl.val, hx]

theorem algebraMapInProof_2 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.mul_mem hx hy), ← map_mul]
  rfl

theorem valuationBound_11 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.sub_mem hx hy), ← map_sub]
  rfl

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

theorem addNePadicValRat {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.add_mem hx hy), ← map_add]
  rfl

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addNePadicValRat z (hf i (Finset.mem_insert_self i s)) (z.A.sum_mem fun l hl => hf l (Finset.mem_insert_of_mem hl)),
      ih fun l hl => hf l (Finset.mem_insert_of_mem hl)]

theorem valuationEqUnder {x : L} (hx : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => simp [valuationEqOne]
  | succ n ih => rw [pow_succ, algebraMapInProof_2 z (z.A.pow_mem hx n) hx, ih, pow_succ]

theorem eqOrNeInvZeroEq {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · subst h0
    rw [inv_zero, valueEqZero_2, inv_zero]
  · have h1 : z.val x * z.val x⁻¹ = 1 := by
      rw [← algebraMapInProof_2 z hx hx', mul_inv_cancel₀ h0, pointEq z z.A.one_mem]
      exact map_one z.φ
    exact (eq_inv_of_mul_eq_one_right h1)

theorem mvPolynomialIdentity_17 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) : z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, algebraMapInProof_2 z hx hy', eqOrNeInvZeroEq z hy hy', div_eq_mul_inv]

theorem valuationNeZero {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 := algebraMapInProof_2 z hx hx'
  rw [mul_inv_cancel₀ h0, h, zero_mul, valuationEqOne] at h1
  exact one_ne_zero h1

end Values

section Subring
variable {F : Type} [Field F] [NumberField F]

def valuationSubringInProof_113 (w : FinitePlace F) : ValuationSubring F :=
  ValuationSubring.ofSubring
    { carrier := {x | w x ≤ 1}
      mul_mem' := fun {a b} (ha : w a ≤ 1) (hb : w b ≤ 1) => by
        show w (a * b) ≤ 1
        rw [map_mul]
        calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (by positivity) zero_le_one
          _ = 1 := one_mul 1
      one_mem' := by show w 1 ≤ 1; simp
      add_mem' := fun {a b} (ha : w a ≤ 1) (hb : w b ≤ 1) =>
        show w (a + b) ≤ 1 from (FinitePlace.add_le w a b).trans (max_le ha hb)
      zero_mem' := by show w 0 ≤ 1; simp
      neg_mem' := fun {a} (ha : w a ≤ 1) => show w (-a) ≤ 1 by rwa [map_neg_eq_map] }
    fun x => by
      by_cases h : w x ≤ 1
      · exact Or.inl h
      · refine Or.inr ?_
        show w x⁻¹ ≤ 1
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_not_ge h)

theorem valuationSubringIff_12 {w : FinitePlace F} {x : F} : x ∈ valuationSubringInProof_113 w ↔ w x ≤ 1 :=
  ValuationSubring.mem_ofSubring _ _ x

theorem oneIdentity_366 {w : FinitePlace F} {x : F} (h : (valuationSubringInProof_113 w).valuation x = 1) :
    w x = 1 := by
  have hx : w x ≤ 1 := valuationSubringIff_12.1 ((ValuationSubring.valuation_le_one_iff _ x).1 h.le)
  have hx' : w x⁻¹ ≤ 1 := by
    refine valuationSubringIff_12.1 ((ValuationSubring.valuation_le_one_iff _ _).1 ?_)
    rw [map_inv₀, h, inv_one]
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at h
  rw [map_inv₀] at hx'
  have hpos : 0 < w x := (AbsoluteValue.pos_iff _).2 h0
  exact le_antisymm hx (by rwa [inv_le_one₀ hpos] at hx')

end Subring

section Sums
variable {F : Type} [Field F] [NumberField F]

abbrev PlaceImpl (T : Finset (FinitePlace F)) : Type := InfinitePlace F ⊕ T

def PlaceImpl.placeAbsoluteValue {T : Finset (FinitePlace F)} : PlaceImpl T → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr w => w.1.1

def PlaceImpl.expBound {T : Finset (FinitePlace F)} : PlaceImpl T → ℝ
  | .inl v => v.mult / finrank ℚ F
  | .inr _ => 1 / finrank ℚ F

theorem PlaceImpl.logNonneg_5 {T : Finset (FinitePlace F)} (p : PlaceImpl T) : 0 ≤ p.expBound := by
  cases p <;> simp only [PlaceImpl.expBound] <;> positivity

theorem placeEqMult (T : Finset (FinitePlace F)) (f : InfinitePlace F → ℝ) (g : FinitePlace F → ℝ)
    (hg : ∀ w, g w ≠ 0 → w ∈ T) :
    ∑ p : PlaceImpl T, p.expBound * Sum.elim f (fun w => g w.1) p =
      (∑ v, v.mult * f v + ∑ᶠ w, g w) / finrank ℚ F := by
  rw [finsum_eq_sum_of_support_subset g (s := T) (fun w hw => Finset.mem_coe.2 (hg w hw)),
    Fintype.sum_sum_type, add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_coe_sort T]
  congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_ <;> simp only [PlaceImpl.expBound, Sum.elim_inl,
    Sum.elim_inr] <;> ring

theorem placeEqInfinitePlace (T : Finset (FinitePlace F)) (f : AbsoluteValue F ℝ → ℝ)
    (hf : ∀ w : FinitePlace F, f w.1 ≠ 0 → w ∈ T) :
    ∑ p : PlaceImpl T, p.expBound * f p.placeAbsoluteValue =
      (∑ v : InfinitePlace F, v.mult * f v.1 + ∑ᶠ w : FinitePlace F, f w.1) / finrank ℚ F := by
  rw [← placeEqMult T (fun v => f v.1) (fun w => f w.1) hf]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases p <;> rfl

theorem placeEqZero_3 (hpf : Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition)
    (T : Finset (FinitePlace F)) {x : F} (hx : x ≠ 0) (hT : ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) :
    ∑ p : PlaceImpl T, p.expBound * Real.log (p.placeAbsoluteValue x) = 0 := by
  rw [placeEqInfinitePlace T (fun w => Real.log (w x)) hT]
  exact (congrArg (· / (finrank ℚ F : ℝ)) (hpf F x hx).2).trans (zero_div _)

theorem placeIdentity_4 (T : Finset (FinitePlace F)) (x : F)
    (hT : ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) :
    ht x = ∑ p : PlaceImpl T, p.expBound * max 0 (Real.log (p.placeAbsoluteValue x)) := by
  rw [placeEqInfinitePlace T (fun w => max 0 (Real.log (w x)))
      fun w hw => hT w fun h => hw (by rw [show Real.log (w.1 x) = 0 from h, max_self]),
    ht, NumberField.logHeight₁_eq]
  rfl

theorem placeEqC (T : Finset (FinitePlace F)) (c : ℝ) :
    ∑ p : PlaceImpl T, p.expBound * Sum.elim (fun _ => c) (fun _ => 0) p = c := by
  rw [Fintype.sum_sum_type]
  simp only [PlaceImpl.expBound, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq,
    div_self hd.ne', one_mul]

end Sums

end Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory
