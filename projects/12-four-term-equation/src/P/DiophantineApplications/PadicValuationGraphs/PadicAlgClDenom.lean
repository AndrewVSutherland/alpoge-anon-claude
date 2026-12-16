import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace singleIdentityFderiv

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_93 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mulEqAdd_5 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem lieEqFinrank {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, logLeNatAbs, primrecSucc]

theorem sizeCarrier {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : IsHomogeneousSubalgebraCondition p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : IsHomogeneousSubalgebraCondition p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp

end singleIdentityFderiv

namespace singleIdentityFderiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem algebraMapBound (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [multiplicativeIdentity h0, hn, hr, neg_zero]

theorem valuationLeMax_2 (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have hpF : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [hpF, algebraMapBound v hr hn hx, algebraMapBound v hr hn hp0, algebraMapBound v hr hn ht, mulEqAdd_5, lieEqFinrank]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

theorem algebraMapIdentity_20 (l : PadicAlgCl p → PadicAlgCl p) (z : F)
    (hz : Transcendental (PadicAlgCl p) z) (a : PadicAlgCl p) (v : Valuation F Γ)
    (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    (hl : ‖l p - 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖) (δ' : F → F) (h : IsHomogeneousSubalgebraCondition p v δ')
    (hc : ∀ t, v (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      v (p : F) * v (algebraMap _ F t))
    (hz0Impl : v (δ' (z - algebraMap _ F a)) ≤ v (p : F) * v (z - algebraMap _ F a)) :
    ∃ δ : F → F, IsHomogeneousSubalgebraCondition p v δ ∧ δ (z - algebraMap _ F a) = 0 ∧
      ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
  classical
  let δ : F → F := fun g => if hg : ∃ t, algebraMap (PadicAlgCl p) F t = g then
      algebraMap _ F (hg.choose * l hg.choose)
    else if g = z - algebraMap _ F a then 0 else δ' g
  have hcst : ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
    intro t
    have hg : ∃ s, algebraMap (PadicAlgCl p) F s = algebraMap _ F t := ⟨t, rfl⟩
    have hs : hg.choose = t := (algebraMap (PadicAlgCl p) F).injective hg.choose_spec
    simp [δ]
  have hnot : ¬ ∃ t, algebraMap (PadicAlgCl p) F t = z - algebraMap _ F a := by
    rintro ⟨t, ht⟩
    apply hz
    have : z = algebraMap (PadicAlgCl p) F (t + a) := by
      rw [map_add, ht]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have distMvPolynomial : δ (z - algebraMap _ F a) = 0 := by
    simp [δ, hnot]
  refine ⟨δ, sizeCarrier v δ δ' h ?_ ?_, distMvPolynomial, hcst⟩
  · intro g
    by_cases hg : ∃ t, algebraMap (PadicAlgCl p) F t = g
    · obtain ⟨t, rfl⟩ := hg
      rw [hcst, Valuation.map_sub_swap]
      exact hc t
    · by_cases hg2 : g = z - algebraMap _ F a
      · subst hg2
        rw [distMvPolynomial, zero_sub, Valuation.map_neg]
        exact hz0Impl
      · simp [δ, hg, hg2]
  · have hpF : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
    rw [hpF, hcst, ← map_sub]
    rw [← hpF]
    have := valuationLeMax_2 v hr hn (((p : ℕ) : PadicAlgCl p) * l p - ((p : ℕ) : PadicAlgCl p))
      ((p : ℕ) : PadicAlgCl p) (by
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [← hpF] at this
    exact this

end singleIdentityFderiv

namespace singleIdentityFderiv

abbrev intermediateFieldInProof_13 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

def ex {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) : (intermediateFieldInProof_13 p)[X] := P.comp (X + C a)

def inrLeValuation {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

def IntermediateFieldMaxCondition (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖

def intermediateFieldInProof_79 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) : (intermediateFieldInProof_13 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

theorem normLeMax_26 {p : ℕ} [Fact p.Prime] (x y : intermediateFieldInProof_13 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem sumLeR_5 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → intermediateFieldInProof_13 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (normLeMax_26 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem addIdentity_1243 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem subIdentity_199 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem mulIdentity_1345 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem intermediateFieldEqCoeff {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p)
    (P : (intermediateFieldInProof_13 p)[X]) (n : ℕ) :
    (ex b (intermediateFieldInProof_79 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (intermediateFieldInProof_79 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, intermediateFieldInProof_79, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem intermediateFieldEqMul_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b c : intermediateFieldInProof_13 p) :
    intermediateFieldInProof_79 l b (C c) = C (c * l c) := by
  simp only [intermediateFieldInProof_79, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem unfoldWithZeroLe_4 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mulEqAdd_93 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem logIdentity_224 {p : ℕ} [Fact p.Prime] (b c : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    inrLeValuation b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [inrLeValuation, ex, C_comp, Polynomial.support_C hc]

theorem logBound_516 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ inrLeValuation b true s k P := by
  unfold inrLeValuation
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem tBound_22 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    inrLeValuation b true s k P ≤ T := by
  unfold inrLeValuation
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem logBound_630 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : intermediateFieldInProof_13 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mulEqAdd_93, zero_add]
  apply unfoldWithZeroLe_4
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem iffNotIffNotNotNot {p : ℕ} [Fact p.Prime] {e a : intermediateFieldInProof_13 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem sumLeIntermediateField_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) {ι : Type*}
    (s : Finset ι) (f : ι → intermediateFieldInProof_13 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := sumLeR_5 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (normLeMax_26 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem intermediateFieldLeLog_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (A B : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation b true s k (intermediateFieldInProof_79 l b (A + B) - intermediateFieldInProof_79 l b A - intermediateFieldInProof_79 l b B) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * max (inrLeValuation b true s k A) (inrLeValuation b true s k B) := by
  refine tBound_22 b s k _ _ fun n hn => ?_
  have hc : (ex b (intermediateFieldInProof_79 l b (A + B) - intermediateFieldInProof_79 l b A - intermediateFieldInProof_79 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [subIdentity_199, coeff_sub, intermediateFieldEqCoeff, addIdentity_1243, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := iffNotIffNotNotNot hn hb
    refine (logBound_630 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((logBound_516 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := iffNotIffNotNotNot hn hb
    refine (logBound_630 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((logBound_516 b s k A n hA).trans (le_max_left _ _)) _

theorem hasAntidiagonalLeIntermediateField {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l)
    (a h : ℕ → intermediateFieldInProof_13 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : intermediateFieldInProof_13 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (normLeMax_26 _ _).trans (max_le ?_ ?_)
  · exact sumLeIntermediateField_3 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine sumLeR_5 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem intermediateFieldLeLog_5 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (A H : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation b true s k (intermediateFieldInProof_79 l b (A * H) - A * intermediateFieldInProof_79 l b H - intermediateFieldInProof_79 l b A * H) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * (inrLeValuation b true s k A * inrLeValuation b true s k H) := by
  refine tBound_22 b s k _ _ fun n hn => ?_
  have hc : (ex b (intermediateFieldInProof_79 l b (A * H) - A * intermediateFieldInProof_79 l b H - intermediateFieldInProof_79 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [subIdentity_199, coeff_sub, intermediateFieldEqCoeff, mulIdentity_1345, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := hasAntidiagonalLeIntermediateField l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have hComputableGt_2 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := iffNotIffNotNotNot hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul hComputableGt_2
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul hComputableGt_2
  refine (logBound_630 s k n _ _ hn hComputableGt_2 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mulEqAdd_93, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (logBound_516 b s k A _ hA) (logBound_516 b s k H _ hH)

end singleIdentityFderiv

namespace singleIdentityFderiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem mvPolynomialLePow_4 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z P) = inrLeValuation a true (Real.log ‖ρ‖) 0 P := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set x := (z - algebraMap _ F a) / algebraMap _ F ρ with hx
  have hz : algebraMap _ F ρ * x + algebraMap _ F a = z := by
    rw [hx, mul_div_cancel₀ _ hAlgebraMapNeRoot_3]; ring
  have e : aeval z P = aeval x ((ex a P).comp (C ρ * X)) := by
    rw [aeval_comp, ex, aeval_comp]
    simp [hz]
  rw [e, H.algebraicIndependentIdentity a ρ hA]
  have hsupp : ((ex a P).comp (C ρ * X)).support = (ex a P).support := by
    ext n
    simp only [Polynomial.mem_support_iff, comp_C_mul_X_coeff, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ hρ⟩⟩
  unfold inrLeValuation
  rw [hsupp]
  refine Finset.sup_congr rfl fun n hn => ?_
  have hc : (ex a P).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rw [comp_C_mul_X_coeff, algebraMapBound (H.v a ρ) (H.real a ρ) (H.norm a ρ)
    (mul_ne_zero hc (pow_ne_zero _ hρ)), norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)),
    Real.log_pow]
  simp

theorem logIdentity_153 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) :
    H.v a ρ (p : F) = mk (Real.log ‖((p : ℕ) : PadicAlgCl p)‖) 0 := by
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap (PadicAlgCl p) F) p, algebraMapBound _ (H.real a ρ) (H.norm a ρ) hp0]

def totalDegreeEqElim (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (z : F) (P : (PadicAlgCl p)[X]) : F :=
  aeval z (intermediateFieldInProof_79 l a P)

theorem addLeMax_60 {l : PadicAlgCl p → PadicAlgCl p} (hl : MaxCondition_5 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (totalDegreeEqElim l a z (A + B) - totalDegreeEqElim l a z A - totalDegreeEqElim l a z B) ≤
      H.v a ρ (p : F) * max (H.v a ρ (aeval z A)) (H.v a ρ (aeval z B)) := by
  have e : totalDegreeEqElim l a z (A + B) - totalDegreeEqElim l a z A - totalDegreeEqElim l a z B =
      aeval z (intermediateFieldInProof_79 l a (A + B) - intermediateFieldInProof_79 l a A - intermediateFieldInProof_79 l a B) := by
    simp [totalDegreeEqElim, map_sub]
  rw [e, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, logIdentity_153 H a ρ]
  exact intermediateFieldLeLog_2 l hl a _ 0 A B

theorem aevalBound_8 {l : PadicAlgCl p → PadicAlgCl p} (hl : MaxCondition_5 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (totalDegreeEqElim l a z (A * B) - aeval z A * totalDegreeEqElim l a z B - totalDegreeEqElim l a z A * aeval z B) ≤
      H.v a ρ (p : F) * (H.v a ρ (aeval z A) * H.v a ρ (aeval z B)) := by
  have e : totalDegreeEqElim l a z (A * B) - aeval z A * totalDegreeEqElim l a z B - totalDegreeEqElim l a z A * aeval z B =
      aeval z (intermediateFieldInProof_79 l a (A * B) - A * intermediateFieldInProof_79 l a B - intermediateFieldInProof_79 l a A * B) := by
    simp [totalDegreeEqElim, map_sub, map_mul]
  rw [e, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, logIdentity_153 H a ρ]
  exact intermediateFieldLeLog_5 l hl a _ 0 A B

theorem algebraMapIdentity_339 (l : PadicAlgCl p → PadicAlgCl p) (a t : PadicAlgCl p) (z : F) :
    totalDegreeEqElim l a z (C t) = algebraMap _ F (t * l t) := by
  simp [totalDegreeEqElim, intermediateFieldEqMul_3]

end singleIdentityFderiv

namespace singleIdentityFderiv

abbrev hcoordEachInl (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

theorem logIdentity_196 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) :
    w (p : hcoordEachInl p) = mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : hcoordEachInl p) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) := by simp
  rw [e, hw, logIdentity_224 b _ s k hp]


def matrixIdentity_10 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) : hcoordEachInl p :=
  (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b g.num) -
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b g.denom)) /
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ^ 2

def algebraMapIntermediateField_6 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) : hcoordEachInl p :=
  (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b A) -
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b B)) /
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B ^ 2

theorem matrixIdentityEqNum_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) :
    matrixIdentity_10 l b g = algebraMapIntermediateField_6 l b g.num g.denom := rfl

theorem addSubmonoidInProof_4 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem powEqMul_60 {F : Type*} [Field F] (x y h derivationRatFunc_2 valueEqZero_14 detIsHomogeneous denomInProof_5 denomInProof : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * denomInProof_5 - x * h * denomInProof) / (y * h) ^ 2 - (y * derivationRatFunc_2 - x * valueEqZero_14) / y ^ 2 =
      (denomInProof_5 - x * detIsHomogeneous - derivationRatFunc_2 * h) / (y * h) - x * (denomInProof - y * detIsHomogeneous - valueEqZero_14 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem mulLeAlgebraMap {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P)
    (X Y H : (intermediateFieldInProof_13 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    w (algebraMapIntermediateField_6 l b (X * H) (Y * H) - algebraMapIntermediateField_6 l b X Y) ≤
      w (p : hcoordEachInl p) *
        w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y) := by
  have hY' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y ≠ 0 := by simpa using hY
  have hHImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H ≠ 0 := by simpa using hH
  have hm := intermediateFieldLeLog_5 l hl b s k
  simp only [← hw, map_sub, map_mul] at hm
  unfold algebraMapIntermediateField_6
  rw [map_mul, map_mul, powEqMul_60 _ _ _ _ _ _ _ _ hY' hHImpl]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine addSubmonoidInProof_4 _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)
      _ _ ?_ (by field_simp)
    rw [logIdentity_196 b s k w hw, map_mul]
    exact hm X H
  · refine addSubmonoidInProof_4 _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X *
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) _ _ ?_ (by field_simp)
    rw [logIdentity_196 b s k w hw, map_mul, map_mul]
    calc _ ≤ w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X) * (mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 *
          (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y) *
            w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem maxBound_187 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y z1Impl z2Impl : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = z1Impl) (h2 : t2 / y = z2Impl) :
    v (e / y) ≤ c * max (v z1Impl) (v z2Impl) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (addSubmonoidInProof_4 v c e t2 y z2Impl h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (addSubmonoidInProof_4 v c e t1 y z1Impl h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem matrixIdentityLeAlgebraMap {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (A B : (intermediateFieldInProof_13 p)[X]) (hB : B ≠ 0) :
    w (algebraMapIntermediateField_6 l b A B -
        matrixIdentity_10 l b (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)) ≤
      w (p : hcoordEachInl p) *
        w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B ≠ 0 := by simpa using hB
  have transcendentalZMod := RatFunc.num_div_denom
    (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)
  set g := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B with hg
  have hM' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hM
  have hPowIdentity_9 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at transcendentalZMod
    exact transcendentalZMod.symm
  have e : algebraMapIntermediateField_6 l b A B - matrixIdentity_10 l b g =
      -(algebraMapIntermediateField_6 l b (A * g.denom) (B * g.denom) - algebraMapIntermediateField_6 l b A B) +
        (algebraMapIntermediateField_6 l b (g.num * B) (g.denom * B) - algebraMapIntermediateField_6 l b g.num g.denom) := by
    rw [matrixIdentityEqNum_2, hPowIdentity_9, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact mulLeAlgebraMap l hl b s k w hw A B g.denom hB hM
  · have := mulLeAlgebraMap l hl b s k w hw g.num g.denom B hM hB
    rwa [transcendentalZMod] at this

theorem powEqAdd_30 {F : Type*} [Field F] (a bbImpl c e uniformPointsSucc dbImpl supportEqUpdate de sumMemSubmodule denomInProof_3 hValuationSubringIdentity_3 denomInProof_2 : F)
    (hb : bbImpl ≠ 0) (he : e ≠ 0) :
    ((bbImpl * e) * sumMemSubmodule - (a * e + c * bbImpl) * denomInProof_2) / (bbImpl * e) ^ 2 - (bbImpl * uniformPointsSucc - a * dbImpl) / bbImpl ^ 2 -
        (e * supportEqUpdate - c * de) / e ^ 2 =
      (sumMemSubmodule - denomInProof_3 - hValuationSubringIdentity_3) / (bbImpl * e) + (denomInProof_3 - a * de - uniformPointsSucc * e) / (bbImpl * e) +
        (hValuationSubringIdentity_3 - c * dbImpl - supportEqUpdate * bbImpl) / (bbImpl * e) -
        (a * e + c * bbImpl) * (denomInProof_2 - bbImpl * de - dbImpl * e) / ((bbImpl * e) * (bbImpl * e)) := by
  field_simp
  ring

theorem powEqMul_75 {F : Type*} [Field F] (a bbImpl c e uniformPointsSucc dbImpl supportEqUpdate de denomInProof_4 denomInProof_2 : F)
    (hb : bbImpl ≠ 0) (he : e ≠ 0) :
    ((bbImpl * e) * denomInProof_4 - (a * c) * denomInProof_2) / (bbImpl * e) ^ 2 - a / bbImpl * ((e * supportEqUpdate - c * de) / e ^ 2) -
        c / e * ((bbImpl * uniformPointsSucc - a * dbImpl) / bbImpl ^ 2) =
      (denomInProof_4 - a * supportEqUpdate - uniformPointsSucc * c) / (bbImpl * e) -
        (a * c) * (denomInProof_2 - bbImpl * de - dbImpl * e) / ((bbImpl * e) * (bbImpl * e)) := by
  field_simp
  ring

theorem algebraMapBound_19 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (x : hcoordEachInl p) (X H : (intermediateFieldInProof_13 p)[X]) :
    w (x * (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (X * H)) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b H) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b X) * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) ≤
      w (p : hcoordEachInl p) *
        w (x * (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) := by
  have hm := intermediateFieldLeLog_5 l hl b s k X H
  simp only [← hw, map_sub, map_mul] at hm
  rw [logIdentity_196 b s k w hw, map_mul, map_mul]
  calc _ ≤ w x * (mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 *
        (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X) *
          w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (w) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X)]
      exact mul_left_comm _ _ _

theorem algebraMapLeMax {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (X H : (intermediateFieldInProof_13 p)[X]) :
    w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (X + H)) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b X) - algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b H)) ≤
      w (p : hcoordEachInl p) * max (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X))
        (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) := by
  have ha := intermediateFieldLeLog_2 l hl b s k X H
  simp only [← hw, map_sub] at ha
  rwa [logIdentity_196 b s k w hw]

theorem matrixIdentityLeMax_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (g h : hcoordEachInl p) :
    w (matrixIdentity_10 l b (g + h) - matrixIdentity_10 l b g - matrixIdentity_10 l b h) ≤
      w (p : hcoordEachInl p) * max (w g) (w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hB
  have hEImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := matrixIdentityLeAlgebraMap l hl b s k w hw (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : matrixIdentity_10 l b (g + h) - matrixIdentity_10 l b g - matrixIdentity_10 l b h =
      -(algebraMapIntermediateField_6 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - matrixIdentity_10 l b (g + h)) +
        (algebraMapIntermediateField_6 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          algebraMapIntermediateField_6 l b g.num g.denom - algebraMapIntermediateField_6 l b h.num h.denom) := by
    rw [matrixIdentityEqNum_2 l b g, matrixIdentityEqNum_2 l b h]; ring
  rw [e]
  have hmax : w (g + h) ≤ max (w g) (w h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [algebraMapIntermediateField_6]
  rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.denom h.denom,
    map_add (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.denom,
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) h.num g.denom,
    powEqAdd_30 _ _ _ _ _ _ _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (g.num * h.denom)))
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (h.num * g.denom))) _ hB' hEImpl]
  have hMulIdentity_13 : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom /
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have houseInProof_9 : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom /
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := algebraMapLeMax l hl b s k w hw (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.denom,
      map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) h.num g.denom] at ha
    exact maxBound_187 _ _ _ _ _ _ _ _ ha hMulIdentity_13 houseInProof_9
  · have hm := algebraMapBound_19 l hl b s k w hw 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (addSubmonoidInProof_4 _ _ _ _ _ _ hm hMulIdentity_13).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := algebraMapBound_19 l hl b s k w hw 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (addSubmonoidInProof_4 _ _ _ _ _ _ hm houseInProof_9).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := algebraMapBound_19 l hl b s k w hw
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom +
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) g.denom h.denom
    refine (addSubmonoidInProof_4 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem matrixIdentityLeMul_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (g h : hcoordEachInl p) :
    w (matrixIdentity_10 l b (g * h) - g * matrixIdentity_10 l b h - h * matrixIdentity_10 l b g) ≤
      w (p : hcoordEachInl p) * (w g * w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hB
  have hEImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom ≠ 0 := by simpa using hE
  have hprodImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.num * h.num) /
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := matrixIdentityLeAlgebraMap l hl b s k w hw (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [hprodImpl] at hR
  rw [← Valuation.map_mul (w) g h]
  have e : matrixIdentity_10 l b (g * h) - g * matrixIdentity_10 l b h - h * matrixIdentity_10 l b g =
      -(algebraMapIntermediateField_6 l b (g.num * h.num) (g.denom * h.denom) - matrixIdentity_10 l b (g * h)) +
        (algebraMapIntermediateField_6 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom *
            algebraMapIntermediateField_6 l b h.num h.denom -
          algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom *
            algebraMapIntermediateField_6 l b g.num g.denom) := by
    rw [hg, hh, matrixIdentityEqNum_2 l b g, matrixIdentityEqNum_2 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [algebraMapIntermediateField_6]
  rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.denom h.denom,
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.num,
    powEqMul_75 _ _ _ _ _ _ _ _ _ _ hB' hEImpl]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := algebraMapBound_19 l hl b s k w hw 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine addSubmonoidInProof_4 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := algebraMapBound_19 l hl b s k w hw
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num) g.denom h.denom
    refine addSubmonoidInProof_4 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem matrixIdentityLeMul_4 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) :
    w (matrixIdentity_10 l b (p : hcoordEachInl p) - p) ≤
      w (p : hcoordEachInl p) * w (p : hcoordEachInl p) := by
  have hp0 : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) 1 =
      (p : hcoordEachInl p) := by simp
  have hR := matrixIdentityLeAlgebraMap l hl b s k w hw (C (p : intermediateFieldInProof_13 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : algebraMapIntermediateField_6 l b (C (p : intermediateFieldInProof_13 p)) 1 - (p : hcoordEachInl p) =
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C ((p : intermediateFieldInProof_13 p) * (l p - 1 - l 1))) := by
    unfold algebraMapIntermediateField_6
    rw [← C_1, intermediateFieldEqMul_3, intermediateFieldEqMul_3]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : matrixIdentity_10 l b (p : hcoordEachInl p) - p =
      -(algebraMapIntermediateField_6 l b (C (p : intermediateFieldInProof_13 p)) 1 - matrixIdentity_10 l b (p : hcoordEachInl p)) +
        (algebraMapIntermediateField_6 l b (C (p : intermediateFieldInProof_13 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, hw, logIdentity_196 b s k w hw]
  have h1 : ‖l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (normLeMax_26 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : intermediateFieldInProof_13 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [inrLeValuation, ex]
  rw [logIdentity_224 b _ s k he]
  have hb : ‖(p : intermediateFieldInProof_13 p) * (l p - 1 - l 1)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * ‖(p : intermediateFieldInProof_13 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using logBound_630 s k 0 _ _ he hp0 hb

theorem matrixIdentity_994 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) : IsHomogeneousSubalgebraCondition p (w) (matrixIdentity_10 l b) :=
  ⟨matrixIdentityLeMax_2 l hl b s k w hw, matrixIdentityLeMul_2 l hl b s k w hw, matrixIdentityLeMul_4 l hl b s k w hw⟩


end singleIdentityFderiv

namespace singleIdentityFderiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem nonZeroDivisorsLeSubmonoid {z : F} (hz : Transcendental (PadicAlgCl p) z) :
    nonZeroDivisors (PadicAlgCl p)[X] ≤
      Submonoid.comap (aeval (R := PadicAlgCl p) z) (nonZeroDivisors F) := by
  intro P hP
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hP0 (transcendental_iff.mp hz P h0)

def padicAlgCl_2 {z : F} (hz : Transcendental (PadicAlgCl p) z) : hcoordEachInl p →ₐ[PadicAlgCl p] F :=
  RatFunc.liftAlgHom (aeval z) (nonZeroDivisorsLeSubmonoid hz)

theorem algebraMapEqAeval_30 {z : F} (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    padicAlgCl_2 hz (algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) P) = aeval z P := by
  have := RatFunc.liftAlgHom_apply_div (aeval z) (nonZeroDivisorsLeSubmonoid hz) P 1
  simpa [padicAlgCl_2] using this

theorem comapToRingHom_4 {l : PadicAlgCl p → PadicAlgCl p} (hl : MaxCondition_5 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (hz : Transcendental (PadicAlgCl p) z) {a ρ : PadicAlgCl p}
    (hA : IntegralIdentityLogCondition c a ρ) :
    IsHomogeneousSubalgebraCondition p ((H.v a ρ).comap (padicAlgCl_2 hz).toRingHom) (matrixIdentity_10 l a) :=
  matrixIdentity_994 p l hl a (Real.log ‖ρ‖) 0 _ (fun P => by
    rw [Valuation.comap_apply]
    exact (congrArg (H.v a ρ) (algebraMapEqAeval_30 hz P)).trans (mvPolynomialLePow_4 H hA P))

end singleIdentityFderiv

namespace singleIdentityFderiv

theorem mulStrictBound_11 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))


def supportSup_11 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeffLeSupportSup {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ supportSup_11 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem supportSupNeZero {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : supportSup_11 φ g P ≠ 0 := by
  intro h
  have h1 := coeffLeSupportSup φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem supportSupEqZero_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    supportSup_11 φ g 0 = 0 := by
  simp only [supportSup_11, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeffEqSupportSup_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = supportSup_11 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < supportSup_11 φ g P := by
  obtain ⟨n0, hn0Impl, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = supportSup_11 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨hn0Impl, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeffLeSupportSup φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact supportSupNeZero φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem supportSupLeMax {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    supportSup_11 φ g (P + Q) ≤ max (supportSup_11 φ g P) (supportSup_11 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeffLeSupportSup φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeffLeSupportSup φ g P n).trans (le_max_left _ _)

theorem supportSupBound_7 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    supportSup_11 φ g (P * Q) ≤ supportSup_11 φ g P * supportSup_11 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeffLeSupportSup φ g P x.1) (coeffLeSupportSup φ g Q x.2)

theorem supportSupIdentity_4 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    supportSup_11 φ g (P * Q) = supportSup_11 φ g P * supportSup_11 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, supportSupEqZero_2]
  by_cases hQ : Q = 0
  · simp [hQ, supportSupEqZero_2]
  refine le_antisymm (supportSupBound_7 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeffEqSupportSup_2 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeffEqSupportSup_2 φ hg Q hQ
  have hA := supportSupNeZero φ hg hP
  have hB := supportSupNeZero φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have hprodImpl : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, hprodImpl, hs, hprodImpl, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact mulStrictBound_11 (hi' _ h) (coeffLeSupportSup φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (supportSup_11 φ g P)]
      exact mulStrictBound_11 (hj' _ (by omega)) (coeffLeSupportSup φ g P _) hA
  calc supportSup_11 φ g P * supportSup_11 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, hprodImpl, hi, hj]
    _ ≤ supportSup_11 φ g (P * Q) := coeffLeSupportSup φ g _ _

def valuationInProof_66 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := supportSup_11 φ g
  map_zero' := supportSupEqZero_2 φ g
  map_one' := by
    show supportSup_11 φ g 1 = 1
    rw [supportSup_11, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := supportSupIdentity_4 φ hg
  map_add_le_max' := supportSupLeMax φ g


end singleIdentityFderiv

namespace singleIdentityFderiv

def tendstoGtCoeff {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (A : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) : (hcoordEachInl p)[X] :=
  MvPolynomial.aeval ![Polynomial.C (RatFunc.X : hcoordEachInl p),
    Polynomial.C (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c / RatFunc.X), Polynomial.X] A

def diagonalEqSubmoduleZMod {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (j : hcoordEachInl p →+* F) (δ0 : hcoordEachInl p → hcoordEachInl p)
    (η s : F) (E : (hcoordEachInl p)[X]) : F :=
  (E.sum fun n e => j (δ0 e) * η ^ n) + (derivative E).eval₂ j η * s

structure ValuationMaxNAddPadicAlgClData (p : ℕ) {F S : Type} [Field F] [CommRing S] (w : Valuation F Γ)
    (ev : S →+* F) (N : S → Γ) (Δ : S → F) : Prop where
  evalLeUniv_2 : ∀ E, w (ev E) ≤ N E
  mulIdentity_95 : N 0 = 0
  hSubLeMax : ∀ E G, N (E - G) ≤ max (N E) (N G)
  N_add : ∀ E G, N (E + G) ≤ max (N E) (N G)
  hMulIdentity_9 : ∀ E G, N (E * G) = N E * N G
  add : ∀ E G, w (Δ (E + G) - Δ E - Δ G) ≤ w (p : F) * max (N E) (N G)
  mul : ∀ E G, w (Δ (E * G) - ev E * Δ G - ev G * Δ E) ≤ w (p : F) * (N E * N G)
  ker : ∀ E, ev E = 0 → w (Δ E) ≤ w (p : F) * N E

def matrixInProof_4 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F) (E E' : S) : F :=
  (ev E' * Δ E - ev E * Δ E') / ev E' ^ 2

theorem supportSupIdentity_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (e : R) : supportSup_11 φ 1 (Polynomial.C e) = φ e := by
  by_cases he : e = 0
  · rw [he, map_zero, supportSupEqZero_2, φ.map_zero]
  · rw [supportSup_11, Polynomial.support_C he, Finset.sup_singleton]
    simp

namespace freeInvDiv

theorem algebraMapIdentity_301 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {α : PadicAlgCl p} (hα : subalgebraInProof c α) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u α (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u α (z - algebraMap (PadicAlgCl p) F α) < 1 := by
  obtain ⟨⟨hlg, subgroupZMod_3⟩, h1⟩ := H.place α hα
  have one : (1 : Γ) = mk 0 0 := rfl
  constructor
  · intro t ht
    have hNeInProof : H.u α (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; simpa using ht
    rw [multiplicativeIdentity hNeInProof, hlg, subgroupZMod_3, one, neg_zero]
  · have hNeInProof : H.u α (z - algebraMap (PadicAlgCl p) F α) ≠ 0 := by
      intro h; rw [h] at h1; simp [primrecSucc] at h1
    rw [multiplicativeIdentity hNeInProof, hlg, h1, one]
    refine lt_of_not_ge fun h => ?_
    rw [lieEqFinrank] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega

theorem padicAlgClNeZero_4 {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    (1 + t : PadicAlgCl p) ≠ 0 := by
  intro e
  have : t = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

theorem aevalEqOne_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (hz : Transcendental (PadicAlgCl p) z) (H : submoduleInProof_22 D z c) (g : F) (hg : g ≠ 0) :
    ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (g * aeval z Q / aeval z P) = 1) ∧
      ∀ a, subalgebraInProof c a → H.u a (g * aeval z Q / aeval z P) = 1 := by
  obtain ⟨P, Q, hvImpl, hu⟩ := H.split g hg
  have key : ∀ h : F, (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (h - 1) < 1) →
      (∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        H.u a (h - 1 - algebraMap (PadicAlgCl p) F t) < 1) →
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ h = 1) ∧ ∀ a, subalgebraInProof c a → H.u a h = 1 := by
    intro h hvImpl hu
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · have := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1) (y := h)
        (by rw [map_one]; exact hvImpl a ρ hA)
      simpa using this
    · obtain ⟨t, ht, htu⟩ := hu a ha
      have hvalImpl := (algebraMapIdentity_301 H ha).1 _ (padicAlgClNeZero_4 ht)
      have e : h - algebraMap (PadicAlgCl p) F (1 + t)
          = h - 1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add, map_one]; ring
      rw [← hvalImpl]
      exact Valuation.map_eq_of_sub_lt _ (by rw [e, hvalImpl]; exact htu)
  by_cases hPQ : P ≠ 0 ∧ Q ≠ 0
  · obtain ⟨hP, hQ⟩ := hPQ
    have hd : gcd P Q ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ gcd_dvd_right P Q))
    have ePImpl : P = gcd P Q * (P / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
    have eQImpl : Q = gcd P Q * (Q / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
    have hP' : P / gcd P Q ≠ 0 := fun h => hP (by rw [ePImpl, h, mul_zero])
    have hQ' : Q / gcd P Q ≠ 0 := fun h => hQ (by rw [eQImpl, h, mul_zero])
    have hDistStrictBound : aeval z (gcd P Q) ≠ 0 := fun h => hz ⟨_, hd, h⟩
    have statement_eq_proof_type : g * aeval z (Q / gcd P Q) / aeval z (P / gcd P Q)
        = g * aeval z Q / aeval z P := by
      have depInProof_5 : aeval z P = aeval z (gcd P Q) * aeval z (P / gcd P Q) := by
        rw [← map_mul, ← ePImpl]
      have aQ : aeval z Q = aeval z (gcd P Q) * aeval z (Q / gcd P Q) := by
        rw [← map_mul, ← eQImpl]
      rw [depInProof_5, aQ, mul_left_comm, mul_div_mul_left _ _ hDistStrictBound]
    refine ⟨P / gcd P Q, Q / gcd P Q, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
    rw [statement_eq_proof_type]
    exact key _ hvImpl hu
  · refine ⟨1, 1, isCoprime_one_left, one_ne_zero, one_ne_zero, ?_⟩
    have h0 : g * aeval z Q / aeval z P = 0 := by
      rcases not_and_or.mp hPQ with h | h <;> simp [not_not.mp h]
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · exfalso
      have := hvImpl a ρ hA
      rw [h0, zero_sub, Valuation.map_neg, map_one] at this
      exact lt_irrefl _ this
    · exfalso
      obtain ⟨t, ht, htu⟩ := hu a ha
      have hvalImpl := (algebraMapIdentity_301 H ha).1 _ (padicAlgClNeZero_4 ht)
      have e : (0 : F) - 1 - algebraMap (PadicAlgCl p) F t
          = -algebraMap (PadicAlgCl p) F (1 + t) := by
        rw [map_add, map_one]; ring
      rw [h0, e, Valuation.map_neg, hvalImpl] at htu
      exact lt_irrefl _ htu

theorem coeffLeOne_17 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A * B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem coeffLeOne_10 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A + B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA m) (hB m))

theorem coeffEqOne_13 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) :
    ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq, hA, hB, one_mul]

theorem mulMemDetLog_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ detLog z c η) (hb : b ∈ detLog z c η) : a * b ∈ detLog z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', hB0', rfl⟩ := hb
  refine ⟨A * A', B * B', coeffLeOne_17 hA hA', coeffLeOne_17 hB hB',
    coeffEqOne_13 hB0 hB0', ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem addMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ detLog z c η) (hb : b ∈ detLog z c η) : a + b ∈ detLog z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', hB0', rfl⟩ := hb
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = 0
  · rw [h1, div_zero, zero_add]; exact ⟨A', B', hA', hB', hB0', rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B' = 0
  · rw [h2, div_zero, add_zero]; exact ⟨A, B, hA, hB, hB0, rfl⟩
  refine ⟨A * B' + B * A', B * B', coeffLeOne_10 (coeffLeOne_17 hA hB')
    (coeffLeOne_17 hB hA'), coeffLeOne_17 hB hB',
    coeffEqOne_13 hB0 hB0', ?_⟩
  rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]

theorem mvPolynomialMemDetLog_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ detLog z c η := by
  refine ⟨A, 1, hA, fun m => ?_, by rw [MvPolynomial.coeff_zero_one, norm_one],
    by rw [map_one, div_one]⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem algebraMapMemDetLog_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p)
    (ht : ‖t‖ ≤ 1) : algebraMap (PadicAlgCl p) F t ∈ detLog z c η := by
  have h := mvPolynomialMemDetLog_2 (z := z) (c := c) (η := η) (MvPolynomial.C t) fun m => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp [ht]
  rwa [MvPolynomial.aeval_C] at h

theorem zMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : z ∈ detLog z c η := by
  have h := mvPolynomialMemDetLog_2 (z := z) (c := c) (η := η) (MvPolynomial.X 0) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem detLogMembership_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : η ∈ detLog z c η := by
  have h := mvPolynomialMemDetLog_2 (z := z) (c := c) (η := η) (MvPolynomial.X 2) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem algebraMapMemDetLog_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (α : PadicAlgCl p)
    (hα : ‖α‖ ≤ 1) : z - algebraMap (PadicAlgCl p) F α ∈ detLog z c η := by
  rw [sub_eq_add_neg, ← map_neg]
  exact addMemDetLog zMemDetLog
    (algebraMapMemDetLog_5 _ (by rwa [norm_neg]))

theorem algebraMapMemDetLog_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {s : List (PadicAlgCl p)}
    (hs : ∀ α ∈ s, subalgebraInProof c α) :
    (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ∈ detLog z c η := by
  induction s with
  | nil =>
    have h := algebraMapMemDetLog_5 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
    simpa using h
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    exact mulMemDetLog_2 (algebraMapMemDetLog_9 a (hs a (by simp)).1.le)
      (ih fun α h => hs α (by simp [h]))

theorem mvPolynomialEqOne_19 {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) (i : Fin 3)
    (hb : ‖b‖ ≤ 1) :
    (∀ m, ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff m‖ ≤ 1) ∧
      ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff 0‖ = 1 := by
  constructor
  · intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X']
    split_ifs with h0 h1 h1
    · subst h0; exact absurd h1 (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp
    · simpa using hb
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X', if_pos rfl, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp

def PadicAlgClSubalgebraCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (η : F) (x : F) : Prop :=
  ∃ (C : PadicAlgCl p) (s : List (PadicAlgCl p)), C ≠ 0 ∧ (∀ α ∈ s, subalgebraInProof c α) ∧
    algebraMap (PadicAlgCl p) F C * (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x
      ∈ detLog z c η

theorem oneNeZeroInProof_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x : F}
    (hx : x ∈ detLog z c η) : PadicAlgClSubalgebraCondition z c η x :=
  ⟨1, [], one_ne_zero, by simp, by simpa using hx⟩

theorem algebraMapPadicAlgCl_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p) :
    PadicAlgClSubalgebraCondition z c η (algebraMap (PadicAlgCl p) F t) := by
  by_cases ht : t = 0
  · subst ht
    exact oneNeZeroInProof_9 (algebraMapMemDetLog_5 0 (by simp))
  refine ⟨t⁻¹, [], inv_ne_zero ht, by simp, ?_⟩
  rw [List.map_nil, List.prod_nil, mul_one, ← map_mul, inv_mul_cancel₀ ht]
  exact algebraMapMemDetLog_5 1 (by simp)

theorem hCHs_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : PadicAlgClSubalgebraCondition z c η x) (hy : PadicAlgClSubalgebraCondition z c η y) :
    PadicAlgClSubalgebraCondition z c η (x * y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  refine ⟨C * C', s ++ s', mul_ne_zero hC hC',
    fun α h => (List.mem_append.mp h).elim (hs α) (hs' α), ?_⟩
  rw [List.map_append, List.prod_append, map_mul]
  convert mulMemDetLog_2 hx hy using 1
  ring

theorem hCHs {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : PadicAlgClSubalgebraCondition z c η x) (hy : PadicAlgClSubalgebraCondition z c η y) :
    PadicAlgClSubalgebraCondition z c η (x + y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  have hP := algebraMapMemDetLog_7 (z := z) (η := η) hs
  have hP' := algebraMapMemDetLog_7 (z := z) (η := η) hs'
  have hallImpl : ∀ α ∈ s ++ s', subalgebraInProof c α := fun α h => (List.mem_append.mp h).elim (hs α) (hs' α)
  rcases le_total ‖C‖ ‖C'‖ with h | h
  · refine ⟨C, s ++ s', hC, hallImpl, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C / C') * algebraMap (PadicAlgCl p) F C' =
        algebraMap (PadicAlgCl p) F C := by rw [← map_mul, div_mul_cancel₀ _ hC']
    have hq : ‖C / C'‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert addMemDetLog (mulMemDetLog_2 (mulMemDetLog_2
      (algebraMapMemDetLog_5 _ hq) hP) hy) (mulMemDetLog_2 hP' hx) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * y)) * hcc
  · refine ⟨C', s ++ s', hC', hallImpl, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C' / C) * algebraMap (PadicAlgCl p) F C =
        algebraMap (PadicAlgCl p) F C' := by rw [← map_mul, div_mul_cancel₀ _ hC]
    have hq : ‖C' / C‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert addMemDetLog (mulMemDetLog_2 (mulMemDetLog_2
      (algebraMapMemDetLog_5 _ hq) hP') hx) (mulMemDetLog_2 hP hy) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x)) * hcc

theorem algebraMapPadicAlgCl_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (hz : Transcendental (PadicAlgCl p) z) (β : PadicAlgCl p) :
    PadicAlgClSubalgebraCondition z c η (z - algebraMap (PadicAlgCl p) F β)⁻¹ := by
  have hNeInProof : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz0Impl : z ≠ 0 := by simpa using hNeInProof 0
  by_cases hIn : subalgebraInProof c β
  · refine ⟨1, [β], one_ne_zero, by simpa using hIn, ?_⟩
    rw [List.map_singleton, List.prod_singleton, map_one, one_mul, mul_inv_cancel₀ (hNeInProof β)]
    simpa using algebraMapMemDetLog_5 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
  by_cases hb : 1 ≤ ‖β‖
  · have hβ : β ≠ 0 := by rintro rfl; rw [norm_zero] at hb; linarith
    have hβ' : algebraMap (PadicAlgCl p) F β ≠ 0 := (_root_.map_ne_zero _).mpr hβ
    refine ⟨-β, [], neg_ne_zero.mpr hβ, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvPolynomialEqOne_19 β⁻¹ 0
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hb)
    refine ⟨1, 1 - MvPolynomial.C β⁻¹ * MvPolynomial.X 0, fun m => ?_, hu, hu0, ?_⟩
    · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · have hd : 1 - (algebraMap (PadicAlgCl p) F β)⁻¹ * z =
          -(algebraMap (PadicAlgCl p) F β)⁻¹ * (z - algebraMap (PadicAlgCl p) F β) := by
        field_simp; ring
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_inv₀, map_neg, List.map_nil, List.prod_nil, Matrix.cons_val_zero]
      rw [hd]
      field_simp
  · have hlt : ‖β‖ < 1 := lt_of_not_ge hb
    have hc0 : c ≠ 0 := by rintro rfl; exact hIn ⟨hlt, Or.inl rfl⟩
    have hCStrictBound : ‖β‖ ≤ ‖c‖ := le_of_not_gt fun h => hIn ⟨hlt, Or.inr h⟩
    have hc' : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    refine ⟨c, [], hc0, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvPolynomialEqOne_19 (β / c) 1
      (by rw [norm_div]; exact div_le_one_of_le₀ hCStrictBound (norm_nonneg _))
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.C (β / c) * MvPolynomial.X 1, fun m => ?_, hu,
      hu0, ?_⟩
    · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · have hd : 1 - algebraMap (PadicAlgCl p) F β / algebraMap (PadicAlgCl p) F c *
          (algebraMap (PadicAlgCl p) F c / z) = (z - algebraMap (PadicAlgCl p) F β) / z := by
        field_simp
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_div₀, List.map_nil, List.prod_nil, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd]
      field_simp [hNeInProof β]

theorem mvPolynomialNeZero_65 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]).coeff 1
      ≠ 0 := by
  intro h0
  have hNeInProof : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz0Impl : z ≠ 0 := by simpa using hNeInProof 0
  set w := algebraMap (PadicAlgCl p) F c / z with hw
  set S1 := Φ.support.filter (fun m => m 2 = 1) with hS1
  have hcoefImpl : (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 =
      1 - ∑ m ∈ S1, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, hS1, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    have e : (algebraMap (PadicAlgCl p) F[X]) (Φ.coeff m) *
        (![C z, C w, X] 0 ^ m 0 * ![C z, C w, X] 1 ^ m 1 * ![C z, C w, X] 2 ^ m 2) =
        C (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) * X ^ m 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m 2 = 1
    · rw [if_pos hm.symm, if_pos hm]
    · rw [if_neg (Ne.symm hm), if_neg hm]
  rw [hcoefImpl, sub_eq_zero] at h0
  set N := S1.sup fun m => m 1 with hN
  have hQ : ∀ m ∈ S1, z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) =
      Polynomial.aeval z
        (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) := by
    intro m hm
    have hle : m 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hm
    have integerInProof_16 : z ^ N = z ^ (N - m 1) * z ^ m 1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [integerInProof_16, hw, div_pow, pow_add]
    field_simp
  have hzeroImpl : Polynomial.aeval z (X ^ N - ∑ m ∈ S1, C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, ← Finset.sum_congr rfl hQ,
      ← Finset.mul_sum, ← h0, mul_one, sub_self]
  have aevalEqEvalEval := (transcendental_iff.mp hE.free) _ hzeroImpl
  have cardInProof_126 := Polynomial.ext_iff.mp aevalEqEvalEval N
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, sub_eq_zero] at cardInProof_126
  simp only [Polynomial.coeff_C_mul_X_pow] at cardInProof_126
  have hlt : ‖∑ m ∈ S1, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S1.eq_empty_or_nonempty with he | hne1
    · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le S1
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    have hi' := hi hne1
    refine lt_of_le_of_lt hle ?_
    have hi2Impl : i 2 = 1 := (Finset.mem_filter.mp hi').2
    split_ifs with hNi
    · have hle' : i 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hi'
      have h01Impl : i 0 = i 1 := by omega
      rw [norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (i 1) with h1 | h1
      · have hs : i = Finsupp.single 2 1 := by
          ext j; fin_cases j <;> simp [h1, h01Impl, hi2Impl]
        rw [h1, pow_zero, mul_one, hs]
        exact hE.one
      · exact mul_lt_one_of_nonneg_of_lt_one_right (hE.int i) (pow_nonneg (norm_nonneg _) _)
          (pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne')
    · rw [norm_zero]; exact zero_lt_one
  rw [← cardInProof_126, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem detLogNeSubalgebra {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (x : F) :
    ∃ (n : F) (C : PadicAlgCl p) (s : List (PadicAlgCl p)), n ∈ detLog z c η ∧ C ≠ 0 ∧
      (∀ α ∈ s, subalgebraInProof c α) ∧
      x = n / (algebraMap (PadicAlgCl p) F C *
        (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) := by
  have hz := hE.free
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {x | PadicAlgClSubalgebraCondition z c η x}
      mul_mem' := fun ha hb => hCHs_2 ha hb
      add_mem' := fun ha hb => hCHs ha hb
      algebraMap_mem' := fun t => algebraMapPadicAlgCl_7 t }
  have hCoeffMemS : z ∈ S := oneNeZeroInProof_9 zMemDetLog
  have aevalEqEvalEval : ∀ P : (PadicAlgCl p)[X], Polynomial.aeval z P ∈ S := fun P =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hCoeffMemS)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hinv : ∀ Q : (PadicAlgCl p)[X], (Polynomial.aeval z Q)⁻¹ ∈ S := by
    intro Q
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, Polynomial.aeval_X, mul_inv]
    rw [← Multiset.prod_map_inv]
    refine S.mul_mem ?_ (Subalgebra.multiset_prod_mem _ fun y hy => ?_)
    · rw [← map_inv₀]; exact S.algebraMap_mem _
    · obtain ⟨β, -, rfl⟩ := Multiset.mem_map.mp hy
      exact algebraMapPadicAlgCl_8 hz β
  have hValuationIdentity_8 : ∀ y ∈ (PadicAlgCl p)⟮z⟯, y ∈ S := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact S.mul_mem (aevalEqEvalEval r) (hinv s)
  have hdegImpl := Polynomial.le_natDegree_of_ne_zero (mvPolynomialNeZero_65 hE)
  rw [hE.least] at hdegImpl
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos hdegImpl
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := (IsIntegral.of_finite _ η).isAlgebraic
  have hx1 : x ∈ IntermediateField.restrictScalars (PadicAlgCl p) ((PadicAlgCl p)⟮z⟯⟮η⟯) := by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hE.gen]; trivial
  have hx2 : x ∈ ((PadicAlgCl p)⟮z⟯⟮η⟯).toSubalgebra := hx1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx2
  let S' : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { S.toSubsemiring with algebraMap_mem' := fun r => hValuationIdentity_8 r r.2 }
  have hSBound_7 : η ∈ S' := oneNeZeroInProof_9 detLogMembership_6
  obtain ⟨C, s, hC, hs, hn⟩ : PadicAlgClSubalgebraCondition z c η x :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hSBound_7) hx2
  have hNeInProof : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  refine ⟨_, C, s, hn, hC, hs, (mul_div_cancel_left₀ x (mul_ne_zero
    ((_root_.map_ne_zero _).mpr hC) (List.prod_ne_zero fun h => ?_))).symm⟩
  obtain ⟨α, -, hα⟩ := List.mem_map.mp h
  exact hNeInProof α hα

theorem mvPolynomialIdentity_460 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (q : Fin 3 → R) :
    ∃ (c : R) (S : Fin 3 → MvPolynomial (Fin 3) R),
      A = MvPolynomial.C c + ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ∀ i, (S i).coeff 0 - A.coeff (Finsupp.single i 1) ∈ Ideal.span (Set.range q) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, by simp, fun i => ?_⟩
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add A B hA hB =>
    obtain ⟨c, S, hS, hc⟩ := hA
    obtain ⟨d, T, hT, hd⟩ := hB
    refine ⟨c + d, S + T, ?_, fun i => ?_⟩
    · rw [Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, mul_add]),
        Finset.sum_add_distrib, map_add]
      conv_lhs => rw [hS, hT]
      ring
    · have h := Ideal.add_mem _ (hc i) (hd i)
      convert h using 1
      simp only [Pi.add_apply, MvPolynomial.coeff_add]
      ring
  | mul_X A j hA =>
    obtain ⟨c, S, hS, hc⟩ := hA
    refine ⟨c * q j, fun i => S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0,
      ?_, fun i => ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have e : ∀ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * (S i * MvPolynomial.X j) =
          (MvPolynomial.X i - MvPolynomial.C (q i)) * S i * MvPolynomial.X j :=
        fun i => (mul_assoc _ _ _).symm
      simp only [e, ← Finset.sum_mul]
      conv_lhs => rw [hS]
      rw [map_mul]
      ring
    · by_cases hij : i = j
      · subst hij
        have h0 := congrArg MvPolynomial.constantCoeff hS
        simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.constantCoeff_C,
          MvPolynomial.constantCoeff_X] at h0
        have key : c - A.coeff 0 = ∑ x, q x * MvPolynomial.constantCoeff (S x) := by
          rw [← MvPolynomial.constantCoeff_eq, h0]
          simp only [zero_sub, neg_mul, Finset.sum_neg_distrib]
          ring
        have e : (S i * MvPolynomial.X i + if i = i then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X i).coeff (Finsupp.single i 1) = c - A.coeff 0 := by
          rw [if_pos rfl, MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X',
            MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C]
          simp
        rw [e, key]
        exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, rfl⟩)
      · have e : (S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X j).coeff (Finsupp.single i 1) = 0 := by
          rw [if_neg hij, add_zero, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          simp only [Finsupp.mem_support_iff, Finsupp.single_apply]
          simp [hij]
        rw [e]
        exact zero_mem _

theorem coeffStrictBound {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∃ S : Fin 3 → MvPolynomial (Fin 3) (PadicAlgCl p), (∀ i m, ‖(S i).coeff m‖ ≤ 1) ∧
      A = MvPolynomial.C (MvPolynomial.eval q A) +
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ((∀ i, ‖q i‖ < 1) → ∀ i, ‖(S i).coeff 0 - A.coeff (Finsupp.single i 1)‖ < 1) := by
  classical
  set R := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer with hR
  have placeCondition_2 : ∀ x : PadicAlgCl p, x ∈ R ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hR, Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  let f : R →+* PadicAlgCl p := R.subtype
  let A' : MvPolynomial (Fin 3) R :=
    ∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, (placeCondition_2 _).2 (hA m)⟩
  have hA' : MvPolynomial.map f A' = A := by
    simp only [A', map_sum, MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff A
  let q' : Fin 3 → R := fun i => ⟨q i, (placeCondition_2 _).2 (hq i)⟩
  obtain ⟨c, S', hS, hc⟩ := mvPolynomialIdentity_460 A' q'
  have hmapImpl := congrArg (MvPolynomial.map f) hS
  simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    hA'] at hmapImpl
  have hq' : ∀ i, f (q' i) = q i := fun _ => rfl
  simp only [hq'] at hmapImpl
  have logHeightLeFinrank : MvPolynomial.eval q A = f c := by
    conv_lhs => rw [hmapImpl]
    simp
  refine ⟨fun i => MvPolynomial.map f (S' i), fun i m => ?_, ?_, fun hlt i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (placeCondition_2 _).1 ((S' i).coeff m).2
  · rw [logHeightLeFinrank]
    exact hmapImpl
  · have e : (MvPolynomial.map f (S' i)).coeff 0 - A.coeff (Finsupp.single i 1) =
        f ((S' i).coeff 0 - A'.coeff (Finsupp.single i 1)) := by
      rw [map_sub, ← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, hA']
    rw [e]
    have key : ∀ x ∈ Ideal.span (Set.range q'), ‖f x‖ < 1 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact hlt j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((placeCondition_2 _).1 a.2)).trans_lt hx
    exact key _ (hc i)

theorem coeffLeOne_9 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine sumLeR_5 _ _ 1 zero_le_one fun y _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hP y.1) (hQ y.2) (norm_nonneg _) zero_le_one

theorem coeffLeOne_6 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 :=
  fun m => by rw [MvPolynomial.coeff_add]; exact (normLeMax_26 _ _).trans (max_le (hP m) (hQ m))

theorem coeffLeOne_11 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 :=
  fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (normLeMax_26 _ _).trans (max_le (hP m) (by rw [norm_neg]; exact hQ m))

theorem mvPolynomialLeOne_35 {p : ℕ} [Fact p.Prime] {e : PadicAlgCl p} (he : ‖e‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C e : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [he]

theorem mvPolynomialLeOne_31 {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs <;> simp

theorem normEqOne_43 {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p} (hs : ‖s‖ < 1) :
    ‖1 - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (normLeMax_26 _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hs.le))
  · by_contra h
    have h2 := normLeMax_26 (1 - s) s
    rw [sub_add_cancel, norm_one] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt (lt_of_not_ge h) hs))

theorem mvPolynomialLtOne {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q P - P.coeff 0‖ < 1 := by
  obtain ⟨S, hS, errInProof_14, -⟩ := coeffStrictBound P q hP fun i => (hq i).le
  have h0 := congrArg MvPolynomial.constantCoeff errInProof_14
  simp only [map_add, map_mul, map_sub, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, Fin.sum_univ_three] at h0
  have e : MvPolynomial.eval q P - P.coeff 0 = q 0 * MvPolynomial.constantCoeff (S 0) +
      q 1 * MvPolynomial.constantCoeff (S 1) + q 2 * MvPolynomial.constantCoeff (S 2) := by
    rw [← MvPolynomial.constantCoeff_eq, h0]; ring
  have t : ∀ i, ‖q i * MvPolynomial.constantCoeff (S i)‖ < 1 := fun i => by
    have := hS i 0
    rw [← MvPolynomial.constantCoeff_eq] at this
    rw [norm_mul]
    nlinarith [norm_nonneg (q i), norm_nonneg (MvPolynomial.constantCoeff (S i)), hq i]
  rw [e]
  exact (normLeMax_26 _ _).trans_lt
    (max_lt ((normLeMax_26 _ _).trans_lt (max_lt (t 0) (t 1))) (t 2))

theorem mvPolynomialLeOne_61 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) : v (MvPolynomial.aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hc a
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hx i)).trans hP

theorem mvPolynomialLtOne_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    v (MvPolynomial.aeval x P - algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)) < 1 := by
  obtain ⟨S, -, errInProof_14, -⟩ := coeffStrictBound P q hP hq
  have h := congrArg (MvPolynomial.aeval x) errInProof_14
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three] at h
  rw [h, add_sub_cancel_left]
  have t : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.aeval x (S i)) < 1 := fun i => by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' (mvPolynomialLeOne_61 v x hc hx _)).trans_lt (hxq i)
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (t 0) (t 1)) (t 2)

theorem mvPolynomialEqOne_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, a ≠ 0 → v (algebraMap (PadicAlgCl p) F a) = 1)
    (hx : ∀ i, v (x i) ≤ 1) (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (hq : ∀ i, ‖q i‖ < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) : v (MvPolynomial.aeval x P) = 1 := by
  have hc' : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have hr := mvPolynomialLtOne_11 v x q hc' hx hxq (fun i => (hq i).le) P hP
  have he := mvPolynomialLtOne P q hP hq
  have hNeInProof : MvPolynomial.eval q P ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, h0] at he; exact lt_irrefl _ he
  have h1 := hc _ hNeInProof
  rw [← sub_add_cancel (MvPolynomial.aeval x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)),
    Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hr), h1]

theorem eNeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) {n : F} (hn : n ∈ detLog z c η) {α : PadicAlgCl p} (hα : subalgebraInProof c α)
    (hu : H.u α n < 1) :
    ∃ e : PadicAlgCl p, e ≠ 0 ∧
      algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) ∈ detLog z c η := by
  classical
  obtain ⟨hcst, hZImpl⟩ := algebraMapIdentity_301 H hα
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  obtain ⟨t, ht, algebraMapInProof_172⟩ := hF.value α hα
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F c / z, η] :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → PadicAlgCl p, q = ![α, c / α, t] := ⟨_, rfl⟩
  rw [← hx] at hu
  have hx0 : x 0 = z := by rw [hx]; rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := by rw [hx]; rfl
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hq0Impl : q 0 = α := by rw [hq]; rfl
  have hq1Impl : q 1 = c / α := by rw [hq]; rfl
  have hq2Impl : q 2 = t := by rw [hq]; rfl
  have oneLeExpExp : η = MvPolynomial.aeval x Φ := by rw [hx]; exact hE.root
  have hZne : z - algebraMap (PadicAlgCl p) F α ≠ 0 := fun h =>
    hE.free ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, by simpa using h⟩
  have hα0 : c ≠ 0 → α ≠ 0 := fun hc0 h => by
    rcases hα.2 with h' | h'
    · exact hc0 h'
    · rw [h, norm_zero] at h'; exact absurd h' (not_lt.mpr (norm_nonneg c))
  obtain ⟨e, he⟩ : ∃ e : PadicAlgCl p, e = if c = 0 then 1 else α := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]; split_ifs with hc0
    · exact one_ne_zero
    · exact hα0 hc0
  have hLtSuccIffIdentity_2 : ‖e‖ ≤ 1 := by
    rw [he]; split_ifs
    · simp
    · exact hα.1.le
  have hNormEqBy_48 : ‖c / α‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hα0 hc0))]
      exact hα.2.resolve_left hc0
  have hqnImpl : ∀ i, ‖q i‖ < 1 := by
    intro i; fin_cases i
    · show ‖q 0‖ < 1; rw [hq0Impl]; exact hα.1
    · show ‖q 1‖ < 1; rw [hq1Impl]; exact hNormEqBy_48
    · show ‖q 2‖ < 1; rw [hq2Impl]; exact ht
  have hqleImpl : ∀ i, ‖q i‖ ≤ 1 := fun i => (hqnImpl i).le
  have hw : algebraMap (PadicAlgCl p) F e * (x 1 - algebraMap (PadicAlgCl p) F (q 1)) =
      -x 1 * (z - algebraMap (PadicAlgCl p) F α) := by
    rw [hx1, hq1Impl, he]
    split_ifs with hc0
    · simp [hc0]
    · have ha : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).mpr (hα0 hc0)
      have hz0Impl : z ≠ 0 := fun h => hE.free ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
      rw [map_div₀]
      field_simp
      ring
  have hcle : ∀ a : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hcst a ha).le
  have hAlgebraMapEqBy_69 : H.u α (x 1 - algebraMap (PadicAlgCl p) F (q 1)) < 1 := by
    by_cases hc0 : c = 0
    · rw [hx1, hq1Impl]; subst hc0; simp
    · have hα' := hα0 hc0
      have hz1Impl : H.u α z = 1 := by
        have e1 := Valuation.map_add_eq_of_lt_right (H.u α)
          (show H.u α (z - algebraMap (PadicAlgCl p) F α) <
            H.u α (algebraMap (PadicAlgCl p) F α) by rw [hcst α hα']; exact hZImpl)
        rwa [sub_add_cancel, hcst α hα'] at e1
      have hw1 : H.u α (x 1) ≤ 1 := by
        rw [hx1, Valuation.map_div, hcst c hc0, hz1Impl, div_one]
      have h := congrArg (H.u α) hw
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, hcst e he0, one_mul] at h
      rw [h]
      exact (mul_le_of_le_one_left' hw1).trans_lt hZImpl
  have hxq : ∀ i, H.u α (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i; fin_cases i
    · show H.u α (x 0 - algebraMap (PadicAlgCl p) F (q 0)) < 1; rw [hx0, hq0Impl]; exact hZImpl
    · exact hAlgebraMapEqBy_69
    · show H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1; rw [hx2, hq2Impl]; exact algebraMapInProof_172
  have hLamIdentity_2 : ∀ i, H.u α (x i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hxq i).le (hcle _))
  have hBuImpl := mvPolynomialEqOne_34 (H.u α) x q hcst hLamIdentity_2 hxq hqnImpl B hB hB0
  have hBDistinct : MvPolynomial.aeval x B ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hBuImpl; exact zero_ne_one hBuImpl
  rw [Valuation.map_div, hBuImpl, div_one] at hu
  have hA0Impl : MvPolynomial.eval q A = 0 := by
    by_contra h
    have h2 := Valuation.map_sub_lt _ hu (mvPolynomialLtOne_11 _ x q hcle hLamIdentity_2 hxq hqleImpl A hA)
    rw [sub_sub_cancel, hcst _ h] at h2
    exact lt_irrefl _ h2
  have hMatrixEqBy_3 : MvPolynomial.eval q Φ = t := by
    have h1 := mvPolynomialLtOne_11 _ x q hcle hLamIdentity_2 hxq hqleImpl Φ hE.int
    rw [← oneLeExpExp] at h1
    have h2 : H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1 := hxq 2
    rw [hx2, hq2Impl] at h2
    have h3 := Valuation.map_sub_lt _ h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    by_contra h
    rw [hcst _ (sub_ne_zero.mpr h)] at h3
    exact lt_irrefl _ h3
  obtain ⟨S, hS, hASImpl, -⟩ := coeffStrictBound A q hA hqleImpl
  obtain ⟨T, hT, hGetIdentity, hT0Impl⟩ := coeffStrictBound Φ q hE.int hqleImpl
  have hT2Impl : ‖(T 2).coeff 0‖ < 1 := by
    have h := hT0Impl hqnImpl 2
    rw [← sub_add_cancel ((T 2).coeff 0) (Φ.coeff (Finsupp.single 2 1))]
    exact (normLeMax_26 _ _).trans_lt (max_lt h hE.one)
  have eA := congrArg (MvPolynomial.aeval x) hASImpl
  have hConeEquivFrame := congrArg (MvPolynomial.aeval x) hGetIdentity
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three, hA0Impl, hMatrixEqBy_3, map_zero, zero_add] at eA hConeEquivFrame
  rw [← oneLeExpExp] at hConeEquivFrame
  rw [hx0, hq0Impl, hx2, hq2Impl] at eA hConeEquivFrame
  have hEncardEqLtOfLeOfLt : ∀ m, ‖(MvPolynomial.C 1 - T 2).coeff m‖ ≤ 1 :=
    coeffLeOne_11 (mvPolynomialLeOne_35 (by simp)) (hT 2)
  have hMvPolynomialIdentity_95 : ‖(MvPolynomial.C 1 - T 2).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl]
    exact normEqOne_43 hT2Impl
  have hUuImpl := mvPolynomialEqOne_34 (H.u α) x q hcst hLamIdentity_2 hxq hqnImpl _ hEncardEqLtOfLeOfLt hMvPolynomialIdentity_95
  have hUne : MvPolynomial.aeval x (MvPolynomial.C 1 - T 2) ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hUuImpl; exact zero_ne_one hUuImpl
  refine ⟨e, he0, (MvPolynomial.C 1 - T 2) *
      (MvPolynomial.C e * S 0 - MvPolynomial.X 1 * S 1) +
      S 2 * (MvPolynomial.C e * T 0 - MvPolynomial.X 1 * T 1),
    B * (MvPolynomial.C 1 - T 2), ?_, coeffLeOne_9 hB hEncardEqLtOfLeOfLt, ?_, ?_⟩
  · exact coeffLeOne_6
      (coeffLeOne_9 hEncardEqLtOfLeOfLt (coeffLeOne_11 (coeffLeOne_9 (mvPolynomialLeOne_35 hLtSuccIffIdentity_2)
        (hS 0)) (coeffLeOne_9 (mvPolynomialLeOne_31 1) (hS 1))))
      (coeffLeOne_9 (hS 2) (coeffLeOne_11 (coeffLeOne_9 (mvPolynomialLeOne_35 hLtSuccIffIdentity_2)
        (hT 0)) (coeffLeOne_9 (mvPolynomialLeOne_31 1) (hT 1))))
  · have h : (B * (MvPolynomial.C 1 - T 2)).coeff 0 =
        B.coeff 0 * (MvPolynomial.C 1 - T 2).coeff 0 :=
      map_mul MvPolynomial.constantCoeff B _
    rw [h, norm_mul, hB0, hMvPolynomialIdentity_95, one_mul]
  · rw [← hx]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at hUne ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero hBDistinct hZne) (mul_ne_zero hBDistinct hUne)]
    linear_combination (MvPolynomial.aeval x B) *
      (algebraMap (PadicAlgCl p) F e * (1 - MvPolynomial.aeval x (T 2)) * eA +
        (1 - MvPolynomial.aeval x (T 2)) * MvPolynomial.aeval x (S 1) * hw +
        algebraMap (PadicAlgCl p) F e * MvPolynomial.aeval x (S 2) * hConeEquivFrame +
        MvPolynomial.aeval x (S 2) * MvPolynomial.aeval x (T 1) * hw)

theorem dMemPow {R : Type} [CommRing R] (I : Ideal R) {Q d y : R} (hQ : Q ∈ I)
    (N : ℕ) (hy : y ∈ I ^ N) (h : (1 - Q) * d = y) : d ∈ I ^ N := by
  have key : ∀ k, k ≤ N → d ∈ I ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hd : d = y + Q * d := by rw [← h]; ring
      rw [hd]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right hk hy) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hQ (ih (by omega))
  exact key N le_rfl

theorem mulMemIdeal_7 {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (c x : R) (h : ∀ N : ℕ, x ∈ Ideal.span {c} ⊔ I ^ N) :
    ∃ r ∈ I, (1 - r) * x ∈ Ideal.span {c} := by
  set J := Ideal.span {c}
  have hmem : (Ideal.Quotient.mk J x : R ⧸ J) ∈
      ⨅ i : ℕ, I ^ i • (⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h i)
    have hx : (Ideal.Quotient.mk J x : R ⧸ J) = b • (1 : R ⧸ J) := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def,
        mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hx]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I _).mp hmem
  refine ⟨r, r.2, ?_⟩
  have h2 : Ideal.Quotient.mk J ((r : R) * x) = Ideal.Quotient.mk J x := by
    rw [map_mul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hr
    exact hr
  have h3 := Ideal.Quotient.eq.mp h2
  have e : (1 - (r : R)) * x = -((r : R) * x - x) := by ring
  rw [e]
  exact J.neg_mem h3

namespace NAddBotIsPrincipalTheory

def subringPadicAlgCl_2 {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem finrankEqPow_2 {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {x : PadicAlgCl p} (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hn : (minpoly ℚ_[p] x).natDegree ≤ finrank ℚ_[p] L := by
    have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : L)
    rwa [IntermediateField.minpoly_eq] at h
  have hpos : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos hn
  have hpowImpl : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hpos.ne']
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, hpowImpl, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

theorem xEqMul_6 {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x y : PadicAlgCl p} (hx : x ∈ subringPadicAlgCl_2 L) (hy : y ∈ subringPadicAlgCl_2 L)
    (h0 : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : ∃ w ∈ subringPadicAlgCl_2 L, x = y * w := by
  refine ⟨x * y⁻¹, ⟨L.mul_mem hx.1 (L.inv_mem hy.1), ?_⟩, by field_simp⟩
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hxy (norm_nonneg _)

theorem isPrincipalIdealRingInProof {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsPrincipalIdealRing (subringPadicAlgCl_2 L) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hN : (finrank ℚ_[p] L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hneg : ∀ (x : subringPadicAlgCl_2 L) (m : ℤ),
      ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m → m ≤ 0 := by
    intro x m hm
    have h1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) x.2.2
    by_contra h
    exact absurd h1 (not_le.mpr (one_lt_zpow₀ hp1 (lt_of_not_ge h)))
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧
      ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, hm⟩ := finrankEqPow_2 L y.2.1 (fun h => hy0 (Subtype.ext h))
    have hle := hneg y m hm
    exact ⟨(-m).toNat, y, hy, hy0, by rw [hm]; congr 1; omega⟩
  obtain ⟨y, hy, hy0, hyk⟩ := Nat.find_spec hex
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := finrankEqPow_2 L x.2.1 (fun h => hx0 (Subtype.ext h))
    have hle := hneg x m hm
    have hminImpl := Nat.find_min' hex (m := (-m).toNat) ⟨x, hx, hx0, by rw [hm]; congr 1; omega⟩
    have hxy : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖ := by
      have h2 : ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial ≤
          ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial := by
        rw [hm, hyk]; exact zpow_le_zpow_right₀ hp1.le (by omega)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN).mp h2
    obtain ⟨w, hw, hxw⟩ := xEqMul_6 L x.2 y.2
      (fun h => hy0 (Subtype.ext h)) hxy
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw, mul_comm])⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy

theorem xEqMul_4 {p : ℕ} [Fact p.Prime] (S : Finset (PadicAlgCl p)) :
    ∃ O : Subring (PadicAlgCl p), IsNoetherianRing O ∧ (∀ s ∈ S, ‖s‖ ≤ 1 → s ∈ O) ∧
      (∀ x ∈ O, ‖x‖ ≤ 1) ∧ ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w := by
  classical
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := isPrincipalIdealRingInProof (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p)))
  refine ⟨subringPadicAlgCl_2 (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))),
    inferInstance, fun s hs h1 => ⟨IntermediateField.subset_adjoin _ _ hs, h1⟩,
    fun x hx => hx.2, fun x hx y hy h0 hxy => xEqMul_6 _ hx hy h0 hxy⟩

theorem prodLtOne_7 {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) {ι : Type*} (s : Finset ι) (a b : ι → A) (ha : ∀ i, v (a i) ≤ 1)
    (hb : ∀ i, v (b i) ≤ 1) (hab : ∀ i, v (a i - b i) < 1) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have hB : v (∏ i ∈ s, b i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one fun i _ => hb i
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (ha j)) ih
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hB) (hab j)

theorem mvPolynomialLtOne_13 {A Γ₀ R : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing R] (v : Valuation A Γ₀) (f : R →+* A)
    (P : MvPolynomial (Fin 3) R) (hP : ∀ m, v (f (P.coeff m)) ≤ 1) (x y : Fin 3 → A)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (MvPolynomial.eval₂ f x P - MvPolynomial.eval₂ f y P) < 1 := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hP d)) ?_
  refine prodLtOne_7 v Finset.univ (fun i => x i ^ d i) (fun i => y i ^ d i)
    (fun i => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i => by rw [map_pow]; exact pow_le_one' (hy i) _) fun i => ?_
  show v (x i ^ d i - y i ^ d i) < 1
  induction d i with
  | zero => simp
  | succ n ih =>
    have e : x i ^ (n + 1) - y i ^ (n + 1) = x i ^ n * (x i - y i) + (x i ^ n - y i ^ n) * y i :=
      by ring
    rw [e]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' (hx i) _)) (hxy i)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy i)) ih

theorem padicAlgClLeOne_2 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (normLeMax_26 _ _).trans (max_le ih (by simp))

theorem mvPolynomialLtOne_23 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) (x : Fin 3 → PadicAlgCl p)
    (hx : ∀ i, ‖x i‖ < 1) : ‖MvPolynomial.eval x P‖ < 1 := by
  classical
  rw [MvPolynomial.eval_eq']
  have term : ∀ d, ‖P.coeff d * ∏ i, x i ^ d i‖ < 1 := by
    intro d
    rw [norm_mul, norm_prod]
    by_cases hd : d = 0
    · subst hd; simpa using h0
    · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra h; exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      have hprodImpl : ∏ i, ‖x i ^ d i‖ < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ‖x j ^ d j‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hx j) hj
        have h2 : ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i).le
        calc ‖x j ^ d j‖ * ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ ‖x j ^ d j‖ * 1 :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact h1
      calc ‖P.coeff d‖ * ∏ i, ‖x i ^ d i‖ ≤ 1 * ∏ i, ‖x i ^ d i‖ :=
            mul_le_mul_of_nonneg_right (hP d) (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hprodImpl
  by_cases hs : P.support = ∅
  · rw [hs]; simp
  · have hNeInProof : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set C := P.support.sup' hNeInProof fun d => ‖P.coeff d * ∏ i, x i ^ d i‖ with hC
    have hcomapImpl : C < 1 := (Finset.sup'_lt_iff hNeInProof).mpr fun d _ => term d
    have hC0Impl : 0 ≤ C := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hNeInProof.choose_spec)
    exact lt_of_le_of_lt (sumLeR_5 _ _ C hC0Impl fun d hd =>
      Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hd) hcomapImpl

theorem mvPolynomialIdentity_574 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z (0 : PadicAlgCl p) η Φ)
    (H : submoduleInProof_22 D z 0) (hF : H.SignIdentityWittVectorCondition η) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t ∧
      ‖1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  have hIn : subalgebraInProof (0 : PadicAlgCl p) 0 := ⟨by simp, Or.inl rfl⟩
  obtain ⟨t, ht, hη⟩ := hF.value 0 hIn
  obtain ⟨hc, hz⟩ := algebraMapIdentity_301 H hIn
  rw [map_zero, sub_zero] at hz
  have hc1 : ∀ s : PadicAlgCl p, H.u 0 (ι s) ≤ 1 := by
    intro s
    by_cases hs : s = 0
    · rw [hs, map_zero, Valuation.map_zero]; exact zero_le
    · exact (hc s hs).le
  have hLe_71 : H.u 0 η ≤ 1 := by
    have e : η = (η - ι t) + ι t := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hη.le (hc1 t))
  have oneLeExpExp : η = MvPolynomial.eval₂ ι ![z, 0, η] Φ := by
    have := hE.root
    rw [map_zero, zero_div, MvPolynomial.aeval_def] at this
    exact this
  have hvalImpl : ι (MvPolynomial.eval ![0, 0, t] Φ) =
      MvPolynomial.eval₂ ι (ι ∘ ![0, 0, t]) Φ := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hdiff : H.u 0 (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) < 1 := by
    rw [hvalImpl]
    conv_lhs => rw [oneLeExpExp]
    refine mvPolynomialLtOne_13 (H.u 0) ι Φ (fun m => hc1 _) _ _ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact hz.le
      · simp
      · exact hLe_71
    · intro i; exact hc1 _
    · intro i; fin_cases i
      · simpa using hz
      · simp
      · simpa using hη
  have hfix : MvPolynomial.eval ![0, 0, t] Φ = t := by
    by_contra hNeInProof
    have hne' : t - MvPolynomial.eval ![0, 0, t] Φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hNeInProof)
    have h1 := hc _ hne'
    have e : ι (t - MvPolynomial.eval ![0, 0, t] Φ) =
        (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) - (η - ι t) := by
      rw [map_sub]; ring
    rw [e] at h1
    have h2 := Valuation.map_sub (H.u 0) (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) (η - ι t)
    rw [h1] at h2
    exact absurd (lt_of_le_of_lt h2 (max_lt hdiff hη)) (lt_irrefl 1)
  refine ⟨t, ht, hfix, ?_⟩
  have finsuppSingle_53 : ‖MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    refine mvPolynomialLtOne_23 _ (fun m => ?_) ?_ _ ?_
    · rw [MvPolynomial.coeff_pderiv, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hE.int _) (norm_nonneg _)).trans ?_
      rw [one_mul]; exact_mod_cast padicAlgClLeOne_2 _
    · rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    · intro i; fin_cases i <;> simp [ht]
  set e := MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)
  apply le_antisymm
  · have := normLeMax_26 (1 : PadicAlgCl p) (-e)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl finsuppSingle_53.le)
  · have := normLeMax_26 (1 - e) e
    rw [sub_add_cancel, norm_one] at this
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (this.trans_lt (max_lt hlt finsuppSingle_53)) (lt_irrefl 1)

theorem derivativeEqMvPolynomial_8 {R B : Type} [CommRing R] [CommRing B] (ι : R →+* B)
    (a b : B) (P : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] P) =
      MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, derivative_mul, ih, Derivation.leibniz,
      MvPolynomial.pderiv_X]
    fin_cases i <;> simp <;> ring

theorem evalEqMvPolynomial_13 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (E : R[X]) :
    eval E (MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P) =
      MvPolynomial.eval₂ C ![X, 0, E] P := by
  rw [← coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

theorem mvPolynomialIdentity_645 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {E : R[X]} {t : R} (hE : E.coeff 0 = t) :
    (MvPolynomial.eval₂ C ![X, 0, E] P).coeff 0 = MvPolynomial.eval ![0, 0, t] P := by
  rw [← constantCoeff_apply, MvPolynomial.hom_eval₂]
  have h1 : (constantCoeff : R[X] →+* R).comp C = RingHom.id R := by
    ext r
    simp
  have h2 : (fun i => constantCoeff (![X, 0, E] i)) = ![(0 : R), 0, t] := by
    funext i
    fin_cases i <;> simp [hE]
  rw [h1, h2]
  rfl

theorem coeffEqMvPolynomial_17 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {t w : R} (h0 : MvPolynomial.eval ![0, 0, t] P = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 P)) = 1) :
    ∃ E : ℕ → R[X], ∀ N, (E N).coeff 0 = t ∧
      X ^ (N + 1) ∣ MvPolynomial.eval₂ C ![X, 0, E N] P - E N ∧
      X ^ (N + 1) ∣ E (N + 1) - E N := by
  set G : R[X] → R[X] := fun E => MvPolynomial.eval₂ C ![X, 0, E] P - E with hG
  set Ψ : R[X][X] := MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P with hΨ
  have hg : ∀ E, (Ψ - X).eval E = G E := by
    intro E
    rw [eval_sub, eval_X, hΨ, evalEqMvPolynomial_13]
  have hd : ∀ E, (derivative (Ψ - X)).eval E =
      MvPolynomial.eval₂ C ![X, 0, E] (MvPolynomial.pderiv 2 P) - 1 := by
    intro E
    rw [derivative_sub, derivative_X, hΨ, derivativeEqMvPolynomial_8, eval_sub, eval_one,
      evalEqMvPolynomial_13]
  let E : ℕ → R[X] := fun N => Nat.rec (C t) (fun _ e => e + C w * G e) N
  have hE0 : E 0 = C t := rfl
  have hESImpl : ∀ N, E (N + 1) = E N + C w * G (E N) := fun _ => rfl
  have key : ∀ N, (E N).coeff 0 = t ∧ X ^ (N + 1) ∣ G (E N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simp [hE0], ?_⟩
      rw [zero_add, pow_one, X_dvd_iff, hE0, hG]
      simp only
      rw [coeff_sub, mvPolynomialIdentity_645 P (coeff_C_zero), h0, coeff_C_zero, sub_self]
    | succ N ih =>
      obtain ⟨hc, hRangeNotMem⟩ := ih
      have hX : X ∣ G (E N) := (dvd_pow_self X (Nat.succ_ne_zero N)).trans hRangeNotMem
      have hClosedBallMembership : (G (E N)).coeff 0 = 0 := X_dvd_iff.mp hX
      refine ⟨?_, ?_⟩
      · rw [hESImpl, coeff_add, coeff_C_mul, hClosedBallMembership, mul_zero, add_zero, hc]
      · obtain ⟨Q, hQ⟩ := hRangeNotMem
        have hL : X ∣ 1 + (derivative (Ψ - X)).eval (E N) * C w := by
          rw [X_dvd_iff, hd, coeff_add, coeff_one_zero, mul_comm, coeff_C_mul, coeff_sub,
            coeff_one_zero, mvPolynomialIdentity_645 (MvPolynomial.pderiv 2 P) hc]
          linear_combination -hu
        obtain ⟨L, hL⟩ := hL
        obtain ⟨k, hk⟩ := binomExpansion (Ψ - X) (E N) (C w * G (E N))
        rw [hg, hg, ← hESImpl] at hk
        rw [hk, hQ]
        exact ⟨Q * L + k * C w ^ 2 * X ^ N * Q ^ 2, by linear_combination (X ^ (N + 1) * Q) * hL⟩
  refine ⟨E, fun N => ⟨(key N).1, (key N).2, ?_⟩⟩
  rw [hESImpl, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (key N).2 _

theorem mvPolynomialIdentity_530 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (E : O[X]) :
    MvPolynomial.aeval ![X, 0, E.map O.subtype] (MvPolynomial.map O.subtype P) =
      (MvPolynomial.eval₂ C ![X, 0, E] P).map O.subtype := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← coe_mapRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun x => by simp
  · funext i
    fin_cases i <;> simp

theorem mvPolynomialEqSubtype_2 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (x : O) :
    MvPolynomial.eval ![0, 0, (x : PadicAlgCl p)] (MvPolynomial.map O.subtype P) =
      O.subtype (MvPolynomial.eval ![0, 0, x] P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> simp


theorem padicAlgClEqPow {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O) {t w : PadicAlgCl p}
    (ht : t ∈ O) (hw : w ∈ O) (h0 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) = 1) :
    ∃ e : ℕ → (PadicAlgCl p)[X], (∀ N n, (e N).coeff n ∈ O) ∧ (∀ N, (e N).coeff 0 = t) ∧
      (∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧
        MvPolynomial.aeval ![X, 0, e N] Φ - e N = X ^ N * q) ∧
      ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧ e (N + 1) - e N = X ^ N * q := by
  have hlift : Φ ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hΦ m⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hlift
  have h0Impl : MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)] P = ⟨t, ht⟩ :=
    Subtype.ext ((mvPolynomialEqSubtype_2 O P ⟨t, ht⟩).symm.trans h0)
  have hu' : (⟨w, hw⟩ : O) * (1 - MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)]
      (MvPolynomial.pderiv 2 P)) = 1 := by
    rw [MvPolynomial.pderiv_map] at hu
    have h := mvPolynomialEqSubtype_2 O (MvPolynomial.pderiv 2 P) ⟨t, ht⟩
    apply Subtype.ext
    push_cast
    rw [h] at hu
    exact hu
  obtain ⟨E, hE⟩ := coeffEqMvPolynomial_17 P h0Impl hu'
  have hc : ∀ (f : O[X]) n, (f.map O.subtype).coeff n ∈ O := fun f n => by
    rw [coeff_map]
    exact SetLike.coe_mem _
  refine ⟨fun N => (E N).map O.subtype, fun N n => hc _ n, fun N => ?_, fun N => ?_,
    fun N => ?_⟩
  · rw [coeff_map, (hE N).1]
    rfl
  · obtain ⟨Q, hQ⟩ := (hE N).2.1
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [mvPolynomialIdentity_530, ← Polynomial.map_sub, hQ, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, map_X, pow_succ, mul_assoc]
  · obtain ⟨Q, hQ⟩ := (hE N).2.2
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [← Polynomial.map_sub, hQ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      map_X, pow_succ, mul_assoc]

theorem coeffEqAeval_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (w : Valuation F Γ) (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (hw2Impl : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O)
    (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {z η : F} (hz : w z < 1) (hη : w η < 1)
    (oneLeExpExp : η = MvPolynomial.aeval ![z, 0, η] Φ) (N : ℕ) (e q : (PadicAlgCl p)[X])
    (he : ∀ n, e.coeff n ∈ O) (he0 : ‖e.coeff 0‖ < 1) (hq : ∀ n, q.coeff n ∈ O)
    (hf : MvPolynomial.aeval ![X, 0, e] Φ - e = X ^ N * q) :
    ∃ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, Q.coeff m ∈ O) ∧
      w (MvPolynomial.aeval ![z, 0, η] Q) < 1 ∧
      (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - aeval z e) = z ^ N * aeval z q ∧
      w (η - aeval z e) ≤ w z ^ N := by
  classical
  set K := PadicAlgCl p
  set S : MvPolynomial (Fin 3) K := Polynomial.aeval (MvPolynomial.X 0) e with hSdef
  set Q : MvPolynomial (Fin 3) K := ∑ m ∈ Φ.support, MvPolynomial.C (Φ.coeff m) *
    MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
    ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * S ^ (m 2 - 1 - i) with hQEqAdd
  set E : F := aeval z e with hBallIdentity_2
  set T : Subring (MvPolynomial (Fin 3) K) := (MvPolynomial.map O.subtype).range
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ T :=
    fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hC : ∀ c ∈ O, (MvPolynomial.C c : MvPolynomial (Fin 3) K) ∈ T :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hS : S ∈ T := by
    rw [hSdef, aeval_eq_sum_range]
    refine T.sum_mem fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact T.mul_mem (hC _ (he i)) (T.pow_mem (hX 0) _)
  have hLogLePow_11 : Q ∈ T := by
    refine T.sum_mem fun m _ => ?_
    refine T.mul_mem (T.mul_mem (T.mul_mem (hC _ (hΦ m)) (T.pow_mem (hX 0) _))
      (T.pow_mem (hX 1) _)) (T.sum_mem fun i _ => ?_)
    exact T.mul_mem (T.pow_mem (hX 2) _) (T.pow_mem hS _)
  have hSe : MvPolynomial.aeval ![z, 0, η] S = E := by
    rw [hSdef, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  have comapAlgebraMap_11 : MvPolynomial.aeval ![z, 0, η] Q = ∑ m ∈ Φ.support, algebraMap K F (Φ.coeff m) *
      z ^ m 0 * 0 ^ m 1 * ∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i) := by
    simp only [hQEqAdd, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hSe]
    rfl
  have hMvPolynomialEqSupport : ∀ a : Fin 3 → F, MvPolynomial.aeval a Φ = ∑ m ∈ Φ.support,
      algebraMap K F (Φ.coeff m) * (a 0 ^ m 0 * a 1 ^ m 1 * a 2 ^ m 2) := by
    intro a
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_three]
    rfl
  have hdiff : MvPolynomial.aeval ![z, 0, η] Q * (η - E) =
      MvPolynomial.aeval ![z, 0, η] Φ - MvPolynomial.aeval ![z, 0, E] Φ := by
    rw [comapAlgebraMap_11, hMvPolynomialEqSupport, hMvPolynomialEqSupport, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, geom_sum₂_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hfv : MvPolynomial.aeval ![z, 0, E] Φ - E = z ^ N * aeval z q := by
    have h := congrArg (Polynomial.aeval z) hf
    rw [map_sub, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_mul, map_pow, aeval_X] at h
    have hfunImpl : (fun i => (Polynomial.aeval z) (![X, 0, e] i)) = ![z, 0, E] := by
      funext i
      fin_cases i <;> simp [hBallIdentity_2]
    rw [hfunImpl] at h
    exact h
  have hidImpl : (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - E) = z ^ N * aeval z q := by
    linear_combination oneLeExpExp - hdiff + hfv
  have hlt : ∀ a b : Γ, a ≤ 1 → b < 1 → a * b < 1 :=
    fun a b ha hb => (mul_le_of_le_one_left' ha).trans_lt hb
  have hlt' : ∀ a b : Γ, a < 1 → b ≤ 1 → a * b < 1 :=
    fun a b ha hb => by rw [mul_comm]; exact hlt b a hb ha
  have hc : ∀ m, w (algebraMap K F (Φ.coeff m)) ≤ 1 := fun m => hw1 _ (hO _ (hΦ m))
  have hE : w E < 1 := by
    rw [hBallIdentity_2, aeval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    rcases i with _ | i
    · rw [pow_zero, mul_one]
      exact hw2Impl _ he0
    · exact hlt _ _ (hw1 _ (hO _ (he _))) (pow_lt_one' hz (Nat.succ_ne_zero _))
  have hqv : w (aeval z q) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine w.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    exact mul_le_one' (hw1 _ (hO _ (hq _))) (pow_le_one' hz.le _)
  have hAevalEqZero_2 : w (MvPolynomial.aeval ![z, 0, η] Q) < 1 := by
    rw [comapAlgebraMap_11]
    refine w.map_sum_lt one_ne_zero fun m _ => ?_
    have hsum : w (∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i)) ≤ 1 := by
      refine w.map_sum_le fun i _ => ?_
      rw [w.map_mul, w.map_pow, w.map_pow]
      exact mul_le_one' (pow_le_one' hη.le _) (pow_le_one' hE.le _)
    by_cases h1 : m 1 = 0
    · by_cases h0 : m 0 = 0
      · rw [h0, h1]
        simp only [pow_zero, mul_one]
        by_cases h2 : m 2 = 1
        · have hm : m = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, h2]
          rw [h2, hm]
          simpa using hw2Impl _ honeImpl
        · rw [w.map_mul]
          refine hlt _ _ (hc m) (w.map_sum_lt one_ne_zero fun i hi => ?_)
          rw [Finset.mem_range] at hi
          rw [w.map_mul, w.map_pow, w.map_pow]
          rcases i with _ | i
          · rw [pow_zero, one_mul]
            exact pow_lt_one' hE (by omega)
          · exact hlt' _ _ (pow_lt_one' hη (Nat.succ_ne_zero _)) (pow_le_one' hE.le _)
      · rw [h1, pow_zero, mul_one, w.map_mul, w.map_mul, w.map_pow]
        exact hlt' _ _ (hlt _ _ (hc m) (pow_lt_one' hz h0)) hsum
    · rw [zero_pow h1]
      simp
  have hMvPolynomialEqMapOneSubOfLt : w (1 - MvPolynomial.aeval ![z, 0, η] Q) = 1 := w.map_one_sub_of_lt hAevalEqZero_2
  refine ⟨Q, ?_, hAevalEqZero_2, hidImpl, ?_⟩
  · obtain ⟨Q', hQ'⟩ := hLogLePow_11
    intro m
    rw [← hQ', MvPolynomial.coeff_map]
    exact (Q'.coeff m).2
  · have h := congrArg w hidImpl
    rw [w.map_mul, hMvPolynomialEqMapOneSubOfLt, one_mul, w.map_mul, w.map_pow] at h
    rw [h]
    exact mul_le_of_le_one_right' hqv

theorem powDvdSub_14 {p : ℕ} [Fact p.Prime] (e : ℕ → (PadicAlgCl p)[X])
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], e (N + 1) - e N = X ^ N * q) (N M : ℕ) (hM : N ≤ M) :
    X ^ N ∣ e M - e N := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    obtain ⟨q, hq⟩ := hs M
    have h1 : X ^ N ∣ e (M + 1) - e M := by
      rw [hq]
      exact Dvd.dvd.mul_right (pow_dvd_pow X hNM) q
    have e2 : e (M + 1) - e N = (e (M + 1) - e M) + (e M - e N) := by ring
    rw [e2]
    exact dvd_add h1 ih

theorem mvPolynomialIdentity_553 {p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (a b : (PadicAlgCl p)[X]) (N : ℕ)
    (h : X ^ N ∣ a - b) (n : ℕ) (hn : n < N) :
    (MvPolynomial.aeval ![X, 0, a] A).coeff n = (MvPolynomial.aeval ![X, 0, b] A).coeff n := by
  have hab : Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) a =
      Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) b := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h
  have hfunImpl : (fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
      (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, a] i)) =
      fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
        (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, b] i) := by
    funext i
    fin_cases i <;> simp [hab]
  have h2 := MvPolynomial.comp_aeval_apply ![X, 0, a]
    (Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N})) A
  rw [hfunImpl, ← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h2
  have h3 := Polynomial.X_pow_dvd_iff.mp h2 n hn
  rw [Polynomial.coeff_sub, sub_eq_zero] at h3
  exact h3

theorem mvPolynomialLeC_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, v (algebraMap (PadicAlgCl p) F (A.coeff m)) ≤ 1) (x y : Fin 3 → F) (c : Γ)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) ≤ c) :
    v (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ c := by
  let S : Submonoid (F × F) :=
    { carrier := {q | v q.1 ≤ 1 ∧ v q.2 ≤ 1 ∧ v (q.1 - q.2) ≤ c}
      one_mem' := by simp
      mul_mem' := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨ha, ha', haaImpl⟩ ⟨hb, hb', hbbImpl⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [Prod.fst_mul, map_mul]
          exact mul_le_one' ha hb
        · simp only [Prod.snd_mul, map_mul]
          exact mul_le_one' ha' hb'
        · simp only [Prod.fst_mul, Prod.snd_mul]
          have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
          rw [e]
          refine (v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            calc v a * v (b - b') ≤ 1 * c := mul_le_mul' ha hbbImpl
              _ = c := one_mul c
          · rw [map_mul]
            calc v (a - a') * v b' ≤ c * 1 := mul_le_mul' haaImpl hb'
              _ = c := mul_one c }
  have hmono : ∀ d : Fin 3 →₀ ℕ, (∏ i, (x i, y i) ^ d i) ∈ S := fun d =>
    Submonoid.prod_mem S fun i _ => Submonoid.pow_mem S ⟨hx i, hy i, hxy i⟩ _
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun d _ => ?_
  have h3 := (hmono d).2.2
  have e1 : (∏ i, (x i, y i) ^ d i).1 = ∏ i, x i ^ d i := by simp [Prod.fst_prod]
  have e2 : (∏ i, (x i, y i) ^ d i).2 = ∏ i, y i ^ d i := by simp [Prod.snd_prod]
  rw [e1, e2] at h3
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * c := mul_le_mul' (hA d) h3
    _ = c := one_mul c

theorem algebraMapIffNorm_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    (s t : PadicAlgCl p) :
    v (algebraMap _ F s) ≤ v (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  rw [algebraMapBound v hr hn hs, algebraMapBound v hr hn ht, lieEqFinrank]
  have hs' := norm_pos_iff.mpr hs
  have ht' := norm_pos_iff.mpr ht
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact ((Real.log_lt_log_iff hs' ht').mp h).le
    · exact (Real.log_le_log_iff hs' ht').mp h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.log_lt_log hs' h)
    · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem mvPolynomialLeNorm_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : submoduleInProof_22 D z 0) (hF : H.SignIdentityWittVectorCondition η) (e : ℕ → (PadicAlgCl p)[X])
    (he : ∀ N n, ‖(e N).coeff n‖ ≤ 1)
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, ‖q.coeff n‖ ≤ 1) ∧ e (N + 1) - e N = X ^ N * q)
    (aevalInProof_80 : ∀ N (ρ : PadicAlgCl p), IntegralIdentityLogCondition 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) {C : PadicAlgCl p}
    (hC : C ≠ 0) (hvImpl : ∀ ρ : PadicAlgCl p, IntegralIdentityLogCondition 0 0 ρ →
      H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C))
    (N n : ℕ) (hn : n < N) :
    ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ := by
  have hs' : ∀ K, ∃ q : (PadicAlgCl p)[X], e (K + 1) - e K = X ^ K * q :=
    fun K => (hs K).imp fun q hq => hq.2
  set f : ℕ → (PadicAlgCl p)[X] := fun M => MvPolynomial.aeval ![X, 0, e M] A with hfdefImpl
  show ‖(f N).coeff n‖ ≤ ‖C‖
  have hCPos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → ‖(f N).coeff n‖ * ‖ρ‖ ^ n ≤ ‖C‖ := by
    intro ρ kInProof algebraMapInProof_148
    have hA0Impl : IntegralIdentityLogCondition 0 0 ρ := ⟨Or.inr rfl, kInProof, algebraMapInProof_148, by simpa using norm_pos_iff.mpr kInProof⟩
    obtain ⟨M0, hM0Impl⟩ := exists_pow_lt_of_lt_one hCPos algebraMapInProof_148
    have hAlgebraMapNeMapNeZero_5 : ‖ρ‖ ^ (max N M0) ≤ ‖C‖ :=
      (pow_le_pow_of_le_one (norm_nonneg _) algebraMapInProof_148.le (le_max_right _ _)).trans hM0Impl.le
    have hr := H.real 0 ρ
    have hnm := H.norm 0 ρ
    have hcmp := algebraMapIffNorm_2 (H.v 0 ρ) hr hnm
    have honeImpl : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1 := fun t ht => by
      have h1 := (hcmp t 1).mpr (by simpa using ht)
      simpa using h1
    have hz : H.v 0 ρ z = H.v 0 ρ (algebraMap _ F ρ) := by
      have h1 := mvPolynomialLePow_4 H hA0Impl X
      rw [aeval_X] at h1
      rw [h1, algebraMapBound (H.v 0 ρ) hr hnm kInProof]
      simp [inrLeValuation, ex]
    have hz1Impl : H.v 0 ρ z ≤ 1 := by
      rw [hz]
      exact honeImpl ρ algebraMapInProof_148.le
    have aevalEqEvalEval : ∀ P : (PadicAlgCl p)[X], (∀ k, ‖P.coeff k‖ ≤ 1) → H.v 0 ρ (aeval z P) ≤ 1 := by
      intro P hP
      rw [aeval_eq_sum_range]
      refine (H.v 0 ρ).map_sum_le fun k _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      exact mul_le_one' (honeImpl _ (hP k)) (pow_le_one' hz1Impl _)
    have hAevalIdentity_226 : (fun i => aeval z (![X, 0, e (max N M0)] i)) =
        ![z, 0, aeval z (e (max N M0))] := by
      funext i
      fin_cases i <;> simp
    have hfM : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, aeval z (e (max N M0))] A := by
      show aeval z (MvPolynomial.aeval ![X, 0, e (max N M0)] A) = _
      rw [MvPolynomial.comp_aeval_apply, hAevalIdentity_226]
    have hdiff : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) ≤
        H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0))) := by
      rw [hfM, map_pow, map_pow, ← hz]
      refine (mvPolynomialLeC_3 (H.v 0 ρ) A (fun m => honeImpl _ (hA m)) _ _ _ ?_ ?_ ?_).trans
        (aevalInProof_80 (max N M0) ρ hA0Impl)
      · intro i
        fin_cases i
        · simpa using hz1Impl
        · simp
        · simpa using (hF.small 0 ρ hA0Impl).le
      · intro i
        fin_cases i
        · simpa using hz1Impl
        · simp
        · simpa using aevalEqEvalEval (e (max N M0)) (he (max N M0))
      · intro i
        fin_cases i <;> simp
    have hAevalBound_2 : H.v 0 ρ (aeval z (f (max N M0))) ≤
        max (H.v 0 ρ (algebraMap _ F C)) (H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0)))) := by
      have e' : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, η] A -
          (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) := by ring
      rw [e']
      exact ((H.v 0 ρ).map_sub _ _).trans (max_le_max (hvImpl ρ hA0Impl) hdiff)
    by_cases ha : (f N).coeff n = 0
    · rw [ha, norm_zero, zero_mul]
      exact hCPos.le
    have haM : (f (max N M0)).coeff n = (f N).coeff n :=
      mvPolynomialIdentity_553 A (e (max N M0)) (e N) N
        (powDvdSub_14 e hs' N (max N M0) (le_max_left _ _)) n hn
    have hex : ex 0 (f (max N M0)) = f (max N M0) := by simp [ex]
    have hle := logBound_516 (0 : PadicAlgCl p) (Real.log ‖ρ‖) 0 (f (max N M0)) n
      (by rw [hex, haM]; exact ha)
    rw [hex, haM, ← mvPolynomialLePow_4 H hA0Impl] at hle
    have hvalImpl : H.v 0 ρ (algebraMap _ F ((f N).coeff n * ρ ^ n)) =
        mk (Real.log ‖(f N).coeff n‖ + (n : ℝ) * Real.log ‖ρ‖) ((0 : ℤ) * (n : ℤ)) := by
      rw [algebraMapBound (H.v 0 ρ) hr hnm (mul_ne_zero ha (pow_ne_zero _ kInProof)), norm_mul, norm_pow,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr kInProof)),
        Real.log_pow, zero_mul]
    rw [← hvalImpl] at hle
    rcases le_max_iff.mp (hle.trans hAevalBound_2) with h | h
    · rw [← norm_pow, ← norm_mul]
      exact (hcmp _ _).mp h
    · rw [← norm_pow, ← norm_mul]
      exact ((hcmp _ _).mp h).trans (by rw [norm_pow]; exact hAlgebraMapNeMapNeZero_5)
  refine not_lt.mp fun hlt => ?_
  obtain ⟨q, hq0Impl, hq1Impl⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hr1 : 1 < ‖(f N).coeff n‖ / ‖C‖ := (one_lt_div hCPos).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((‖q‖ ^ n)⁻¹) hr1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq q (Nat.succ_pos k)
  have hLeTransIdentity_4 : ‖ρ‖ ^ (k + 1) = ‖q‖ := by rw [← norm_pow, hρ]
  have kInProof : ρ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (Nat.succ_ne_zero k)] at hLeTransIdentity_4
    rw [← hLeTransIdentity_4] at hq0Impl
    exact lt_irrefl _ hq0Impl
  have algebraMapInProof_148 : ‖ρ‖ < 1 := by
    refine not_le.mp fun h1 => ?_
    have := one_le_pow₀ (n := k + 1) h1
    rw [hLeTransIdentity_4] at this
    exact absurd hq1Impl (not_lt.mpr this)
  have primrecInProof_90 : ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n ≤ ‖C‖ ^ (k + 1) := by
    calc ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n = (‖(f N).coeff n‖ * ‖ρ‖ ^ n) ^ (k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, hLeTransIdentity_4]
      _ ≤ ‖C‖ ^ (k + 1) := pow_le_pow_left₀ (by positivity) (key ρ kInProof algebraMapInProof_148) (k + 1)
  have hqnImpl : 0 < ‖q‖ ^ n := pow_pos hq0Impl n
  have h1 : (‖q‖ ^ n)⁻¹ < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) :=
    hk.trans_le (pow_le_pow_right₀ hr1.le (Nat.le_succ k))
  have h2 : 1 < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n := by
    calc (1 : ℝ) = (‖q‖ ^ n)⁻¹ * ‖q‖ ^ n := (inv_mul_cancel₀ hqnImpl.ne').symm
      _ < _ := mul_lt_mul_of_pos_right h1 hqnImpl
  have h3 : (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos hCPos _)]
    exact primrecInProof_90
  exact absurd h2 (not_lt.mpr h3)

theorem mvPolynomialEqA_7 {K : Type} [CommRing K] (O : Subring K)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  refine ⟨∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, hA m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum A]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

theorem polynomialEqE_2 {K : Type} [CommRing K] (O : Subring K) (e : K[X])
    (he : ∀ n, e.coeff n ∈ O) : ∃ e' : O[X], Polynomial.map O.subtype e' = e :=
  (Polynomial.mem_lifts e).1 ((Polynomial.lifts_iff_coeff_lifts e).2 fun n => ⟨⟨_, he n⟩, rfl⟩)

theorem mvPolynomialIdentity_349 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (E : MvPolynomial (Fin 3) R) :
    ∃ G : MvPolynomial (Fin 3) R,
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A -
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A = (MvPolynomial.X 2 - E) * G := by
  have h : ∀ v : Fin 3 → MvPolynomial (Fin 3) R,
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.aeval v A) =
        MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
          (v i)) A := fun v => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have h2 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.X 2) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) E := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have h3 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A) := by
    rw [h, h]
    refine congrArg (fun v => MvPolynomial.aeval v A) ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h3
  exact h3

theorem mvPolynomialIdentity_547 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 3 → S) (v : Fin 3 → MvPolynomial (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval₂Hom φ w (MvPolynomial.aeval v P) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂Hom φ w (v i)) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]

theorem mvPolynomialEqAeval_47 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O)
    (e : (PadicAlgCl p)[X]) (he : ∀ n, e.coeff n ∈ O) (z η : F) :
    (∀ n, (MvPolynomial.aeval ![X, 0, e] A).coeff n ∈ O) ∧
      ∃ G : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, G.coeff m ∈ O) ∧
        MvPolynomial.aeval ![z, 0, η] A = aeval z (MvPolynomial.aeval ![X, 0, e] A) +
          (η - aeval z e) * MvPolynomial.aeval ![z, 0, η] G := by
  obtain ⟨A', rfl⟩ := mvPolynomialEqA_7 O A hA
  obtain ⟨e', rfl⟩ := polynomialEqE_2 O e he
  have h1 : MvPolynomial.aeval ![X, 0, Polynomial.map O.subtype e'] (MvPolynomial.map O.subtype A')
      = Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp
    · funext i
      fin_cases i <;> simp
  refine ⟨fun n => ?_, ?_⟩
  · rw [h1, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  set φ : O →+* F := (algebraMap (PadicAlgCl p) F).comp O.subtype with hφ
  obtain ⟨G', hG'⟩ := mvPolynomialIdentity_349 A'
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e')
  refine ⟨MvPolynomial.map O.subtype G', fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact SetLike.coe_mem _
  have hC : (MvPolynomial.eval₂Hom φ ![z, 0, η]).comp MvPolynomial.C = φ :=
    RingHom.ext fun x => by simp
  have hmapImpl : ∀ P : MvPolynomial (Fin 3) O, MvPolynomial.aeval ![z, 0, η]
      (MvPolynomial.map O.subtype P) = MvPolynomial.eval₂ φ ![z, 0, η] P := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have heImpl : aeval z (Polynomial.map O.subtype e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hE : MvPolynomial.eval₂Hom φ ![z, 0, η]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.hom_eval₂, hC]
    simp
  have logHeightLeFinrank := congrArg (MvPolynomial.eval₂Hom φ ![z, 0, η]) hG'
  rw [map_sub, map_mul, map_sub, mvPolynomialIdentity_547, mvPolynomialIdentity_547, hE] at logHeightLeFinrank
  have hOneBound_24 : aeval z (Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A')) =
      MvPolynomial.eval₂ φ ![z, 0, Polynomial.eval₂ φ z e'] A' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.coe_eval₂RingHom,
      MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp [hφ]
    · funext i
      fin_cases i <;> simp
  have hOneBound_31 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, MvPolynomial.X 2] i)) = ![z, 0, η] := by
    funext i
    fin_cases i <;> simp
  have hMvPolynomialGt : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e'] i)) =
      ![z, 0, Polynomial.eval₂ φ z e'] := by
    funext i
    fin_cases i
    · simp
    · simp
    · exact hE
  rw [hOneBound_31, hMvPolynomialGt, MvPolynomial.eval₂Hom_X', MvPolynomial.coe_eval₂Hom] at logHeightLeFinrank
  rw [h1, hmapImpl, hmapImpl, hOneBound_24, heImpl]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at logHeightLeFinrank
  linear_combination logHeightLeFinrank

theorem coeffEqPolynomial_6 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (hdivImpl : ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w)
    (f : (PadicAlgCl p)[X]) (hf : ∀ n, f.coeff n ∈ O) {C : PadicAlgCl p} (hC : C ∈ O)
    (hC0Impl : C ≠ 0) (N : ℕ) (hN : ∀ n < N, ‖f.coeff n‖ ≤ ‖C‖) :
    ∃ P R : (PadicAlgCl p)[X], (∀ n, P.coeff n ∈ O) ∧ (∀ n, R.coeff n ∈ O) ∧
      f = Polynomial.C C * P + X ^ N * R := by
  have key : ∀ n, ∃ w ∈ O, n < N → f.coeff n = C * w := by
    intro n
    by_cases h : n < N
    · obtain ⟨w, hw, e⟩ := hdivImpl _ (hf n) C hC hC0Impl (hN n h)
      exact ⟨w, hw, fun _ => e⟩
    · exact ⟨0, O.zero_mem, fun h' => absurd h' h⟩
  choose w hw hwe using key
  have hc : ∀ (s : Finset ℕ) (a : ℕ → PadicAlgCl p) (n : ℕ),
      (∑ i ∈ s, Polynomial.C (a i) * X ^ i).coeff n = if n ∈ s then a n else 0 := by
    intro s a n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (w n) * X ^ n,
    ∑ n ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (n + N)) * X ^ n,
    ?_, ?_, ?_⟩
  · intro n
    rw [hc]
    split_ifs
    · exact hw n
    · exact O.zero_mem
  · intro n
    rw [hc]
    split_ifs
    · exact hf _
    · exact O.zero_mem
  · ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hc, hc]
    by_cases hn : n < N
    · have h1 : ¬ N ≤ n := by omega
      rw [if_pos (Finset.mem_range.mpr hn), if_neg h1, add_zero]
      exact hwe n hn
    · have h1 : N ≤ n := by omega
      rw [if_neg (fun h => hn (Finset.mem_range.mp h)), mul_zero, zero_add, if_pos h1,
        Nat.sub_add_cancel h1]
      split_ifs with h2
      · rfl
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Finset.mem_range] at h2
        omega

theorem mulIdentity_1174 {F : Type} [Field F] (T : Subring F) [IsNoetherianRing T]
    (w : Valuation F Γ) (hT : ∀ g ∈ T, w g ≤ 1) {a c y : F} (ha : a ∈ T) (hc : c ∈ T)
    (hy : y ∈ T) (hy1 : w y < 1)
    (h : ∀ N : ℕ, ∃ q ∈ T, w q < 1 ∧ ∃ P ∈ T, ∃ R ∈ T, (1 - q) * a = c * P + y ^ N * R) :
    ∃ s ∈ T, ∃ m ∈ T, w (s - 1) < 1 ∧ s * a = c * m := by
  let I : Ideal T :=
    { carrier := {g | w (g : F) < 1}
      add_mem' := fun {g g'} hg hg' => by
        show w ((g : F) + g') < 1
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt hg hg')
      zero_mem' := by
        show w ((0 : T) : F) < 1
        simp
      smul_mem' := fun t g hg => by
        show w ((t : F) * g) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hT t t.2)) hg }
  have key : ∀ N : ℕ, (⟨a, ha⟩ : T) ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
    intro N
    obtain ⟨q, hq, hq1Impl, P, hP, R, hR, hqa⟩ := h N
    have minpolyInProof_4 : (⟨y, hy⟩ : T) ^ N ∈ I ^ N :=
      Ideal.pow_mem_pow (show (⟨y, hy⟩ : T) ∈ I from hy1) N
    have h1 : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
      have e : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ =
          (⟨c, hc⟩ : T) * ⟨P, hP⟩ + (⟨y, hy⟩ : T) ^ N * ⟨R, hR⟩ :=
        Subtype.ext (by push_cast; exact hqa)
      rw [e]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ minpolyInProof_4))
    have hNatDegreeBound : (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N :=
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show (⟨q, hq⟩ : T) ∈ I from hq1Impl) N))
    have e2 : (⟨a, ha⟩ : T) = (∑ i ∈ Finset.range N, (⟨q, hq⟩ : T) ^ i) *
        ((1 - ⟨q, hq⟩) * ⟨a, ha⟩) + (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ := by
      rw [← mul_assoc, geom_sum_mul_neg]; ring
    rw [e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) hNatDegreeBound
  obtain ⟨r, hr, hrx⟩ := mulMemIdeal_7 I (⟨c, hc⟩ : T) ⟨a, ha⟩ key
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hrx
  refine ⟨((1 - r : T) : F), (1 - r : T).2, (m : F), m.2, ?_, ?_⟩
  · have e : ((1 - r : T) : F) - 1 = -(r : F) := by push_cast; ring
    rw [e, Valuation.map_neg]
    exact hr
  · have e := congrArg (fun t : T => (t : F)) hm
    push_cast at e ⊢
    linear_combination -e

theorem aevalMemMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (z η : F) :
    (IsNoetherianRing O → IsNoetherianRing (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) →
        MvPolynomial.aeval ![z, 0, η] P ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ f : (PadicAlgCl p)[X], (∀ n, f.coeff n ∈ O) → aeval z f ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, ∃ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) ∧
        g = MvPolynomial.aeval ![z, 0, η] P := by
  set ev := MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]
    with logHeightLeFinrank
  have key : ∀ Q : MvPolynomial (Fin 3) O,
      ev Q = MvPolynomial.aeval ![z, 0, η] (MvPolynomial.map O.subtype Q) := by
    intro Q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_⟩
  · intro P hP
    have hmem : P ∈ Set.range (MvPolynomial.map (σ := Fin 3) O.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    obtain ⟨Q, rfl⟩ := hmem
    exact ⟨Q, key Q⟩
  · intro f hf
    rw [Polynomial.aeval_eq_sum_range]
    refine Subring.sum_mem _ fun n _ => ?_
    have hc : algebraMap (PadicAlgCl p) F (f.coeff n) ∈ ev.range :=
      ⟨MvPolynomial.C ⟨_, hf n⟩, by simp [logHeightLeFinrank]⟩
    have hz : z ∈ ev.range := ⟨MvPolynomial.X 0, by simp [logHeightLeFinrank]⟩
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ hc (Subring.pow_mem _ hz n)
  · rintro g ⟨Q, rfl⟩
    refine ⟨MvPolynomial.map O.subtype Q, fun m => ?_, key Q⟩
    rw [MvPolynomial.coeff_map]
    exact (Q.coeff m).2

theorem mvPolynomialLeOne_43 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (x : Fin 3 → F)
    (hx : ∀ i, w (x i) ≤ 1) : w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le w (fun d _ => ?_)
  rw [w.map_mul, map_prod]
  refine mul_le_one' (hw1 _ (hP d)) (Finset.prod_le_one' (fun i _ => ?_))
  rw [map_pow]
  exact pow_le_one' (hx i) _

theorem algebraMapStrictBound_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [algebraMapBound v hr hn ht]
  have one : (1 : Γ) = mk 0 0 := rfl
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [one, lieEqFinrank]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [one, lieEqFinrank] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem oneStrictBound_96 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ) : H.v 0 ρ z < 1 := by
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr kInProof
  have hg := H.algebraicIndependentIdentity 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  have hz : H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ) * H.v 0 ρ (algebraMap _ F ρ) := by
    rw [← Valuation.map_mul, div_mul_cancel₀ _ hAlgebraMapNeRoot_3]
  rw [hz, hg, one_mul]
  exact ((algebraMapStrictBound_7 _ (H.real 0 ρ) (H.norm 0 ρ) ρ).2 hρ.2.2.1)

theorem mvPolynomialLtOne_25 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1)
    (h2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) : v (MvPolynomial.aeval x P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_lt one_ne_zero fun d _ => ?_
  by_cases hd0Impl : d = 0
  · subst hd0Impl
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    exact h2 _ h0
  obtain ⟨j, hj⟩ : ∃ j, j ∈ d.support := by
    by_contra hc
    push Not at hc
    apply hd0Impl
    ext i
    simpa using hc i
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdj
  have hjpImpl : v (x j ^ d j) < 1 := by
    rw [v.map_pow, hk, pow_succ]
    calc v (x j) ^ k * v (x j) ≤ 1 * v (x j) := mul_le_mul' (pow_le_one' (hx j).le k) le_rfl
      _ < 1 := by rw [one_mul]; exact hx j
  have hrestImpl : v (∏ i ∈ d.support.erase j, x i ^ d i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
  rw [← Finset.mul_prod_erase _ _ hj, v.map_mul, v.map_mul]
  calc v (algebraMap _ F (P.coeff d)) * (v (x j ^ d j) * v (∏ i ∈ d.support.erase j, x i ^ d i))
      ≤ 1 * (v (x j ^ d j) * 1) := mul_le_mul' (h1 _ (hP d)) (mul_le_mul' le_rfl hrestImpl)
    _ < 1 := by rw [one_mul, mul_one]; exact hjpImpl

theorem mvPolynomialMemDetLog_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : submoduleInProof_22 D z 0) (hF : H.SignIdentityWittVectorCondition η) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition 0 0 ρ)
    (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (hB0 : ‖B.coeff 0‖ = 1) {C : PadicAlgCl p} (hC : C ≠ 0) {s m : F}
    (hs : s ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hm : m ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hs1 : H.v 0 ρ (s - 1) < 1)
    (heq : s * MvPolynomial.aeval ![z, 0, η] A = algebraMap (PadicAlgCl p) F C * m) :
    MvPolynomial.aeval ![z, 0, η] A / MvPolynomial.aeval ![z, 0, η] B /
      algebraMap (PadicAlgCl p) F C ∈ detLog z (0 : PadicAlgCl p) η := by
  classical
  set x : Fin 3 → F := ![z, 0, η] with hx
  have hcon := algebraMapStrictBound_7 (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  have hxi : ∀ i, H.v 0 ρ (x i) < 1 := by
    intro i
    fin_cases i
    · exact oneStrictBound_96 H hρ
    · simp [hx]
    · exact hF.small 0 ρ hρ
  have hx0 : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = x := by simp [hx]
  obtain ⟨S, rfl⟩ := hs
  obtain ⟨M, rfl⟩ := hm
  have logHeightLeFinrank : ∀ P : MvPolynomial (Fin 3) O,
      MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) x P =
        MvPolynomial.aeval x (MvPolynomial.map O.subtype P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hcoeff : ∀ (P : MvPolynomial (Fin 3) O) m, ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 :=
    fun P m => by rw [MvPolynomial.coeff_map]; exact hO _ (P.coeff m).2
  rw [logHeightLeFinrank S] at hs1
  rw [logHeightLeFinrank S, logHeightLeFinrank M] at heq
  have hLocEqBy_2 : (0 : F) ∈ detLog z (0 : PadicAlgCl p) η := by
    refine ⟨0, 1, by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hs0 : MvPolynomial.aeval x (MvPolynomial.map O.subtype S) ≠ 0 := by
    intro h
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at hs1
    exact lt_irrefl _ hs1
  have hS0 : ‖(MvPolynomial.map O.subtype S).coeff 0‖ = 1 := by
    refine le_antisymm (hcoeff S 0) (le_of_not_gt fun hlt => ?_)
    have hsmImpl := mvPolynomialLtOne_25 (H.v 0 ρ) (fun t => (hcon t).1) (fun t => (hcon t).2)
      x hxi (MvPolynomial.map O.subtype S) (hcoeff S) hlt
    have he := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (by rw [Valuation.map_one]; exact hs1)
    rw [he, Valuation.map_one] at hsmImpl
    exact lt_irrefl _ hsmImpl
  by_cases hb : MvPolynomial.aeval x B = 0
  · rw [hb, div_zero, zero_div]
    exact hLocEqBy_2
  have hAlgebraMapDistinct_7 : algebraMap (PadicAlgCl p) F C ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hC
  refine ⟨MvPolynomial.map O.subtype M, MvPolynomial.map O.subtype S * B, hcoeff M,
    fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    refine sumLeR_5 _ _ 1 zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hcoeff S _) (hB _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq, hS0, hB0, one_mul]
  · rw [hx0, map_mul]
    field_simp
    linear_combination heq

theorem padicAlgClLtOne_2 {p : ℕ} [Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem algebraMapStrictBound_12 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) :
    (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  have h1 : (1 : Γ) = mk 0 0 := rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [algebraMapBound v hr hn h0, h1, lieEqFinrank]
    rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [algebraMapBound v hr hn h0, h1, ← not_le, lieEqFinrank]
    have : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr h0) ht
    rintro (h | ⟨h, -⟩) <;> linarith

theorem algebraMapStrictBound_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z 0) :
    (∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition 0 0 ρ) ∧ ∀ ρ : PadicAlgCl p, IntegralIdentityLogCondition 0 0 ρ →
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → H.v 0 ρ (algebraMap _ F t) < 1) ∧ H.v 0 ρ z < 1 := by
  have hp := padicAlgClLtOne_2 (p := p)
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨⟨(p : PadicAlgCl p), Or.inr rfl, hp0, hp, ?_⟩, fun ρ hρ => ?_⟩
  · rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_pos_iff.mpr hp0
  obtain ⟨hle, hlt⟩ := algebraMapStrictBound_12 (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  refine ⟨hle, hlt, ?_⟩
  have kInProof : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ.2.1
  have hg := H.algebraicIndependentIdentity 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  calc H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ * algebraMap _ F ρ) := by
        rw [div_mul_cancel₀ z kInProof]
    _ = H.v 0 ρ (algebraMap _ F ρ) := by rw [map_mul, hg, one_mul]
    _ < 1 := hlt ρ hρ.2.2.1

end NAddBotIsPrincipalTheory

theorem algebraMapMemDetLog_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z (0 : PadicAlgCl p) η Φ)
    (H : submoduleInProof_22 D z 0) (hF : H.SignIdentityWittVectorCondition η) {n : F} (hn : n ∈ detLog z (0 : PadicAlgCl p) η)
    {C : PadicAlgCl p} (hC : C ≠ 0)
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition 0 a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ detLog z (0 : PadicAlgCl p) η := by
  classical
  simp only [detLog, Set.mem_ofPred_eq] at hn
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  have hx : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = ![z, 0, η] := by
    simp
  rw [hx] at hvImpl ⊢
  obtain ⟨⟨ρ₀, hOneBound_25⟩, hAevalEqAlgebraMap_3⟩ := NAddBotIsPrincipalTheory.algebraMapStrictBound_14 H
  by_cases hordle : MvPolynomial.aeval ![z, 0, η] B = 0
  · rw [hordle, div_zero, zero_div]
    simp only [detLog, Set.mem_ofPred_eq]
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hCne : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
  have algebraMapInProof_153 : ∀ ρ : PadicAlgCl p, IntegralIdentityLogCondition 0 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
    intro ρ hρ
    obtain ⟨h1, -, h3⟩ := hAevalEqAlgebraMap_3 ρ hρ
    have hB1 : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] B) ≤ 1 :=
      NAddBotIsPrincipalTheory.mvPolynomialLeOne_43 (H.v 0 ρ) h1 B hB _ (fun i => by
        fin_cases i <;> simp [h3.le, (hF.small 0 ρ hρ).le])
    have e : MvPolynomial.aeval ![z, 0, η] A = (MvPolynomial.aeval ![z, 0, η] A /
        MvPolynomial.aeval ![z, 0, η] B / algebraMap (PadicAlgCl p) F C) *
        algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, 0, η] B := by
      field_simp
    rw [e, map_mul, map_mul]
    calc _ ≤ 1 * H.v 0 ρ (algebraMap (PadicAlgCl p) F C) * 1 :=
          mul_le_mul' (mul_le_mul' (hvImpl 0 ρ hρ) le_rfl) hB1
      _ = _ := by rw [one_mul, mul_one]
  obtain ⟨t, ht, oneLeExpExp, hunit⟩ := NAddBotIsPrincipalTheory.mvPolynomialIdentity_574 hE H hF
  have hκ : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨O, hdiscInProof_2, hSO, hO1, hdivImpl⟩ := NAddBotIsPrincipalTheory.xEqMul_4
    (Φ.coeffs ∪ A.coeffs ∪
      {t, (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹, C, C⁻¹})
  have hCoeffEqBy_10 : ∀ m, Φ.coeff m ∈ O := by
    intro m
    by_cases h0 : Φ.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact hSO _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hE.int m)
  have hAO : ∀ m, A.coeff m ∈ O := by
    intro m
    by_cases h0 : A.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact hSO _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hA m)
  have hOMembership_3 : t ∈ O := hSO t (by simp) ht.le
  have hwO : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹ ∈ O :=
    hSO _ (by simp) (by rw [norm_inv, hunit, inv_one])
  obtain ⟨e, hOMembership_5, he0, hfe, constantZeroNumberField⟩ := NAddBotIsPrincipalTheory.padicAlgClEqPow O Φ hCoeffEqBy_10 hOMembership_3 hwO oneLeExpExp
    (inv_mul_cancel₀ hκ)
  have hMvPolynomialIdentity_88 : η = MvPolynomial.aeval ![z, 0, η] Φ := by
    have h := hE.root
    rwa [hx] at h
  have aevalInProof_80 : ∀ N (ρ : PadicAlgCl p), IntegralIdentityLogCondition 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N := by
    intro N ρ hρ
    obtain ⟨h1, h2, h3⟩ := hAevalEqAlgebraMap_3 ρ hρ
    obtain ⟨q, hPolynomialIdentity_4, hq⟩ := hfe N
    obtain ⟨Q, -, -, -, hb⟩ := NAddBotIsPrincipalTheory.coeffEqAeval_9 O hO1 (H.v 0 ρ) h1 h2 Φ hCoeffEqBy_10
      hE.one h3 (hF.small 0 ρ hρ) hMvPolynomialIdentity_88 N (e N) q (hOMembership_5 N) (by rw [he0 N]; exact ht) hPolynomialIdentity_4 hq
    exact hb
  have hcoefImpl : ∀ N n, n < N → ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ :=
    fun N n hn => NAddBotIsPrincipalTheory.mvPolynomialLeNorm_5 H hF e (fun N n => hO1 _ (hOMembership_5 N n))
      (fun N => by
        obtain ⟨q, hPolynomialIdentity_4, hq⟩ := constantZeroNumberField N
        exact ⟨q, fun n => hO1 _ (hPolynomialIdentity_4 n), hq⟩)
      aevalInProof_80 A hA hC algebraMapInProof_153 N n hn
  obtain ⟨hTn, hEqInProof_38, supportInProof_11, hExpIdentity_3⟩ := NAddBotIsPrincipalTheory.aevalMemMvPolynomial (F := F) O z η
  have := hTn hdiscInProof_2
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := hAevalEqAlgebraMap_3 ρ₀ hOneBound_25
  have hPointSubmoduleBound : ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, H.v 0 ρ₀ g ≤ 1 := by
    intro g hg
    obtain ⟨P, hP, rfl⟩ := hExpIdentity_3 g hg
    exact NAddBotIsPrincipalTheory.mvPolynomialLeOne_43 (H.v 0 ρ₀) g1 P (fun m => hO1 _ (hP m)) _
      (fun i => by fin_cases i <;> simp [continuousLinearMapInProof.le, (hF.small 0 ρ₀ hOneBound_25).le])
  by_cases hcomapImpl : ‖C‖ < 1
  · have torsionPoints_3 : C ∈ O := hSO C (by simp) hcomapImpl.le
    have hcTImpl : algebraMap (PadicAlgCl p) F C ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using hEqInProof_38 (MvPolynomial.C C) (fun m => by
        rw [MvPolynomial.coeff_C]
        split_ifs
        exacts [torsionPoints_3, O.zero_mem])
    have hzT : z ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using hEqInProof_38 (MvPolynomial.X 0) (fun m => by
        rw [MvPolynomial.coeff_X']
        split_ifs
        exacts [O.one_mem, O.zero_mem])
    obtain ⟨s, hs, m, hm, hs1, heq⟩ := NAddBotIsPrincipalTheory.mulIdentity_1174 _ (H.v 0 ρ₀) hPointSubmoduleBound
      (hEqInProof_38 A hAO) hcTImpl hzT continuousLinearMapInProof (fun N => by
        obtain ⟨q, hPolynomialIdentity_4, hq⟩ := hfe N
        obtain ⟨Q, hValuationIff_3, hQ1Impl, hQeq, -⟩ := NAddBotIsPrincipalTheory.coeffEqAeval_9 O hO1 (H.v 0 ρ₀)
          g1 g2 Φ hCoeffEqBy_10 hE.one continuousLinearMapInProof (hF.small 0 ρ₀ hOneBound_25) hMvPolynomialIdentity_88 N (e N) q (hOMembership_5 N)
          (by rw [he0 N]; exact ht) hPolynomialIdentity_4 hq
        obtain ⟨hFMemO, G, setInProof_4, hMvPolynomialIdentity_6⟩ :=
          NAddBotIsPrincipalTheory.mvPolynomialEqAeval_47 O A hAO (e N) (hOMembership_5 N) z η
        obtain ⟨colIdentityMemValuationSubring, R1Impl, hP1, hR1, hsplit⟩ :=
          NAddBotIsPrincipalTheory.coeffEqPolynomial_6 O hdivImpl _ hFMemO torsionPoints_3 hC N (hcoefImpl N)
        refine ⟨_, hEqInProof_38 Q hValuationIff_3, hQ1Impl, _, mul_mem (sub_mem (one_mem _) (hEqInProof_38 Q hValuationIff_3)) (supportInProof_11 colIdentityMemValuationSubring hP1), _,
          add_mem (mul_mem (sub_mem (one_mem _) (hEqInProof_38 Q hValuationIff_3)) (supportInProof_11 R1Impl hR1))
            (mul_mem (supportInProof_11 q hPolynomialIdentity_4) (hEqInProof_38 G setInProof_4)), ?_⟩
        have hfz : aeval z (MvPolynomial.aeval ![X, 0, e N] A) =
            algebraMap (PadicAlgCl p) F C * aeval z colIdentityMemValuationSubring + z ^ N * aeval z R1Impl := by
          rw [hsplit]
          simp
        linear_combination (1 - MvPolynomial.aeval ![z, 0, η] Q) * hMvPolynomialIdentity_6 +
          (1 - MvPolynomial.aeval ![z, 0, η] Q) * hfz + MvPolynomial.aeval ![z, 0, η] G * hQeq)
    exact NAddBotIsPrincipalTheory.mvPolynomialMemDetLog_3 H hF hOneBound_25 O hO1 A B hB hB0 hC hs hm hs1 heq
  · have indepInProof_40 : ‖C⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_lt.mp hcomapImpl)
    have hPadicAlgCl_14 : C⁻¹ ∈ O := hSO _ (by simp) indepInProof_40
    refine NAddBotIsPrincipalTheory.mvPolynomialMemDetLog_3 H hF hOneBound_25 O hO1 A B hB hB0 hC (one_mem _)
      (hEqInProof_38 (C⁻¹ • A) (fun m => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        exact mul_mem hPadicAlgCl_14 (hAO m))) (by simp) ?_
    rw [map_smul, one_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hC, map_one,
      one_mul]

namespace algebraMapMemDetLog_3

def prodIdentity_3 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) : PadicAlgCl p :=
  ∑ m ∈ G.support.filter (fun m => (m 0 : ℤ) - m 1 = k), G.coeff m * c ^ min (m 0) (m 1)

def wt {p : ℕ} [Fact p.Prime] (c ρ : PadicAlgCl p) (k : ℤ) : ℝ :=
  if 0 ≤ k then ‖ρ‖ ^ k.toNat else (‖c‖ / ‖ρ‖) ^ (-k).toNat

theorem normLeOneInProof_46 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)} (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
    {x : PadicAlgCl p} (hx : x ∈ Subring.closure S) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (normLeMax_26 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

theorem coeffMemSubring_3 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (S : Set (PadicAlgCl p))
    (h : ((P.support.image P.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ⊆ S) (m : Fin 3 →₀ ℕ) :
    P.coeff m ∈ Subring.closure S := by
  by_cases hm : m ∈ P.support
  · exact Subring.subset_closure (h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))
  · rw [show P.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hm]
    exact zero_mem _

theorem coeffMemDep {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p)) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, P.coeff m ∈ intermediateFieldFrame) (hQ : ∀ m, Q.coeff m ∈ intermediateFieldFrame) (m : Fin 3 →₀ ℕ) :
    (P * Q).coeff m ∈ intermediateFieldFrame := by
  rw [MvPolynomial.coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hP _) (hQ _)

theorem mLeAdd_3 {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨a, ha, b, -, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP a ha
  simp only [Finsupp.add_apply]
  omega

theorem mLeAdd {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) (hQ : ∀ m ∈ Q.support, M ≤ m 0 + m 1) :
    ∀ m ∈ (P + Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

theorem normEqOne_49 {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  apply le_antisymm
  · have := normLeMax_26 (p := p) 1 (-x)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl hx.le)
  · have := normLeMax_26 (p := p) (1 - x) x
    rw [sub_add_cancel, norm_one] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hx)

theorem existsPadicAlgCl {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition c 0 ρ := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have kInProof : ρ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hρ]; simp)
  have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
  have h1 : ‖ρ‖ < 1 := by nlinarith
  refine ⟨ρ, Or.inr rfl, kInProof, h1, ?_⟩
  rw [norm_zero, max_eq_right hpos.le]
  nlinarith

theorem coeffLeOne_13 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A * B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine sumLeR_5 _ _ 1 zero_le_one fun x _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one

theorem coeffLeOne_21 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A + B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact (normLeMax_26 _ _).trans (max_le (hA m) (hB m))

theorem coeffEqOne_18 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) : ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq] at hA hB ⊢
  rw [map_mul, norm_mul, hA, hB, one_mul]

theorem detLogMembership_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : (0 : F) ∈ detLog z c η := by
  refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem mulMemDetLog_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {x y : F} (hx : x ∈ detLog z c η) (hy : y ∈ detLog z c η) :
    x * y ∈ detLog z c η ∧ x + y ∈ detLog z c η := by
  obtain ⟨A1, B1Impl, hA1, hB1, hc1, rfl⟩ := hx
  obtain ⟨A2, B2Impl, hA2, hB2, hc2Impl, rfl⟩ := hy
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B1Impl = 0
  · rw [h1, div_zero, zero_mul, zero_add]
    exact ⟨detLogMembership_7, A2, B2Impl, hA2, hB2, hc2Impl, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B2Impl = 0
  · rw [h2, div_zero, mul_zero, add_zero]
    exact ⟨detLogMembership_7, A1, B1Impl, hA1, hB1, hc1, rfl⟩
  refine ⟨⟨A1 * A2, B1Impl * B2Impl, coeffLeOne_13 _ _ hA1 hA2,
    coeffLeOne_13 _ _ hB1 hB2, coeffEqOne_18 _ _ hc1 hc2Impl, ?_⟩,
    ⟨A1 * B2Impl + A2 * B1Impl, B1Impl * B2Impl, coeffLeOne_21 _ _
      (coeffLeOne_13 _ _ hA1 hB2) (coeffLeOne_13 _ _ hA2 hB1),
    coeffLeOne_13 _ _ hB1 hB2, coeffEqOne_18 _ _ hc1 hc2Impl, ?_⟩⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [div_add_div _ _ h1 h2]
    simp only [map_add, map_mul]
    ring

theorem algebraMapLeOne_57 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [algebraMapBound (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl, lieEqFinrank]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem algebraMapLtOne_51 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [algebraMapBound (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl,
    lt_iff_not_ge, lieEqFinrank]
  have hl := Real.log_neg (norm_pos_iff.mpr h0) ht
  rintro (h | ⟨h, -⟩) <;> linarith

theorem algebraMapEqOne_39 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  rw [algebraMapBound (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, ht, Real.log_one]
  rfl

theorem algebraMapEqOne_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ) :
    H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ) = 1 := by
  have h := H.algebraicIndependentIdentity 0 ρ hρ X
  rw [aeval_X, map_zero, sub_zero, Polynomial.support_X, Finset.sup_singleton, coeff_X_one,
    map_one, map_one] at h
  exact h

theorem mvPolynomialLeB_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x y e : F) (θ : Γ) (hx : v x ≤ θ)
    (hy : v y ≤ θ) (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m, ‖G.coeff m‖ ≤ 1) (b : Γ)
    (hb : ∀ m ∈ G.support, θ ^ (m 0 + m 1) * v e ^ m 2 ≤ b) :
    v (MvPolynomial.aeval ![x, y, e] G) ≤ b := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m hm => ?_
  rw [Fin.prod_univ_three, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow, v.map_pow]
  refine le_trans ?_ (hb m hm)
  rw [pow_add]
  calc v (algebraMap (PadicAlgCl p) F (G.coeff m)) *
        (v (![x, y, e] 0) ^ m 0 * v (![x, y, e] 1) ^ m 1 * v (![x, y, e] 2) ^ m 2)
      ≤ 1 * (θ ^ m 0 * θ ^ m 1 * v e ^ m 2) :=
        mul_le_mul' (hc _ (hG m))
          (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hx _) (pow_le_pow_left' hy _)) le_rfl)
    _ = θ ^ m 0 * θ ^ m 1 * v e ^ m 2 := one_mul _

theorem mvPolynomialEqSupport_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 ∧
      (‖A.coeff 0‖ = 1 → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) ∧
      ∀ N : ℕ, (∀ m ∈ A.support, N < m 0 + m 1) →
        H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1) := by
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => algebraMapLeOne_57 H 0 ρ ht
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr kInProof
  have hq := algebraMapEqOne_8 H hρ
  have hValuationEqOne_3 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) :=
    calc H.v 0 ρ z
        = H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ) := by
          rw [div_mul_cancel₀ _ hAlgebraMapNeRoot_3]
      _ = _ := by rw [map_mul, hq, one_mul]
  have hByIdentity_257 : H.v 0 ρ z < 1 := hValuationEqOne_3 ▸ algebraMapLtOne_51 H 0 ρ hρ.2.2.1
  have hCBound_4 : ‖c / ρ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr kInProof)]
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hvc : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have e : algebraMap (PadicAlgCl p) F c / z =
        algebraMap (PadicAlgCl p) F (c / ρ) / (z / algebraMap (PadicAlgCl p) F ρ) := by
      rw [map_div₀, div_div_div_cancel_right₀ hAlgebraMapNeRoot_3]
    rw [e, map_div₀, hq, div_one]
    exact algebraMapLtOne_51 H 0 ρ hCBound_4
  have hη := hF.small 0 ρ hρ
  have hOneLeExp : max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ≤ 1 :=
    max_le hByIdentity_257.le hvc.le
  have key := mvPolynomialLeB_3 (H.v 0 ρ) z (algebraMap (PadicAlgCl p) F c / z) η
    (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)))
    (le_max_left _ _) (le_max_right _ _) hc1
  refine ⟨key A hA 1 fun m _ => mul_le_one' (pow_le_one' hOneLeExp _) (pow_le_one' hη.le _), ?_, ?_⟩
  · intro h1
    have hA' : ∀ m, ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · rw [sub_zero]
        exact hA m
    have hsupp : ∀ m ∈ (A - MvPolynomial.C (A.coeff 0)).support, m ≠ 0 := by
      intro m hm h
      subst h
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
        sub_self] at hm
      exact hm rfl
    have hμ : max (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z))) (H.v 0 ρ η) < 1 :=
      max_lt (max_lt hByIdentity_257 hvc) hη
    have hlt : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (A - MvPolynomial.C (A.coeff 0))) < 1 := by
      refine lt_of_le_of_lt (key _ hA' _ fun m hm => ?_) hμ
      by_cases hs : m 0 + m 1 = 0
      · have hm2Impl : m 2 ≠ 0 := by
          intro h2
          apply hsupp m hm
          ext i
          fin_cases i <;> simp <;> omega
        rw [hs, pow_zero, one_mul]
        exact ((pow_le_pow_right_of_le_one' hη.le (Nat.one_le_iff_ne_zero.mpr hm2Impl)).trans_eq
          (pow_one _)).trans (le_max_right _ _)
      · exact mul_le_one' (((pow_le_pow_right_of_le_one' hOneLeExp
          (Nat.one_le_iff_ne_zero.mpr hs)).trans_eq (pow_one _)).trans (le_max_left _ _))
          (pow_le_one' hη.le _)
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
          (A - MvPolynomial.C (A.coeff 0)) + algebraMap (PadicAlgCl p) F (A.coeff 0) := by
      rw [map_sub, MvPolynomial.aeval_C, sub_add_cancel]
    have h1Impl := algebraMapEqOne_39 H 0 ρ h1
    rw [hsplit, (H.v 0 ρ).map_add_eq_of_lt_right (hlt.trans_eq h1Impl.symm), h1Impl]
  · intro N hN
    exact key A hA _ fun m hm =>
      mul_le_one' (pow_le_pow_right_of_le_one' hOneLeExp (hN m hm)) (pow_le_one' hη.le _)

theorem prodBound_41 {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (hs : ∀ r ∈ s, 1 ≤ ‖r‖) :
    ‖((s.map fun r => X - C r).prod).coeff 1‖ ≤ ‖((s.map fun r => X - C r).prod).coeff 0‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    have ha : 1 ≤ ‖a‖ := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    set P := (s.map fun r => X - C r).prod
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, mul_coeff_zero,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_mul_X_sub_C]
    have h0 : ‖P.coeff 0 * (X - C a).coeff 0‖ = ‖P.coeff 0‖ * ‖a‖ := by
      simp [norm_mul, norm_neg]
    rw [h0, sub_eq_add_neg]
    refine (normLeMax_26 _ _).trans (max_le ?_ ?_)
    · nlinarith [norm_nonneg (P.coeff 0)]
    · rw [norm_neg, norm_mul]
      nlinarith [norm_nonneg a]

theorem normLtOne_17 {p : ℕ} [Fact p.Prime] (f : (PadicAlgCl p)[X])
    (h1 : ‖f.coeff 1‖ = 1) (h0 : ‖f.coeff 0‖ < 1) : ∃ r ∈ f.roots, ‖r‖ < 1 := by
  by_contra! hno
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p) (p := f))
  have hP := prodBound_41 f.roots hno
  have e1 : f.coeff 1 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 1 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have e0 : f.coeff 0 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 0 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have : ‖f.coeff 1‖ ≤ ‖f.coeff 0‖ := by
    rw [e1, e0, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  linarith

def padicAlgCl_17 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (PadicAlgCl p)[X] :=
  ∑ d ∈ Φ.support, C (Φ.coeff d * 0 ^ d 0 * 0 ^ d 1) * X ^ d 2

theorem evalEqMvPolynomial_19 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t : PadicAlgCl p) : (padicAlgCl_17 Φ).eval t = MvPolynomial.eval ![0, 0, t] Φ := by
  rw [MvPolynomial.eval_eq', padicAlgCl_17, eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three, mul_assoc]

theorem coeffIdentity_236 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (k : ℕ) : (padicAlgCl_17 Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  rw [padicAlgCl_17, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Finsupp.single 2 k)]
  · simp
  · intro d _ hd
    split_ifs with hk
    · by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · exfalso
          apply hd
          ext i
          fin_cases i <;> simp [h0, h1, hk]
        · simp [zero_pow h1]
      · simp [zero_pow h0]
    · rfl
  · intro hk
    simp [MvPolynomial.notMem_support_iff.mp hk]

theorem mvPolynomialEqT_2 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t := by
  obtain ⟨r, hr, hr1⟩ := normLtOne_17 (X - padicAlgCl_17 Φ) (by
      rw [coeff_sub, coeff_X_one, coeffIdentity_236]
      exact normEqOne_49 h1) (by
      rw [coeff_sub, coeff_X_zero, coeffIdentity_236, Finsupp.single_zero, zero_sub,
        norm_neg]
      exact h0)
  refine ⟨r, hr1, ?_⟩
  have := (mem_roots'.mp hr).2
  rw [IsRoot, eval_sub, eval_X, evalEqMvPolynomial_19, sub_eq_zero] at this
  exact this.symm

def subringMvPolynomial_15 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p)) :
    Subring (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | (∀ m, P.coeff m ∈ intermediateFieldFrame) ∧ ∀ m ∈ P.support, m 2 = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨coeffMemDep intermediateFieldFrame a b ha.1 hb.1, fun m hm => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
    simp [ha.2 x hx, hb.2 y hy]
  one_mem' := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_one]
      split_ifs
      · exact intermediateFieldFrame.one_mem
      · exact intermediateFieldFrame.zero_mem
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h
      · rw [← h]; rfl
      · exact absurd rfl hm
  add_mem' {a b} ha hb := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_add]; exact intermediateFieldFrame.add_mem (ha.1 m) (hb.1 m)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact ha.2 m h
      · exact hb.2 m h
  zero_mem' := ⟨fun m => by simp [intermediateFieldFrame.zero_mem], fun m hm => by simp at hm⟩
  neg_mem' {a} ha := ⟨fun m => by rw [MvPolynomial.coeff_neg]; exact intermediateFieldFrame.neg_mem (ha.1 m),
    fun m hm => ha.2 m (by simpa using hm)⟩

theorem coeffIff_27 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ subringMvPolynomial_15 intermediateFieldFrame ↔ (∀ m, P.coeff m ∈ intermediateFieldFrame) ∧ ∀ m ∈ P.support, m 2 = 0 :=
  Iff.rfl

theorem mvPolynomialMembership_61 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p))
    {a : PadicAlgCl p} (ha : a ∈ intermediateFieldFrame) : MvPolynomial.C a ∈ subringMvPolynomial_15 intermediateFieldFrame := by
  refine (coeffIff_27 intermediateFieldFrame _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ha
    · exact intermediateFieldFrame.zero_mem
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h
    · rw [← h]; rfl
    · exact absurd rfl hm

theorem mvPolynomialMembership_78 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p))
    (i : Fin 3) (hi : i ≠ 2) : MvPolynomial.X i ∈ subringMvPolynomial_15 intermediateFieldFrame := by
  refine (coeffIff_27 intermediateFieldFrame _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_X']
    split_ifs
    · exact intermediateFieldFrame.one_mem
    · exact intermediateFieldFrame.zero_mem
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    rw [hm, Finsupp.single_apply, if_neg hi]

theorem mvPolynomialMembership_56 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ intermediateFieldFrame)
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) (he : e ∈ subringMvPolynomial_15 intermediateFieldFrame) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
      MvPolynomial.X 1, e] Φ ∈ subringMvPolynomial_15 intermediateFieldFrame := by
  rw [Φ.as_sum, map_sum]
  refine Subring.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine Subring.mul_mem _ (mvPolynomialMembership_61 intermediateFieldFrame (hΦ m))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  fin_cases i
  · exact mvPolynomialMembership_78 intermediateFieldFrame 0 (by decide)
  · exact mvPolynomialMembership_78 intermediateFieldFrame 1 (by decide)
  · exact he

theorem addBound_674 {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (P Q : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m ∈ P.support, a ≤ m 0 + m 1)
    (hQ : ∀ m ∈ Q.support, b ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, a + b ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP x hx
  have := hQ y hy
  simp only [Finsupp.add_apply]
  omega

def idealMvPolynomial_52 (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 3)))

theorem supportIff_12 {p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ idealMvPolynomial_52 p ↔ ∀ m ∈ P.support, 1 ≤ m 0 + m 1 := by
  rw [idealMvPolynomial_52, MvPolynomial.mem_ideal_span_X_image]
  refine forall₂_congr fun m _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, hi, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> omega
  · by_cases h0 : m 0 = 0
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨0, by simp, h0⟩

def polynomialMvPolynomial_69 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.X] Φ

def polynomialPadicAlgCl {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (PadicAlgCl p) :=
  MvPolynomial.aeval ![0, 0, Polynomial.X] Φ

theorem evalEqMvPolynomial_15 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (polynomialMvPolynomial_69 Φ).eval e = MvPolynomial.bind₁
      ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] Φ := by
  have h : (Polynomial.evalRingHom e).comp (MvPolynomial.aeval
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
        Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem evalEqMvPolynomial_7 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s : PadicAlgCl p) :
    (polynomialPadicAlgCl Φ).eval s = MvPolynomial.eval ![0, 0, s] Φ := by
  have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] Polynomial (PadicAlgCl p)).toRingHom =
      MvPolynomial.eval ![0, 0, s] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem idealIdentity_76 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (polynomialMvPolynomial_69 Φ).map (Ideal.Quotient.mk (idealMvPolynomial_52 p)) =
      (polynomialPadicAlgCl Φ).map
        ((Ideal.Quotient.mk (idealMvPolynomial_52 p)).comp MvPolynomial.C) := by
  have h0 : Ideal.Quotient.mk (idealMvPolynomial_52 p) (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp, rfl⟩)
  have h1 : Ideal.Quotient.mk (idealMvPolynomial_52 p) (MvPolynomial.X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp, rfl⟩)
  have h : (Polynomial.mapRingHom (Ideal.Quotient.mk (idealMvPolynomial_52 p))).comp
      (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.X] : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (Polynomial.mapRingHom ((Ideal.Quotient.mk (idealMvPolynomial_52 p)).comp
        MvPolynomial.C)).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
          MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
            Polynomial (PadicAlgCl p)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp [h0, h1]
  exact RingHom.congr_fun h Φ

theorem addSubmonoidMembership_3 {p : ℕ} [Fact p.Prime]
    (addSubmonoidInProof : Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))) (φ : Polynomial (PadicAlgCl p))
    (h : addSubmonoidInProof.map (Ideal.Quotient.mk (idealMvPolynomial_52 p)) =
      φ.map ((Ideal.Quotient.mk (idealMvPolynomial_52 p)).comp MvPolynomial.C))
    (s : PadicAlgCl p) :
    addSubmonoidInProof.eval (MvPolynomial.C s) - MvPolynomial.C (φ.eval s) ∈ idealMvPolynomial_52 p := by
  rw [← Ideal.Quotient.eq]
  have h1 := Polynomial.eval₂_hom (p := addSubmonoidInProof) (Ideal.Quotient.mk (idealMvPolynomial_52 p))
    (MvPolynomial.C s)
  have h2 := Polynomial.eval₂_hom (p := φ)
    ((Ideal.Quotient.mk (idealMvPolynomial_52 p)).comp MvPolynomial.C) s
  rw [← Polynomial.eval_map] at h1 h2
  rw [← h1, h]
  exact h2

theorem coeffIdentity_311 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℕ) :
    (polynomialPadicAlgCl Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  have key : ∀ m : Fin 3 →₀ ℕ, (MvPolynomial.aeval ![0, 0, Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m)) : Polynomial (PadicAlgCl p)).coeff k =
      if m = Finsupp.single 2 k then Φ.coeff m else 0 := by
    intro m
    have hiff : m = Finsupp.single 2 k ↔ m 0 = 0 ∧ m 1 = 0 ∧ m 2 = k := by
      constructor
      · rintro rfl
        simp [Finsupp.single_apply]
      · rintro ⟨a, b, c⟩
        ext i
        fin_cases i <;> simp [a, b, c, Finsupp.single_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [hiff]
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · simp [h0, h1, Polynomial.coeff_C_mul_X_pow, eq_comm]
      · simp [h1, zero_pow h1]
    · simp [h0, zero_pow h0]
  unfold polynomialPadicAlgCl
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, Finset.sum_congr rfl fun m _ => key m,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem sumLtOne_11 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (normLeMax_26 _ _).trans_lt (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem derivativeLtOne_2 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) : ‖(polynomialPadicAlgCl Φ).derivative.eval t‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  apply sumLtOne_11
  intro i _
  rw [Polynomial.coeff_derivative, coeffIdentity_311, norm_mul, norm_mul, norm_pow]
  have hn : ‖((i : PadicAlgCl p) + 1)‖ ≤ 1 :=
    normLeOneInProof_46 (S := ∅) (by simp)
      (Subring.add_mem _ (natCast_mem _ i) (Subring.one_mem _))
  rcases i with _ | i
  · simpa using h1
  · calc ‖Φ.coeff (Finsupp.single 2 (i + 1 + 1))‖ * ‖((((i + 1 : ℕ)) : PadicAlgCl p) + 1)‖ *
          ‖t‖ ^ (i + 1) ≤ 1 * 1 * ‖t‖ ^ (i + 1) := by
          gcongr
          exact hint _
      _ < 1 := by simpa using pow_lt_one₀ (norm_nonneg t) ht (Nat.succ_ne_zero i)

def mvPolynomialPadicAlgCl_3 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t v : PadicAlgCl p) : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)
  | 0 => MvPolynomial.C t
  | N + 1 => mvPolynomialPadicAlgCl_3 Φ t v N + MvPolynomial.C v *
      ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
        mvPolynomialPadicAlgCl_3 Φ t v N)

theorem mvPolynomialLeAdd_20 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (intermediateFieldFrame : Subring (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ intermediateFieldFrame) (t v : PadicAlgCl p)
    (ht : t ∈ intermediateFieldFrame) (hvImpl : v ∈ intermediateFieldFrame) (oneLeExpExp : MvPolynomial.eval ![0, 0, t] Φ = t)
    (huv : v * (1 - (polynomialPadicAlgCl Φ).derivative.eval t) = 1) (N : ℕ) :
    mvPolynomialPadicAlgCl_3 Φ t v N ∈ subringMvPolynomial_15 intermediateFieldFrame ∧
      mvPolynomialPadicAlgCl_3 Φ t v N - MvPolynomial.C t ∈ idealMvPolynomial_52 p ∧
      ∀ m ∈ ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
        mvPolynomialPadicAlgCl_3 Φ t v N).support, N + 1 ≤ m 0 + m 1 := by
  induction N with
  | zero =>
    refine ⟨mvPolynomialMembership_61 intermediateFieldFrame ht, by simp [mvPolynomialPadicAlgCl_3], ?_⟩
    rw [zero_add, ← supportIff_12]
    have := addSubmonoidMembership_3 _ _ (idealIdentity_76 Φ) t
    rwa [evalEqMvPolynomial_7, oneLeExpExp] at this
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hE1 : (polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
        mvPolynomialPadicAlgCl_3 Φ t v N ∈ idealMvPolynomial_52 p :=
      (supportIff_12 _).mpr fun m hm => le_trans (by omega) (h3 m hm)
    have hIndepGt_2 : (polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
        mvPolynomialPadicAlgCl_3 Φ t v N ∈ subringMvPolynomial_15 intermediateFieldFrame := by
      refine Subring.sub_mem _ ?_ h1
      rw [evalEqMvPolynomial_15]
      exact mvPolynomialMembership_56 intermediateFieldFrame Φ hΦ _ h1
    have hstepImpl : mvPolynomialPadicAlgCl_3 Φ t v (N + 1) = mvPolynomialPadicAlgCl_3 Φ t v N +
        MvPolynomial.C v * ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
          mvPolynomialPadicAlgCl_3 Φ t v N) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hstepImpl]
      exact Subring.add_mem _ h1 (Subring.mul_mem _ (mvPolynomialMembership_61 intermediateFieldFrame hvImpl) hIndepGt_2)
    · rw [hstepImpl, add_sub_right_comm]
      exact Ideal.add_mem _ h2 (Ideal.mul_mem_left _ _ hE1)
    · obtain ⟨k, hk⟩ := Polynomial.binomExpansion (polynomialMvPolynomial_69 Φ)
        (mvPolynomialPadicAlgCl_3 Φ t v N) (MvPolynomial.C v *
          ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
            mvPolynomialPadicAlgCl_3 Φ t v N))
      have hQ : (polynomialMvPolynomial_69 Φ).derivative.eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
          MvPolynomial.C ((polynomialPadicAlgCl Φ).derivative.eval t) ∈
            idealMvPolynomial_52 p := by
        have hsplit := Ideal.add_mem _ (show (polynomialMvPolynomial_69 Φ).derivative.eval
            (mvPolynomialPadicAlgCl_3 Φ t v N) - (polynomialMvPolynomial_69 Φ).derivative.eval
              (MvPolynomial.C t) ∈ idealMvPolynomial_52 p from by
            obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (mvPolynomialPadicAlgCl_3 Φ t v N)
              (MvPolynomial.C t) (polynomialMvPolynomial_69 Φ).derivative
            rw [hc]
            exact Ideal.mul_mem_right _ _ h2)
          (addSubmonoidMembership_3 (polynomialMvPolynomial_69 Φ).derivative
            (polynomialPadicAlgCl Φ).derivative (by
            rw [← Polynomial.derivative_map, idealIdentity_76,
              Polynomial.derivative_map]) t)
        rwa [sub_add_sub_cancel] at hsplit
      have huv' : MvPolynomial.C v *
          (1 - MvPolynomial.C ((polynomialPadicAlgCl Φ).derivative.eval t)) =
            (1 : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
        have := congrArg (MvPolynomial.C (σ := Fin 3)) huv
        simpa [map_mul, map_sub] using this
      rw [hstepImpl]
      have hidImpl : (polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N +
          MvPolynomial.C v * ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
            mvPolynomialPadicAlgCl_3 Φ t v N)) - (mvPolynomialPadicAlgCl_3 Φ t v N +
          MvPolynomial.C v * ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
            mvPolynomialPadicAlgCl_3 Φ t v N)) =
          ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
            mvPolynomialPadicAlgCl_3 Φ t v N) *
            (((polynomialMvPolynomial_69 Φ).derivative.eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
              MvPolynomial.C ((polynomialPadicAlgCl Φ).derivative.eval t)) *
                MvPolynomial.C v) +
          ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
            mvPolynomialPadicAlgCl_3 Φ t v N) *
            (((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
              mvPolynomialPadicAlgCl_3 Φ t v N) * (k * MvPolynomial.C v ^ 2)) := by
        linear_combination hk - ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
          mvPolynomialPadicAlgCl_3 Φ t v N) * huv'
      rw [hidImpl]
      apply mLeAdd
      · have := addBound_674 _ _ h3
          (mLeAdd_3 1 _ (MvPolynomial.C v) ((supportIff_12 _).mp hQ))
        intro m hm
        have := this m hm
        omega
      · have := addBound_674 _ _ h3 (mLeAdd_3 (N + 1) _ (k * MvPolynomial.C v ^ 2) h3)
        intro m hm
        have := this m hm
        omega

theorem mvPolynomialEqZero_104 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) (oneLeExpExp : MvPolynomial.eval ![0, 0, t] Φ = t) :
    ∃ S : Set (PadicAlgCl p), S.Finite ∧ (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      ∃ e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p),
        (∀ N m, (e N).coeff m ∈ Subring.closure S) ∧ (∀ N m, ‖(e N).coeff m‖ ≤ 1) ∧
        (∀ N, ∀ m ∈ (e N).support, m 2 = 0) ∧ (∀ N, ‖(e N).coeff 0‖ < 1) ∧
        (∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) ∧
        ∀ N m, m 0 + m 1 ≤ N → (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m = 0 := by
  have hd := derivativeLtOne_2 Φ hint h1 t ht
  have hu : ‖1 - (polynomialPadicAlgCl Φ).derivative.eval t‖ = 1 := normEqOne_49 hd
  have hu0 : 1 - (polynomialPadicAlgCl Φ).derivative.eval t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have huv : (1 - (polynomialPadicAlgCl Φ).derivative.eval t)⁻¹ *
      (1 - (polynomialPadicAlgCl Φ).derivative.eval t) = 1 := inv_mul_cancel₀ hu0
  have submoduleZMod_125 : ‖(1 - (polynomialPadicAlgCl Φ).derivative.eval t)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hu, inv_one]
  set v := (1 - (polynomialPadicAlgCl Φ).derivative.eval t)⁻¹ with hvdef
  set S : Set (PadicAlgCl p) :=
    ((Φ.support.image Φ.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ∪ {t, v} with hS
  have hSn : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    simp only [hS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe] at hs
    rcases hs with ⟨m, -, rfl⟩ | rfl | rfl
    · exact hint m
    · exact ht.le
    · exact submoduleZMod_125
  have hCoeffIdentity_17 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    coeffMemSubring_3 Φ S Set.subset_union_left
  have hinv := fun N => mvPolynomialLeAdd_20 Φ (Subring.closure S) hCoeffIdentity_17 t v
    (Subring.subset_closure (by simp [hS])) (Subring.subset_closure (by simp [hS])) oneLeExpExp huv N
  refine ⟨S, (Finset.finite_toSet _).union (Set.toFinite _), hSn,
    mvPolynomialPadicAlgCl_3 Φ t v, fun N m => ((hinv N).1.1 m),
    fun N m => normLeOneInProof_46 hSn ((hinv N).1.1 m), fun N => (hinv N).1.2, ?_, ?_, ?_⟩
  · intro N
    have h := (supportIff_12 _).mp (hinv N).2.1
    have h0 : (mvPolynomialPadicAlgCl_3 Φ t v N - MvPolynomial.C t).coeff 0 = 0 := by
      by_contra hNeInProof
      have := h 0 (MvPolynomial.mem_support_iff.mpr hNeInProof)
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, sub_eq_zero] at h0
    rw [h0]
    exact ht
  · intro N m hm
    have hlowImpl := mLeAdd_3 (N + 1) _ (MvPolynomial.C v) (hinv N).2.2
    have hz : (((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
        mvPolynomialPadicAlgCl_3 Φ t v N) * MvPolynomial.C v).coeff m = 0 := by
      by_contra hNeInProof
      have := hlowImpl m (MvPolynomial.mem_support_iff.mpr hNeInProof)
      omega
    show (mvPolynomialPadicAlgCl_3 Φ t v N + MvPolynomial.C v *
      ((polynomialMvPolynomial_69 Φ).eval (mvPolynomialPadicAlgCl_3 Φ t v N) -
        mvPolynomialPadicAlgCl_3 Φ t v N)).coeff m = _
    rw [MvPolynomial.coeff_add, mul_comm, hz, add_zero]
  · intro N m hm
    rw [← evalEqMvPolynomial_15]
    by_contra hNeInProof
    have := (hinv N).2.2 m (MvPolynomial.mem_support_iff.mpr hNeInProof)
    omega

theorem mvPolynomialIffCoeff_5 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (intermediateFieldInProof_13 p))
    (P : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) :
    P ∈ (MvPolynomial.map intermediateFieldFrame.subtype).range ↔ ∀ m, P.coeff m ∈ intermediateFieldFrame := by
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : P.coeff m = 0
    · rw [hm]
      exact intermediateFieldFrame.zero_mem
    · obtain ⟨y, hy⟩ := h (MvPolynomial.coeff_mem_coeffs m hm)
      rw [← hy]
      exact y.2
  · intro h c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩

theorem mvPolynomialIffSupport_2 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) :
    P ∈ MvPolynomial.supported (intermediateFieldInProof_13 p) {i : Fin 3 | i ≠ 2} ↔ ∀ m ∈ P.support, m 2 = 0 := by
  rw [MvPolynomial.mem_supported]
  constructor
  · intro h m hm
    by_contra h2
    have h2' : (2 : Fin 3) ∈ P.vars :=
      (MvPolynomial.mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h2⟩
    exact (h h2') rfl
  · intro h i hi
    obtain ⟨m, hm, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    rintro rfl
    exact Finsupp.mem_support_iff.mp hi (h m hm)

theorem mvPolynomialEqSupport_31 {p : ℕ} [Fact p.Prime] (e A : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)), MvPolynomial.X 1, e] A =
      ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * e ^ m 2) := by
  rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_three, MvPolynomial.algebraMap_eq, mul_assoc]

theorem aEqSupport_2 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) :
    A = ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
      (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
  rw [← mvPolynomialEqSupport_31]
  have hX : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] :
      Fin 3 → MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]

theorem sumLtOne_9 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → intermediateFieldInProof_13 p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (normLeMax_26 _ _).trans_lt
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem coeffEqSupport_14 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) :
    A.coeff (Finsupp.single 2 1) =
      ∑ m ∈ A.support, A.coeff m * if m = Finsupp.single 2 1 then 1 else 0 := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp h

theorem coeffLtNorm {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subring (PadicAlgCl p)) (A e : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, A.coeff m ∈ intermediateFieldFrame) (he : ∀ m, e.coeff m ∈ intermediateFieldFrame) :
    ∃ S : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, S.coeff m ∈ intermediateFieldFrame) ∧ (∀ m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).coeff m ∈ intermediateFieldFrame) ∧
      A = MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A + (MvPolynomial.X 2 - e) * S ∧
      ((∀ m ∈ e.support, m 2 = 0) → ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).support, m 2 = 0) ∧
      ((∀ m, ‖A.coeff m‖ ≤ 1) → (∀ m, ‖e.coeff m‖ ≤ 1) → ‖e.coeff 0‖ < 1 →
        ‖S.coeff 0 - A.coeff (Finsupp.single 2 1)‖ < 1) := by
  classical
  have hT : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ intermediateFieldFrame) →
      P ∈ (MvPolynomial.map intermediateFieldFrame.subtype).range := fun P h => (mvPolynomialIffCoeff_5 intermediateFieldFrame P).mpr h
  have hC : ∀ m, (MvPolynomial.C (A.coeff m) : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map intermediateFieldFrame.subtype).range := by
    intro m
    refine hT _ fun n => ?_
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hA m
    · exact intermediateFieldFrame.zero_mem
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map intermediateFieldFrame.subtype).range := fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hE : e ∈ (MvPolynomial.map intermediateFieldFrame.subtype).range := hT e he
  refine ⟨∑ m ∈ A.support, MvPolynomial.C (A.coeff m) * (MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1 * ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * e ^ (m 2 - 1 - i)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (mvPolynomialIffCoeff_5 intermediateFieldFrame _).mp ?_
    refine Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (Subring.sum_mem _ fun i _ => mul_mem (pow_mem (hX 2) _)
      (pow_mem hE _)))
  · refine (mvPolynomialIffCoeff_5 intermediateFieldFrame _).mp ?_
    rw [mvPolynomialEqSupport_31]
    exact Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (pow_mem hE _))
  · conv_lhs => rw [aEqSupport_2 A]
    rw [mvPolynomialEqSupport_31, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (-(MvPolynomial.C (A.coeff m) * MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1)) * geom_sum₂_mul (MvPolynomial.X 2) e (m 2)
  · intro he2Impl
    refine (mvPolynomialIffSupport_2 _).mp ?_
    have hEImpl := (mvPolynomialIffSupport_2 e).mpr he2Impl
    have hX' : ∀ i : Fin 3, i ≠ 2 → (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
        MvPolynomial.supported (PadicAlgCl p) {i : Fin 3 | i ≠ 2} :=
      fun i hi => MvPolynomial.X_mem_supported.mpr hi
    rw [mvPolynomialEqSupport_31]
    refine Subalgebra.sum_mem _ fun m _ => mul_mem ?_ (mul_mem (mul_mem
      (pow_mem (hX' 0 (by decide)) _) (pow_mem (hX' 1 (by decide)) _)) (pow_mem hEImpl _))
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  · intro hA1 _ he0
    rw [← MvPolynomial.constantCoeff_eq] at he0 ⊢
    simp only [map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    rw [coeffEqSupport_14 A, ← Finset.sum_sub_distrib]
    refine sumLtOne_9 _ _ fun m _ => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA1 m)).trans_lt ?_
    by_cases hm : m = Finsupp.single 2 1
    · subst hm
      simp
    simp only [hm, ↓reduceIte, sub_zero]
    by_cases h0 : m 0 = 0
    swap
    · simp [zero_pow h0]
    by_cases h1 : m 1 = 0
    swap
    · simp [zero_pow h1]
    have h2 : m 2 ≠ 1 := fun h2 => hm (by
      ext i
      fin_cases i <;> simp [h0, h1, h2])
    rw [h0, h1, pow_zero, one_mul, one_mul]
    refine sumLtOne_9 _ _ fun i hi => ?_
    rcases i with _ | i
    · rw [Finset.mem_range] at hi
      rw [pow_zero, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) he0 (by omega)
    · simp

def idealMvPolynomial_55 {p : ℕ} [Fact p.Prime] (N : ℕ) :
    Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | ∀ m ∈ P.support, N < m 0 + m 1}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    exacts [hP m h, hQ m h]
  smul_mem' := by
    intro c P hP m hm
    rw [smul_eq_mul] at hm
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul c P hm)
    have := hP b hb
    simp only [Finsupp.add_apply]
    omega

theorem supportIff_11 {p : ℕ} [Fact p.Prime] (N : ℕ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ idealMvPolynomial_55 N ↔ ∀ m ∈ P.support, N < m 0 + m 1 :=
  Iff.rfl

theorem subMembership_47 {p : ℕ} [Fact p.Prime]
    (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) (N : ℕ) :
    ∀ N', N ≤ N' → e N' - e N ∈ idealMvPolynomial_55 N := by
  intro N' hN
  induction N', hN using Nat.le_induction with
  | base => rw [sub_self]; exact Ideal.zero_mem _
  | succ k hk ih =>
    have hstepImpl : e (k + 1) - e k ∈ idealMvPolynomial_55 (p := p) N := by
      rw [supportIff_11]
      intro m hm
      by_contra h
      rw [not_lt] at h
      apply MvPolynomial.mem_support_iff.1 hm
      rw [MvPolynomial.coeff_sub, he k m (by omega), sub_self]
    have := Ideal.add_mem _ hstepImpl ih
    rwa [sub_add_sub_cancel] at this

theorem mvPolynomialIdentity_359 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) :
    ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N →
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N'] A).coeff m = (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A).coeff m := by
  intro N N' m hN hm
  set J := idealMvPolynomial_55 (p := p) N
  have key : (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N']) =
      (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N]) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.bind₁_X_right, Ideal.Quotient.mkₐ_eq_mk]
    apply Ideal.Quotient.eq.2
    fin_cases i
    · simp
    · simp
    · simpa using subMembership_47 e he N N' hN
  have h2 := congrArg (fun φ => φ A) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  have hmem := Ideal.Quotient.eq.1 h2
  rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
  by_contra h
  have := (supportIff_11 N _).1 hmem m (MvPolynomial.mem_support_iff.2 h)
  omega

def expInProof_126 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)

theorem xIdentity_178 (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]

theorem expIdentity_207 (x : ℝ) (k : ℤ) :
    expInProof_126 (mk x k) = Real.exp x := by
  rw [expInProof_126, if_neg (valueNeZero_93 x k), xIdentity_178]

theorem monotoneExp : Monotone expInProof_126 := by
  intro a b h
  by_cases ha : a = 0
  · rw [expInProof_126, if_pos ha]
    unfold expInProof_126
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le')
  have h' : mk (logLeNatAbs a) (-primrecSucc a) ≤ mk (logLeNatAbs b) (-primrecSucc b) := by rwa [← multiplicativeIdentity ha, ← multiplicativeIdentity hb]
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, expIdentity_207, expIdentity_207]
  rw [lieEqFinrank] at h'
  rcases h' with h' | ⟨h', -⟩
  · exact Real.exp_le_exp.mpr h'.le
  · exact Real.exp_le_exp.mpr h'.le

theorem expIdentity_235 (a b : Γ) :
    expInProof_126 (a * b) = expInProof_126 a * expInProof_126 b := by
  by_cases ha : a = 0
  · simp [expInProof_126, ha]
  by_cases hb : b = 0
  · simp [expInProof_126, hb]
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, mulEqAdd_5, expIdentity_207, expIdentity_207,
    expIdentity_207, Real.exp_add]

theorem expIdentity_312 (a : Γ) (n : ℕ) :
    expInProof_126 (a ^ n) = expInProof_126 a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Γ) = mk 0 0 from rfl, expIdentity_207,
      Real.exp_zero]
  | succ n ih => rw [pow_succ, pow_succ, expIdentity_235, ih]

theorem expIdentity_206 (a b : Γ) (hb : b ≠ 0) :
    expInProof_126 (a / b) = expInProof_126 a / expInProof_126 b := by
  have hpos : 0 < expInProof_126 b := by
    rw [expInProof_126, if_neg hb]; exact Real.exp_pos _
  rw [eq_div_iff hpos.ne', ← expIdentity_235, div_mul_cancel₀ a hb]

theorem expEqNorm_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    expInProof_126 (v (algebraMap (PadicAlgCl p) F t)) = ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, expInProof_126]
  have h0 : v (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [expInProof_126, if_neg h0, hn, Real.exp_log (norm_pos_iff.mpr ht)]

theorem prodIdentityLeMax {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p}
    (hρ : IntegralIdentityLogCondition c 0 ρ) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (η : F) (C : PadicAlgCl p) (N : ℕ)
    (h : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1))) :
    ∀ k : ℤ, ‖prodIdentity_3 c G k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
  intro k
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hCBound_4 : ‖c‖ < ‖ρ‖ := by
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr kInProof
  have shiftInProof_7 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hAlgebraMapNeRoot_3
  have hValuationEqOne_3 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.algebraicIndependentIdentity 0 ρ hρ X
    simp only [Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, map_one,
      aeval_X, map_zero, sub_zero, map_div₀] at h1
    exact (div_eq_one_iff_eq shiftInProof_7).mp h1
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hValuationEqOne_3
    exact shiftInProof_7 hValuationEqOne_3.symm
  have hPolynomialEqLtOfLeOfNe : H.v 0 ρ z ≠ 0 := by rw [hValuationEqOne_3]; exact shiftInProof_7
  have hExpEqNorm : expInProof_126 (H.v 0 ρ z) = ‖ρ‖ := by
    rw [hValuationEqOne_3, expEqNorm_2 _ (H.norm 0 ρ)]
  have hExpIdentity_91 : expInProof_126 (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) =
      ‖c‖ / ‖ρ‖ := by
    rw [map_div₀, expIdentity_206 _ _ hPolynomialEqLtOfLeOfNe, expEqNorm_2 _ (H.norm 0 ρ), hExpEqNorm]
  have hbdImpl := monotoneExp h
  rw [monotoneExp.map_max, expIdentity_312, monotoneExp.map_max,
    expEqNorm_2 _ (H.norm 0 ρ), hExpEqNorm, hExpIdentity_91] at hbdImpl
  obtain ⟨M, hM1, hMk⟩ : ∃ M : ℕ, (∀ m ∈ G.support, m 1 ≤ M) ∧ k.natAbs ≤ M :=
    ⟨G.support.sup (fun m => m 1) + k.natAbs,
      fun m hm => le_add_right (Finset.le_sup (f := fun m => m 1) hm), le_add_left le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨(M + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : (PadicAlgCl p)[X] :=
    ∑ m ∈ G.support, Polynomial.C (G.coeff m * c ^ m 1) * X ^ (M + m 0 - m 1)
  have hSumMemRange : P.coeff n = prodIdentity_3 c G k * c ^ (-k).toNat := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [prodIdentity_3, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ ?_
    · ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [mul_assoc, ← pow_add]
      congr 2
      have := hM1 m hm.1
      have := hm.2
      omega
  have hP : aeval z P =
      z ^ M * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := hG m hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hM1 m hm)
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [hr, show m 1 + r + m 0 - m 1 = r + m 0 by omega]
    have hzmImpl : z ^ m 1 ≠ 0 := pow_ne_zero _ hz0Impl
    rw [div_pow, pow_add]
    field_simp
    ring
  have hex : ex 0 P = P := by simp [ex]
  have key : ‖P.coeff n‖ * ‖ρ‖ ^ n ≤
      ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    by_cases h0 : P.coeff n = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hDominantModulusEqLtOfLeOfNe.le _) ((norm_nonneg _).trans (le_max_left _ _))
    have hle := logBound_516 0 (Real.log ‖ρ‖) 0 P n (by rwa [hex])
    rw [← mvPolynomialLePow_4 H hρ P, hP, map_mul, map_pow, hex] at hle
    have h3 := monotoneExp hle
    rw [expIdentity_207, expIdentity_235, expIdentity_312, hExpEqNorm,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr h0), ← Real.log_pow,
      Real.exp_log (pow_pos hDominantModulusEqLtOfLeOfNe n)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hbdImpl (pow_nonneg hDominantModulusEqLtOfLeOfNe.le _))
  have hM : ‖prodIdentity_3 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := by
    rw [hSumMemRange, norm_mul, norm_pow, wt]
    split_ifs with hk
    · have ht : (-k).toNat = 0 := by omega
      have hn' : n = M + k.toNat := by omega
      rw [ht, hn', pow_zero, mul_one, pow_add]
      ring
    · have hn' : M = n + (-k).toNat := by omega
      rw [hn', pow_add, div_pow]
      field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hDominantModulusEqLtOfLeOfNe M)
  calc ‖prodIdentity_3 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := hM
    _ ≤ ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := key
    _ = _ := mul_comm _ _

theorem prodIdentityEqFilter {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) (S : Finset (Fin 3 →₀ ℕ))
    (hS : G.support ⊆ S) :
    prodIdentity_3 c G k = ∑ m ∈ S.filter (fun m => (m 0 : ℤ) - m 1 = k),
      G.coeff m * c ^ min (m 0) (m 1) := by
  unfold prodIdentity_3
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro m hmSImpl hm
  have hk := (Finset.mem_filter.mp hmSImpl).2
  have hG : m ∉ G.support := fun h => hm (Finset.mem_filter.mpr ⟨h, hk⟩)
  rw [show G.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hG, zero_mul]

theorem prodIdentityLeNorm_2 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1)
    (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (N N' t : ℕ) (k : ℤ) (hN : N ≤ N') (hk : (k.natAbs : ℤ) + 2 * t ≤ N) :
    ‖prodIdentity_3 c (G N') k - prodIdentity_3 c (G N) k‖ ≤ ‖c‖ ^ t := by
  rw [prodIdentityEqFilter c (G N') k ((G N).support ∪ (G N').support)
      Finset.subset_union_right,
    prodIdentityEqFilter c (G N) k ((G N).support ∪ (G N').support)
      Finset.subset_union_left, ← Finset.sum_sub_distrib]
  apply sumLeR_5 _ _ _ (pow_nonneg (norm_nonneg _) _)
  intro m hm
  have hmkImpl := (Finset.mem_filter.mp hm).2
  rw [← sub_mul]
  by_cases hlowImpl : m 0 + m 1 ≤ N
  · rw [hstab N N' m hN hlowImpl, sub_self, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    have h1 : ‖(G N').coeff m - (G N).coeff m‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (normLeMax_26 _ _).trans (max_le (hint _ _) (by rw [norm_neg]; exact hint _ _))
    have h2 : t ≤ min (m 0) (m 1) := by omega
    have h3 : ‖c‖ ^ min (m 0) (m 1) ≤ ‖c‖ ^ t :=
      pow_le_pow_of_le_one (norm_nonneg _) hc1.le h2
    calc ‖(G N').coeff m - (G N).coeff m‖ * ‖c‖ ^ min (m 0) (m 1) ≤ 1 * ‖c‖ ^ t :=
          mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖c‖ ^ t := one_mul _

theorem normStrictBound_19 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (k : ℤ) {q : ℝ} (hq : q < 1) :
    ∃ ρ : PadicAlgCl p, ‖c‖ < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ q < wt c ρ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hTotalDegreeLePow : 0 < ‖c‖ ^ k.natAbs := pow_pos hc0 _
  have hq' : max q 0 < 1 := max_lt hq one_pos
  obtain ⟨j0Impl, hj0⟩ := exists_pow_lt_of_lt_one hTotalDegreeLePow hq'
  have hj : max q 0 ^ (j0Impl + 2) < ‖c‖ ^ k.natAbs :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_max_right _ _) hq'.le (by omega)) hj0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < j0Impl + 2 by omega)
  have hxn : ‖x‖ ^ (j0Impl + 2) = ‖c‖ := by rw [← norm_pow, hx]
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    exact hc (by rw [← hx]; simp)
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := j0Impl + 2)
    linarith
  have hcx : ‖c‖ < ‖x‖ := by
    rw [← hxn, pow_succ]
    have := pow_lt_one₀ hx0.le hx1 (show j0Impl + 1 ≠ 0 by omega)
    nlinarith
  have hw : q < ‖x‖ ^ k.natAbs := by
    by_contra h
    push Not at h
    have h' := pow_le_pow_left₀ (pow_nonneg hx0.le _) (h.trans (le_max_left q 0)) (j0Impl + 2)
    rw [← pow_mul, mul_comm, pow_mul, hxn] at h'
    linarith
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨x, hcx, hx1, ?_⟩
    unfold wt
    rw [if_pos hk, show k.toNat = k.natAbs by omega]
    exact hw
  · refine ⟨c / x, ?_, ?_, ?_⟩
    · rw [norm_div, lt_div_iff₀ hx0]
      nlinarith
    · rw [norm_div, div_lt_one hx0]
      exact hcx
    · unfold wt
      rw [if_neg (not_le.mpr hk), norm_div, div_div_cancel₀ hc0.ne',
        show (-k).toNat = k.natAbs by omega]
      exact hw

theorem prodIdentityLeNorm {p : ℕ} [Fact p.Prime] (c C : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    (hC : C ≠ 0) (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 →
      ∀ k : ℤ, ‖prodIdentity_3 c (G N) k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1))) :
    ∀ M : ℕ, ∃ N, M ≤ N ∧ ∀ k : ℤ, |k| ≤ M → ‖prodIdentity_3 c (G N) k‖ ≤ ‖C‖ := by
  intro M
  have hC0Impl : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hC0Impl hc1
  refine ⟨M + 2 * t, by omega, fun k hk => ?_⟩
  have hk' : (k.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hk
  by_contra hcon
  push Not at hcon
  have hL0Impl : 0 < ‖prodIdentity_3 c (G (M + 2 * t)) k‖ := hC0Impl.trans hcon
  obtain ⟨ρ, algebraMapInProof_148, algebraMapInProof_151, hw⟩ :=
    normStrictBound_19 c hc hc1 k (q := ‖C‖ / ‖prodIdentity_3 c (G (M + 2 * t)) k‖)
      ((div_lt_one hL0Impl).mpr hcon)
  have kInProof : 0 < ‖ρ‖ := hc0.trans algebraMapInProof_148
  have hr1 : max ‖ρ‖ (‖c‖ / ‖ρ‖) < 1 := max_lt algebraMapInProof_151 ((div_lt_one kInProof).mpr algebraMapInProof_148)
  have hr0 : 0 ≤ max ‖ρ‖ (‖c‖ / ‖ρ‖) := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC0Impl hr1
  have hrN : max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (M + 2 * t + n + 1) ≤ ‖C‖ :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans hn.le
  have hb' : ‖prodIdentity_3 c (G (M + 2 * t + n)) k‖ * wt c ρ k ≤ ‖C‖ :=
    (hb (M + 2 * t + n) ρ algebraMapInProof_148 algebraMapInProof_151 k).trans (max_le le_rfl hrN)
  have hd := prodIdentityLeNorm_2 c hc1 G hint hstab (M + 2 * t) (M + 2 * t + n) t k
    (by omega) (by push_cast; omega)
  have hle : ‖prodIdentity_3 c (G (M + 2 * t)) k‖ ≤ ‖prodIdentity_3 c (G (M + 2 * t + n)) k‖ := by
    have e : prodIdentity_3 c (G (M + 2 * t)) k = prodIdentity_3 c (G (M + 2 * t + n)) k +
        -(prodIdentity_3 c (G (M + 2 * t + n)) k - prodIdentity_3 c (G (M + 2 * t)) k) := by ring
    have h := normLeMax_26 (prodIdentity_3 c (G (M + 2 * t + n)) k)
      (-(prodIdentity_3 c (G (M + 2 * t + n)) k - prodIdentity_3 c (G (M + 2 * t)) k))
    rw [← e, norm_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · exact absurd (h.trans (hd.trans ht.le)) (not_le.mpr hcon)
  have hw0 : 0 ≤ wt c ρ k := by
    unfold wt
    split_ifs <;> positivity
  have h2 := (div_lt_iff₀ hL0Impl).mp hw
  nlinarith [mul_le_mul_of_nonneg_right hle hw0]

theorem powEqMin_2 {F : Type} [Field F] (z c : F) (hz : z ≠ 0) (a b : ℕ) :
    z ^ a * (c / z) ^ b = c ^ min a b *
      (if 0 ≤ (a : ℤ) - b then z ^ ((a : ℤ) - b).toNat else (c / z) ^ (-((a : ℤ) - b)).toNat) := by
  have e : z * (c / z) = c := by field_simp
  rcases le_or_gt b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (0 : ℤ) ≤ ((b + d : ℕ) : ℤ) - b := by push_cast; omega
    have h2 : (((b + d : ℕ) : ℤ) - b).toNat = d := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_right (by omega), pow_add, mul_comm (z ^ b) (z ^ d), mul_assoc,
      ← mul_pow, e, mul_comm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ¬ (0 : ℤ) ≤ (a : ℤ) - ((a + d + 1 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (-((a : ℤ) - ((a + d + 1 : ℕ) : ℤ))).toNat = d + 1 := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_left (by omega), add_assoc, pow_add, ← mul_assoc, ← mul_pow, e]

theorem mvPolynomialEqCoeff_27 {p : ℕ} [Fact p.Prime] (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (s : Finset (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    (∑ n ∈ s, MvPolynomial.monomial n (G.coeff n)).coeff m = if m ∈ s then G.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem mvPolynomialEqIcc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z η : F) (hz : z ≠ 0) (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (∑ n ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
        MvPolynomial.monomial n (G.coeff n)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, algebraMap (PadicAlgCl p) F (prodIdentity_3 c G k) *
        (if 0 ≤ k then z ^ k.toNat else (algebraMap (PadicAlgCl p) F c / z) ^ (-k).toNat) := by
  rw [map_sum]
  have htermImpl : ∀ m ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.monomial m (G.coeff m)) =
      algebraMap (PadicAlgCl p) F (G.coeff m * c ^ min (m 0) (m 1)) *
        (if 0 ≤ (m 0 : ℤ) - m 1 then z ^ ((m 0 : ℤ) - m 1).toNat
          else (algebraMap (PadicAlgCl p) F c / z) ^ (-((m 0 : ℤ) - m 1)).toNat) := by
    intro m hm
    have h2 : m 2 = 0 := hG m (Finset.mem_filter.mp hm).1
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [powEqMin_2 _ _ hz, map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl htermImpl]
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M))
    (t := Finset.Icc (-(M : ℤ)) M) (g := fun m => (m 0 : ℤ) - m 1)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : |k| ≤ M := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [Finset.filter_filter]
    have hs : G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M ∧ (m 0 : ℤ) - m 1 = k) =
        G.support.filter (fun m => (m 0 : ℤ) - m 1 = k) := by
      refine Finset.filter_congr fun m _ => ?_
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hk', h⟩
    rw [hs, prodIdentity_3, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)

theorem coeffMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (hz : z ≠ 0) (c C : PadicAlgCl p) (hC : C ≠ 0) (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) (hb : ∀ k : ℤ, |k| ≤ M → ‖prodIdentity_3 c G k‖ ≤ ‖C‖) :
    ∃ SubmoduleIndepCondition : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, SubmoduleIndepCondition.coeff m = 0 ∨ SubmoduleIndepCondition.coeff m = G.coeff m) ∧
      (∀ m ∈ SubmoduleIndepCondition.support, M < m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (G - SubmoduleIndepCondition) / algebraMap (PadicAlgCl p) F C ∈ detLog z c η := by
  classical
  set s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M) with hs
  set t := G.support.filter (fun m => ¬ |(m 0 : ℤ) - m 1| ≤ M) with ht
  refine ⟨∑ n ∈ t, MvPolynomial.monomial n (G.coeff n), ?_, ?_, ?_⟩
  · intro m
    rw [mvPolynomialEqCoeff_27]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m hm
    rw [MvPolynomial.mem_support_iff, mvPolynomialEqCoeff_27] at hm
    split_ifs at hm with h
    · have h' := (Finset.mem_filter.mp h).2
      rw [abs_le] at h'
      omega
    · exact absurd rfl hm
  · have hsplit : G - ∑ n ∈ t, MvPolynomial.monomial n (G.coeff n) =
        ∑ n ∈ s, MvPolynomial.monomial n (G.coeff n) := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [G.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, mvPolynomialEqIcc z η hz c G hG M]
    set L : MvPolynomial (Fin 3) (PadicAlgCl p) := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      MvPolynomial.monomial
        (if 0 ≤ k then Finsupp.single 0 k.toNat else Finsupp.single 1 (-k).toNat)
        (prodIdentity_3 c G k / C) with hL
    refine ⟨L, 1, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [hL, MvPolynomial.coeff_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk => ?_
      rw [MvPolynomial.coeff_monomial]
      have hk' := hb k (abs_le.mpr (Finset.mem_Icc.mp hk))
      split_ifs <;> first
        | (rw [norm_div, div_le_one (norm_pos_iff.mpr hC)]; exact hk')
        | simp
    · intro m
      rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp
    · rw [map_one, div_one, hL, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h0
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero]
        ring
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring

theorem normLeOneInProof_28 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)}
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1) : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS1 x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (normLeMax_26 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

def idealMvPolynomial_56 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1) : Ideal (MvPolynomial (Fin 3) intermediateFieldFrame) where
  carrier := {Q | ‖((MvPolynomial.constantCoeff Q : intermediateFieldFrame) : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, Subalgebra.coe_add] at *
    exact (normLeMax_26 _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, Subalgebra.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (h _ (MvPolynomial.constantCoeff a).2)).trans_lt hb

theorem mvPolynomialIff_32 {p : ℕ} [Fact p.Prime] {intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p)}
    {h : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1} {Q : MvPolynomial (Fin 3) intermediateFieldFrame} :
    Q ∈ idealMvPolynomial_56 intermediateFieldFrame h ↔
      ‖((MvPolynomial.constantCoeff Q : intermediateFieldFrame) : PadicAlgCl p)‖ < 1 :=
  Iff.rfl

theorem isPrimeInProof_22 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1) : (idealMvPolynomial_56 intermediateFieldFrame h).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, mvPolynomialIff_32]
    simp
  · rw [mvPolynomialIff_32, mvPolynomialIff_32]
    rw [mvPolynomialIff_32, map_mul, Subalgebra.coe_mul, norm_mul] at hab
    by_contra hc
    push_neg at hc
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.1 hc.2))

def idealInProof_52 {L F : Type} [CommRing L] [Field F] (f : L →+* F) (T : Set F)
    (h0 : (0 : F) ∈ T) (hring : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T)
    (hf : ∀ y, f y ∈ T) (C : F) : Ideal L where
  carrier := {x | f x / C ∈ T}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, add_div] at *
    exact (hring _ ha _ hb).2
  zero_mem' := by simp [h0]
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_div_assoc] at *
    exact (hring _ (hf a) _ hb).1

theorem idealIff_19 {L F : Type} [CommRing L] [Field F] {f : L →+* F} {T : Set F}
    {h0 : (0 : F) ∈ T} {hring : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T}
    {hf : ∀ y, f y ∈ T} {C : F} {x : L} :
    x ∈ idealInProof_52 f T h0 hring hf C ↔ f x / C ∈ T :=
  Iff.rfl

theorem algebraMapMemJ_2 {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    [P.IsPrime] (I : Ideal R) (hI : I ≤ P) (J : Ideal (Localization.AtPrime P)) (a : R)
    (h : ∀ M : ℕ, ∃ b t : R, b ∉ P ∧ t ∈ I ^ M ∧
      algebraMap R (Localization.AtPrime P) (a * b - t) ∈ J) :
    algebraMap R (Localization.AtPrime P) a ∈ J := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Module.Finite (Localization.AtPrime P) (Localization.AtPrime P ⧸ J) :=
    Module.Finite.quotient _ J
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
    (M := Localization.AtPrime P ⧸ J) (IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) a) :
      Localization.AtPrime P ⧸ J) ∈
        ⨅ i, (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ i •
          (⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro M
    obtain ⟨b, t, hb, ht, hJImpl⟩ := h M
    rw [map_sub, map_mul] at hJImpl
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P)
      (⟨b, hb⟩ : P.primeCompl)
    have e : algebraMap R (Localization.AtPrime P) a =
        (algebraMap R (Localization.AtPrime P) a * algebraMap R (Localization.AtPrime P) b -
          algebraMap R (Localization.AtPrime P) t) * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
            Localization.AtPrime P) + algebraMap R (Localization.AtPrime P) t *
              ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) := by
      rw [sub_mul, sub_add_cancel, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have ht' : algebraMap R (Localization.AtPrime P) t ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
      have hle : Ideal.map (algebraMap R (Localization.AtPrime P)) (I ^ M) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx =>
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr (hI hx)) M
      exact hle (Ideal.mem_map_of_mem _ ht)
    rw [e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).mpr
      (J.mul_mem_right _ hJImpl), zero_add]
    have e2 : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) t *
        ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) :
          Localization.AtPrime P ⧸ J) = (algebraMap R (Localization.AtPrime P) t *
            ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) •
              Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ht') Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

theorem tMemIdeal {R : Type} [CommRing R] (M : ℕ) (t : MvPolynomial (Fin 3) R)
    (ht : ∀ m ∈ t.support, M ≤ m 0 + m 1) :
    t ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) R)) ^ M := by
  rw [t.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have h01Impl := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx0 (m 0)) (Ideal.pow_mem_pow hx1 (m 1))
  rw [← pow_add] at h01Impl
  have hle : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) ≤ m := by
    rw [Finsupp.le_def]
    intro i
    fin_cases i <;> simp
  have e : MvPolynomial.monomial m (t.coeff m) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.monomial (m - (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)))
          (t.coeff m) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      add_tsub_cancel_of_le hle]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (ht m hm) h01Impl)


theorem mvPolynomialMemDetLog_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (S : Set (PadicAlgCl p)) (hS : S.Finite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hring : ∀ x ∈ detLog z c η, ∀ y ∈ detLog z c η, x * y ∈ detLog z c η ∧ x + y ∈ detLog z c η)
    (hB : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, B.coeff m ∈ Subring.closure S) → ‖B.coeff 0‖ = 1 →
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ Subring.closure S) (C : PadicAlgCl p)
    (h : ∀ M : ℕ, ∃ B t : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ q ∈ detLog z c η,
      (∀ m, B.coeff m ∈ Subring.closure S) ∧ (∀ m, t.coeff m ∈ Subring.closure S) ∧
      ‖B.coeff 0‖ = 1 ∧ (∀ m ∈ t.support, M ≤ m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = algebraMap (PadicAlgCl p) F C * q + MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] t) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ detLog z c η := by
  classical
  have hDetLogEqBy : (0 : F) ∈ detLog z c η := by
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  by_cases hC : C = 0
  · subst hC
    rw [map_zero, div_zero]
    exact hDetLogEqBy
  have hC' : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  obtain ⟨intermediateFieldFrame, hR0Impl, hft⟩ : ∃ intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p),
      (∀ x, x ∈ Subring.closure S ↔ x ∈ intermediateFieldFrame) ∧ Algebra.FiniteType ℤ intermediateFieldFrame := by
    refine ⟨Algebra.adjoin ℤ S, fun x => ?_, (Subalgebra.fg_iff_finiteType _).mp ?_⟩
    · constructor
      · intro hx
        exact (Subring.closure_le (t := (Algebra.adjoin ℤ S).toSubring)).mpr
          Algebra.subset_adjoin hx
      · intro hx
        exact (Algebra.adjoin_le (S := subalgebraOfSubring (Subring.closure S))
          Subring.subset_closure) hx
    · rw [← hS.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
  haveI : IsNoetherianRing intermediateFieldFrame := Algebra.FiniteType.isNoetherianRing ℤ intermediateFieldFrame
  have hint : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1 := fun x hx =>
    normLeOneInProof_28 hS1 x ((hR0Impl x).mpr hx)
  haveI hP := isPrimeInProof_22 intermediateFieldFrame hint
  have hlift : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      (∀ m, Q.coeff m ∈ Subring.closure S) →
        ∃ Q' : MvPolynomial (Fin 3) intermediateFieldFrame, MvPolynomial.map intermediateFieldFrame.val.toRingHom Q' = Q := by
    intro Q hQ
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := intermediateFieldFrame.val.toRingHom)).mpr ?_
    intro x hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, (hR0Impl _).mp (hQ m)⟩, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MvPolynomial (Fin 3) intermediateFieldFrame →+* F, ∀ Q, e0 Q =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.map intermediateFieldFrame.val.toRingHom Q) :=
    ⟨(MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]).toRingHom.comp
      (MvPolynomial.map intermediateFieldFrame.val.toRingHom), fun Q => rfl⟩
  have hcoefImpl : ∀ (Q : MvPolynomial (Fin 3) intermediateFieldFrame) m,
      (MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff m = (Q.coeff m : PadicAlgCl p) :=
    fun Q m => MvPolynomial.coeff_map _ _ _
  have hSubtypeEqBy : ∀ (Q : MvPolynomial (Fin 3) intermediateFieldFrame) m,
      (MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff m ∈ Subring.closure S := fun Q m => by
    rw [hcoefImpl]
    exact (hR0Impl _).mpr (Q.coeff m).2
  have hCoeffIdentity_25 : ∀ (Q : MvPolynomial (Fin 3) intermediateFieldFrame) m,
      ‖(MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff m‖ ≤ 1 := fun Q m => by
    rw [hcoefImpl]
    exact hint _ (Q.coeff m).2
  have hNeInProof : ∀ Q ∉ idealMvPolynomial_56 intermediateFieldFrame hint,
      ‖(MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff 0‖ = 1 := by
    intro Q hQ
    rw [mvPolynomialIff_32, not_lt] at hQ
    rw [hcoefImpl]
    exact le_antisymm (hint _ (Q.coeff 0).2) hQ
  have hunit : ∀ y : (idealMvPolynomial_56 intermediateFieldFrame hint).primeCompl, IsUnit (e0 y) := fun y => by
    rw [isUnit_iff_ne_zero, he0]
    exact hB _ (hSubtypeEqBy _) (hNeInProof _ y.2)
  obtain ⟨f, hf, hLocalizationAtPrime⟩ : ∃ f : Localization.AtPrime (idealMvPolynomial_56 intermediateFieldFrame hint) →+* F,
      (∀ r, f (algebraMap _ _ r) = e0 r) ∧ ∀ y, f y ∈ detLog z c η := by
    refine ⟨IsLocalization.lift hunit, fun r => IsLocalization.lift_eq hunit r, fun y => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (idealMvPolynomial_56 intermediateFieldFrame hint).primeCompl y
    have hs : e0 s ≠ 0 := (hunit s).ne_zero
    have e : IsLocalization.lift hunit
        (IsLocalization.mk' (Localization.AtPrime (idealMvPolynomial_56 intermediateFieldFrame hint)) a s) =
          e0 a / e0 s :=
      (IsLocalization.lift_mk'_spec hunit a _ s).mpr (mul_div_cancel₀ _ hs).symm
    rw [e, he0, he0]
    exact ⟨_, _, hCoeffIdentity_25 a, hCoeffIdentity_25 s, hNeInProof _ s.2, rfl⟩
  obtain ⟨A', rfl⟩ := hlift A hA
  have hI : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) intermediateFieldFrame)) ≤ idealMvPolynomial_56 intermediateFieldFrame hint := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> simp [mvPolynomialIff_32]
  have key := algebraMapMemJ_2 (idealMvPolynomial_56 intermediateFieldFrame hint) _ hI
    (idealInProof_52 f (detLog z c η) hDetLogEqBy hring hLocalizationAtPrime (algebraMap (PadicAlgCl p) F C))
    A' ?_
  · rwa [idealIff_19, hf, he0] at key
  · intro M
    obtain ⟨B, t, q, hq, hBS, htS, hB1, htMImpl, heq⟩ := h M
    obtain ⟨B', rfl⟩ := hlift B hBS
    obtain ⟨t', rfl⟩ := hlift t htS
    have indicatorInProof_20 : t' ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 3) intermediateFieldFrame)) ^ M := by
      apply tMemIdeal
      intro m hm
      apply htMImpl
      rw [MvPolynomial.mem_support_iff, hcoefImpl]
      intro h0
      exact (MvPolynomial.mem_support_iff.mp hm) (ZeroMemClass.coe_eq_zero.mp h0)
    refine ⟨B', t', ?_, indicatorInProof_20, ?_⟩
    · rw [mvPolynomialIff_32, not_lt]
      rw [hcoefImpl] at hB1
      exact hB1.ge
    · have e : ∀ x, f x = algebraMap (PadicAlgCl p) F C * q → x ∈
          idealInProof_52 f (detLog z c η) hDetLogEqBy hring hLocalizationAtPrime (algebraMap (PadicAlgCl p) F C) :=
        fun x hx => by
          rw [idealIff_19, hx, mul_div_cancel_left₀ _ hC']
          exact hq
      apply e
      rw [hf, he0, map_sub, map_mul, map_sub, map_mul, heq, add_sub_cancel_right]

end algebraMapMemDetLog_3

theorem algebraMapMemDetLog_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hc : c ≠ 0) (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) {n : F} (hn : n ∈ detLog z c η) {C : PadicAlgCl p}
    (hC : C ≠ 0) (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ detLog z c η := by
  obtain ⟨A, B, coeffInProof_62, hBi, hB0, rfl⟩ := hn
  obtain ⟨ackBound_4, kInProof⟩ := algebraMapMemDetLog_3.existsPadicAlgCl hc hE.thin
  have hz : z ≠ 0 := by
    intro h; apply hE.free; rw [h]; exact isAlgebraic_zero
  have powBoundInProof_77 : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) = 1 := fun ρ hρ =>
    (algebraMapMemDetLog_3.mvPolynomialEqSupport_16 H hF hρ B hBi).2.1 hB0
  have hBDistinct : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    have := powBoundInProof_77 ackBound_4 kInProof
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hCne : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  have algebraMapInProof_153 : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C) ≤ 1 := by
    intro ρ hρ
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
      field_simp
    rw [e1, map_mul, powBoundInProof_77 ρ hρ, mul_one]
    exact hvImpl 0 ρ hρ
  have hring : ∀ x ∈ detLog z c η, ∀ y ∈ detLog z c η, x * y ∈ detLog z c η ∧ x + y ∈ detLog z c η :=
    fun x hx y hy => algebraMapMemDetLog_3.mulMemDetLog_3 hx hy
  have one_le : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have normLeDeriv : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  suffices hmainImpl : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ detLog z c η by
    have h1B : 1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ detLog z c η := ⟨1, B, one_le, hBi, hB0, by rw [map_one]⟩
    have hm := (hring _ hmainImpl _ h1B).1
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * (1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) := by ring
    rw [e1]
    exact hm
  obtain ⟨t0, ht0Impl, hAlgebraMapMvPolynomial⟩ := algebraMapMemDetLog_3.mvPolynomialEqT_2 Φ hE.int hE.zero hE.one
  obtain ⟨S0, hPadicAlgCl_24, hByIdentity_113, e, triMapIntCastEq, heI, heX, he0, hPadicAlgCl_35, hPadicAlgCl_39⟩ :=
    algebraMapMemDetLog_3.mvPolynomialEqZero_104 Φ hE.int hE.one t0 ht0Impl hAlgebraMapMvPolynomial
  obtain ⟨S, hSdef⟩ : ∃ S : Set (PadicAlgCl p),
      S = S0 ∪ ↑(A.support.image A.coeff) ∪ ↑(Φ.support.image Φ.coeff) := ⟨_, rfl⟩
  have hSfLeMul : S.Finite := by
    rw [hSdef]
    exact (hPadicAlgCl_24.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    rw [hSdef] at hs
    rcases hs with (hs | hs) | hs
    · exact hByIdentity_113 s hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact coeffInProof_62 m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hE.int m
  have hASImpl : ∀ m, A.coeff m ∈ Subring.closure S :=
    algebraMapMemDetLog_3.coeffMemSubring_3 A S (fun x hx => by rw [hSdef]; exact Or.inl (Or.inr hx))
  have hCoeffIdentity_17 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    algebraMapMemDetLog_3.coeffMemSubring_3 Φ S (fun x hx => by rw [hSdef]; exact Or.inr hx)
  have hCoeffIdentity_26 : ∀ N m, (e N).coeff m ∈ Subring.closure S := fun N m =>
    Subring.closure_mono (fun x hx => by rw [hSdef]; exact Or.inl (Or.inl hx)) (triMapIntCastEq N m)
  have ub : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := fun x hx => algebraMapMemDetLog_3.normLeOneInProof_46 hS1 hx
  choose padicAlgCl_42 padicAlgCl_33 padicAlgCl_34 padicAlgCl_31 padicAlgCl_44 hCardEqMul using fun N =>
    algebraMapMemDetLog_3.coeffLtNorm (Subring.closure S) Φ (e N) hCoeffIdentity_17 (hCoeffIdentity_26 N)
  choose aevalIdentityEqArithmeticAction padicAlgCl_40 hBallMembership_3 padicAlgCl_29 hPowEqBy_232 hCNotMemAdjoin using fun N =>
    algebraMapMemDetLog_3.coeffLtNorm (Subring.closure S) A (e N) hASImpl (hCoeffIdentity_26 N)
  have hX2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)) = η := by simp
  have hCoeffIdentity_89 : ∀ N, ‖(1 - padicAlgCl_42 N).coeff 0‖ = 1 := by
    intro N
    have h := hCardEqMul N hE.int (heI N) (he0 N)
    have hs : ‖(padicAlgCl_42 N).coeff 0‖ < 1 := by
      have := normLeMax_26 (p := p) ((padicAlgCl_42 N).coeff 0 - Φ.coeff (Finsupp.single 2 1))
        (Φ.coeff (Finsupp.single 2 1))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt h hE.one)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_one]
    exact algebraMapMemDetLog_3.normEqOne_49 hs
  have hCoeffEqBy_26 : ∀ N m, (1 - padicAlgCl_42 N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    refine sub_mem ?_ (padicAlgCl_33 N m)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hMvPolynomialAeval_3 : ∀ N, (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) := by
    intro N
    have h := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (padicAlgCl_31 N)
    simp only [map_add, map_mul, map_sub, hX2] at h
    rw [map_sub, map_sub, map_one]
    have hr : η = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] Φ := hE.root
    linear_combination hr + h
  have hMvPolynomialEqB : ∀ N, ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).support, N < m 0 + m 1 := by
    intro N m hm
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (hPadicAlgCl_39 N m (by omega))
  have hMvPolynomialIdentity_117 : ∀ N m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub]
    exact sub_mem (padicAlgCl_34 N m) (hCoeffIdentity_26 N m)
  have genInProof_25 : ∀ N ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1)) := by
    intro N ρ hρ
    have hB := algebraMapMemDetLog_3.mvPolynomialEqSupport_16 H hF hρ
    have v1 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N)) = 1 := (hB _ (fun m => ub _ (hCoeffEqBy_26 N m))).2.1 (hCoeffIdentity_89 N)
    have dfInProof := (hB _ (fun m => ub _ (hMvPolynomialIdentity_117 N m))).2.2 N (hMvPolynomialEqB N)
    have vS := (hB _ (fun m => ub _ (padicAlgCl_40 N m))).1
    have vandermondeEqProd : H.v 0 ρ (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) = H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N)) := by
      rw [← hMvPolynomialAeval_3 N, map_mul, v1, mul_one]
    have vA : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
      have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * algebraMap (PadicAlgCl p) F C := by field_simp
      rw [e1, map_mul]
      exact mul_le_of_le_one_left' (algebraMapInProof_153 ρ hρ)
    have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (padicAlgCl_29 N)
    simp only [map_add, map_mul, map_sub, hX2] at hA'
    have hDLeG : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A - (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (aevalIdentityEqArithmeticAction N) := by
      linear_combination -hA'
    rw [hDLeG]
    refine (Valuation.map_sub _ _ _).trans (max_le_max vA ?_)
    rw [map_mul, vandermondeEqProd]
    exact (mul_le_of_le_one_right' vS).trans dfInProof
  have hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 → ∀ k : ℤ,
      ‖algebraMapMemDetLog_3.prodIdentity_3 c (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) k‖ * algebraMapMemDetLog_3.wt c ρ k ≤
        max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    intro N ρ h1 h2
    have hρ : IntegralIdentityLogCondition c 0 ρ := by
      refine ⟨Or.inr rfl, ?_, h2, ?_⟩
      · rintro rfl
        rw [norm_zero] at h1
        exact absurd h1 (not_lt.mpr (norm_nonneg _))
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
    exact algebraMapMemDetLog_3.prodIdentityLeMax H hρ _ (hPowEqBy_232 N (heX N)) η C N (genInProof_25 N ρ hρ)
  have hcoefImpl := algebraMapMemDetLog_3.prodIdentityLeNorm c C hc hE.thin hC (fun N => MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)
    (fun N m => ub _ (hBallMembership_3 N m)) (algebraMapMemDetLog_3.mvPolynomialIdentity_359 A e hPadicAlgCl_35) hb
  refine algebraMapMemDetLog_3.mvPolynomialMemDetLog_5 z η c S hSfLeMul hS1 hring ?_ A hASImpl C ?_
  · intro B' hB' hMulNonneg_3 h0
    have := (algebraMapMemDetLog_3.mvPolynomialEqSupport_16 H hF kInProof B' (fun m => ub _ (hB' m))).2.1 hMulNonneg_3
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · intro M
    obtain ⟨N, hMN, hk⟩ := hcoefImpl M
    obtain ⟨SubmoduleIndepCondition, hIsIntegralIdentity_7, hHid, hlo⟩ :=
      algebraMapMemDetLog_3.coeffMemDetLog z η hz c C hC (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) (hPowEqBy_232 N (heX N)) M hk
    have hMvPolynomialIdentity_65 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N) ∈ detLog z c η :=
      ⟨1 - padicAlgCl_42 N, 1, fun m => ub _ (hCoeffEqBy_26 N m), one_le, normLeDeriv, by rw [map_one, div_one]⟩
    refine ⟨1 - padicAlgCl_42 N, SubmoduleIndepCondition * (1 - padicAlgCl_42 N) + (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) * aevalIdentityEqArithmeticAction N,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - SubmoduleIndepCondition) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N),
      (hring _ hlo _ hMvPolynomialIdentity_65).1, hCoeffEqBy_26 N, ?_, hCoeffIdentity_89 N, ?_, ?_⟩
    · intro m
      rw [MvPolynomial.coeff_add]
      refine add_mem (algebraMapMemDetLog_3.coeffMemDep _ _ _ ?_ (hCoeffEqBy_26 N) m)
        (algebraMapMemDetLog_3.coeffMemDep _ _ _ (hMvPolynomialIdentity_117 N) (padicAlgCl_40 N) m)
      intro m'
      rcases hIsIntegralIdentity_7 m' with h | h <;> rw [h]
      · exact zero_mem _
      · exact hBallMembership_3 N m'
    · refine algebraMapMemDetLog_3.mLeAdd M _ _ (algebraMapMemDetLog_3.mLeAdd_3 M _ _ fun m hm => (hHid m hm).le)
        (algebraMapMemDetLog_3.mLeAdd_3 M _ _ fun m hm => ?_)
      exact hMN.trans (hMvPolynomialEqB N m hm).le
    · have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (padicAlgCl_29 N)
      simp only [map_add, map_mul, map_sub, hX2] at hA'
      have hq : algebraMap (PadicAlgCl p) F C * (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - SubmoduleIndepCondition) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N)) =
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] SubmoduleIndepCondition) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N) := by
        rw [map_sub]
        field_simp
      rw [map_add, map_mul, map_mul, hq]
      linear_combination (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N)) * hA' + (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (aevalIdentityEqArithmeticAction N)) * hMvPolynomialAeval_3 N

theorem sMemEval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (x : F) (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ x ≤ 1)
    (hu : ∀ a, subalgebraInProof c a → H.u a x ≤ 1) : x ∈ detLog z c η := by
  have hz : ∀ β : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F β ≠ 0 := fun β h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap β)
  have hprodImpl : ∀ l : List (PadicAlgCl p),
      (l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero (hz b) ih
  obtain ⟨n, C, s, hn, hC, hs, rfl⟩ := detLogNeSubalgebra hE x
  induction s generalizing n C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hvImpl hu ⊢
    by_cases hc : c = 0
    · subst hc
      exact algebraMapMemDetLog_11 hE H hF hn hC hvImpl
    · exact algebraMapMemDetLog_3 hc hE H hF hn hC hvImpl
  | cons α s ih =>
    have hα : subalgebraInProof c α := hs α List.mem_cons_self
    have hs' : ∀ β ∈ s, subalgebraInProof c β := fun β hβ => hs β (List.mem_cons_of_mem _ hβ)
    obtain ⟨h1, h2⟩ := algebraMapIdentity_301 H hα
    have hle : ∀ t : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · exact (h1 t ht).le
    have hzb : ∀ β : PadicAlgCl p, H.u α (z - algebraMap (PadicAlgCl p) F β) ≤ 1 := by
      intro β
      have e : z - algebraMap (PadicAlgCl p) F β =
          (z - algebraMap (PadicAlgCl p) F α) + algebraMap (PadicAlgCl p) F (α - β) := by
        rw [map_sub]; ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le h2.le (hle _))
    have hPle : ∀ l : List (PadicAlgCl p),
        H.u α ((l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod) ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_one' (hzb b) ihl
    set PrImpl := (s.map fun β => z - algebraMap (PadicAlgCl p) F β).prod with primeInProof_32
    have hCne : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
    have hnlt : H.u α n < 1 := by
      have hx := hu α hα
      simp only [List.map_cons, List.prod_cons] at hx
      rw [← primeInProof_32] at hx
      have e : n = n / (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * PrImpl)) *
          (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * PrImpl)) := by
        rw [div_mul_cancel₀]
        exact mul_ne_zero hCne (mul_ne_zero (hz α) (hprodImpl s))
      rw [e, map_mul, map_mul, map_mul, h1 C hC, one_mul]
      calc _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * H.u α PrImpl) :=
            by gcongr
        _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * 1) :=
            by gcongr; exact hPle s
        _ < 1 := by rw [one_mul, mul_one]; exact h2
    obtain ⟨e, he, hmem⟩ := eNeAlgebraMap hE H hF hn hα hnlt
    have heq : n / (algebraMap (PadicAlgCl p) F C *
        ((α :: s).map fun β => z - algebraMap (PadicAlgCl p) F β).prod) =
        algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) /
          (algebraMap (PadicAlgCl p) F (e * C) * PrImpl) := by
      have hAlgebraMapDistinct_9 : algebraMap (PadicAlgCl p) F e ≠ 0 := by simpa using he
      simp only [List.map_cons, List.prod_cons]
      rw [← primeInProof_32, map_mul]
      field_simp [hz α, hprodImpl s, hCne, hAlgebraMapDistinct_9]
    rw [heq] at hvImpl hu ⊢
    exact ih _ _ hmem (mul_ne_zero he hC) hs' hvImpl hu

end freeInvDiv

theorem freeInvDiv : OverSubmoduleCondition := by
  intro p _ F _ _ D z c η Φ hE H hF g hg
  obtain ⟨P, Q, hcop, hP, hQ, hvImpl, hu⟩ := freeInvDiv.aevalEqOne_9 hE.free H g hg
  refine ⟨P, Q, hcop, hP, hQ, freeInvDiv.sMemEval hE H hF _ (fun a ρ h => (hvImpl a ρ h).le)
    (fun a h => (hu a h).le), ?_⟩
  rw [← inv_div]
  exact freeInvDiv.sMemEval hE H hF _ (fun a ρ h => by rw [map_inv₀, hvImpl a ρ h, inv_one])
    (fun a h => by rw [map_inv₀, hu a h, inv_one])

theorem valueEqZero_999 {p : ℕ} [Fact p.Prime] (φ : Valuation (hcoordEachInl p) Γ) (δ0 : hcoordEachInl p → hcoordEachInl p)
    (hδ : IsHomogeneousSubalgebraCondition p φ δ0) : δ0 0 = 0 := by
  have h := hδ.add 0 0
  rw [φ.map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, add_zero, sub_self,
    zero_sub, neg_eq_zero] at h
  exact h

theorem coeffLeSupportSup_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (E : (hcoordEachInl p)[X]) (n : ℕ) :
    w (j (E.coeff n)) ≤ supportSup_11 (w.comap j) 1 E := by
  have h := coeffLeSupportSup (w.comap j) 1 E n
  rwa [one_pow, mul_one, Valuation.comap_apply] at h

theorem evalLeMax {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (δ0 : hcoordEachInl p → hcoordEachInl p) (hδ : IsHomogeneousSubalgebraCondition p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) :
    (∀ E : (hcoordEachInl p)[X], w (E.eval₂ j η) ≤ supportSup_11 (w.comap j) 1 E) ∧
    (∀ E G : (hcoordEachInl p)[X], supportSup_11 (w.comap j) 1 (E - G) ≤
      max (supportSup_11 (w.comap j) 1 E) (supportSup_11 (w.comap j) 1 G)) ∧
    ∀ E G : (hcoordEachInl p)[X], w (diagonalEqSubmoduleZMod j δ0 η s (E + G) - diagonalEqSubmoduleZMod j δ0 η s E - diagonalEqSubmoduleZMod j δ0 η s G) ≤
      w (p : F) * max (supportSup_11 (w.comap j) 1 E) (supportSup_11 (w.comap j) 1 G) := by
  have h0 : δ0 0 = 0 := valueEqZero_999 _ δ0 hδ
  refine ⟨fun E => ?_, fun E G => ?_, fun E G => ?_⟩
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (E.coeff n)) := mul_one _
      _ ≤ _ := coeffLeSupportSup_2 w j E n
  · refine Finset.sup_le fun n _ => ?_
    rw [coeff_sub]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total ((w.comap j) (E.coeff n)) ((w.comap j) (G.coeff n)) with h | h
    · rw [max_eq_right h]
      exact (coeffLeSupportSup _ 1 G n).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (coeffLeSupportSup _ 1 E n).trans (le_max_left _ _)
  · unfold diagonalEqSubmoduleZMod
    rw [derivative_add, eval₂_add]
    have hs : ∀ P : (hcoordEachInl p)[X], P.support ⊆ E.support ∪ G.support →
        P.sum (fun n e => j (δ0 e) * η ^ n) =
          ∑ n ∈ E.support ∪ G.support, j (δ0 (P.coeff n)) * η ^ n := fun P hP =>
      sum_eq_of_subset _ (fun n => by rw [h0, map_zero, zero_mul]) hP
    rw [hs _ support_add, hs E Finset.subset_union_left, hs G Finset.subset_union_right]
    have e : (∑ n ∈ E.support ∪ G.support, j (δ0 ((E + G).coeff n)) * η ^ n) +
          ((derivative E).eval₂ j η + (derivative G).eval₂ j η) * s -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (E.coeff n)) * η ^ n) +
          (derivative E).eval₂ j η * s) -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (G.coeff n)) * η ^ n) +
          (derivative G).eval₂ j η * s) =
        ∑ n ∈ E.support ∪ G.support,
          j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n)) * η ^ n := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    have hA := hδ.add (E.coeff n) (G.coeff n)
    simp only [Valuation.comap_apply, map_natCast, ← coeff_add] at hA
    calc w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * w η ^ n
        ≤ w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) := mul_one _
      _ ≤ w (p : F) * max (w (j (E.coeff n))) (w (j (G.coeff n))) := hA
      _ ≤ _ := mul_le_mul' le_rfl
          (max_le_max (coeffLeSupportSup_2 w j E n) (coeffLeSupportSup_2 w j G n))

theorem valueEqZero_870 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : IsHomogeneousSubalgebraCondition p φ δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  rw [add_zero, φ.map_zero, max_self, mul_zero, le_zero_iff, sub_self, zero_sub,
    Valuation.map_neg, Valuation.zero_iff] at h
  exact h

theorem sumLeMul_13 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : IsHomogeneousSubalgebraCondition p φ δ) {ι : Type} (s : Finset ι) (f : ι → K) (M : Γ)
    (hf : ∀ x ∈ s, φ (f x) ≤ M) : φ (δ (∑ x ∈ s, f x) - ∑ x ∈ s, δ (f x)) ≤ φ p * M := by
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_870 hδ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : φ (∑ x ∈ t, f x) ≤ M :=
      φ.map_sum_le fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have e : δ (f a + ∑ x ∈ t, f x) - (δ (f a) + ∑ x ∈ t, δ (f x)) =
        (δ (f a + ∑ x ∈ t, f x) - δ (f a) - δ (∑ x ∈ t, f x)) +
        (δ (∑ x ∈ t, f x) - ∑ x ∈ t, δ (f x)) := by ring
    rw [e]
    refine (φ.map_add _ _).trans (max_le ((hδ.add _ _).trans ?_)
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    exact mul_le_mul_right (max_le (hf a (Finset.mem_insert_self a t)) hS) _

theorem sumEqCoeff_2 {K : Type} [Field K] (δ : K → K) (h0 : δ 0 = 0) (E : K[X])
    (m : ℕ) : (E.sum fun n e => monomial n (δ e)).coeff m = δ (E.coeff m) := by
  rw [Polynomial.sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, h0]

theorem sumIdentity_684 {K F : Type} [Field K] [Field F] (j : K →+* F) (δ : K → K) (η : F)
    (E : K[X]) :
    (E.sum fun n e => monomial n (δ e)).eval₂ j η = E.sum fun n e => j (δ e) * η ^ n := by
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

theorem evalLeC_2 {K F : Type} [Field K] [Field F] (w : Valuation F Γ) (j : K →+* F)
    (η : F) (hη : w η ≤ 1) (P : K[X]) (C : Γ) (h : ∀ n, w (j (P.coeff n)) ≤ C) :
    w (P.eval₂ j η) ≤ C := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  exact mul_le_of_le_of_le_one (h n) (pow_le_one' hη n)

theorem evalLeSupportSup {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (δ0 : hcoordEachInl p → hcoordEachInl p) (hδ : IsHomogeneousSubalgebraCondition p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) (E G : (hcoordEachInl p)[X]) :
    w (diagonalEqSubmoduleZMod j δ0 η s (E * G) - E.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s G - G.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s E) ≤
      w (p : F) * (supportSup_11 (w.comap j) 1 E * supportSup_11 (w.comap j) 1 G) := by
  have h0 := valueEqZero_870 hδ
  have hp : (w.comap j) (p : hcoordEachInl p) = w (p : F) := by
    rw [Valuation.comap_apply, map_natCast]
  have hE : ∀ i, (w.comap j) (E.coeff i) ≤ supportSup_11 (w.comap j) 1 E := fun i => by
    simpa using coeffLeSupportSup (w.comap j) 1 E i
  have hG : ∀ i, (w.comap j) (G.coeff i) ≤ supportSup_11 (w.comap j) 1 G := fun i => by
    simpa using coeffLeSupportSup (w.comap j) 1 G i
  have hb : ∀ x : ℕ × ℕ, (w.comap j) (E.coeff x.1 * G.coeff x.2) ≤
      supportSup_11 (w.comap j) 1 E * supportSup_11 (w.comap j) 1 G := fun x => by
    rw [Valuation.map_mul]
    exact mul_le_mul' (hE x.1) (hG x.2)
  have key : diagonalEqSubmoduleZMod j δ0 η s (E * G) - E.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s G -
      G.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s E =
      ((E * G).sum (fun n e => monomial n (δ0 e)) - E * G.sum (fun n e => monomial n (δ0 e))
        - E.sum (fun n e => monomial n (δ0 e)) * G).eval₂ j η := by
    unfold diagonalEqSubmoduleZMod
    rw [← sumIdentity_684 j δ0 η (E * G), ← sumIdentity_684 j δ0 η E,
      ← sumIdentity_684 j δ0 η G]
    simp only [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul]
    ring
  rw [key]
  refine evalLeC_2 w j η hη _ _ fun n => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    sumEqCoeff_2 δ0 h0, ← hp]
  simp only [sumEqCoeff_2 δ0 h0]
  rw [Polynomial.coeff_mul]
  show (w.comap j) _ ≤ _
  have e : δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * δ0 (G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1) * G.coeff x.2 =
      (δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1 * G.coeff x.2)) +
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (δ0 (E.coeff x.1 * G.coeff x.2) -
        E.coeff x.1 * δ0 (G.coeff x.2) - δ0 (E.coeff x.1) * G.coeff x.2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ((w.comap j).map_add _ _).trans (max_le ?_ ?_)
  · exact sumLeMul_13 hδ _ _ _ fun x _ => hb x
  · refine (w.comap j).map_sum_le fun x _ => ?_
    have hm := hδ.mul (E.coeff x.1) (G.coeff x.2)
    rw [mul_comm (G.coeff x.2)] at hm
    exact hm.trans (mul_le_mul_right (by rw [← Valuation.map_mul]; exact hb x) _)

theorem sumLtR {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (normLeMax_26 _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem supportEqRatFunc {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (N : ℕ) (hN : ∀ m ∈ A.support, m 1 ≤ N) :
    (∑ m ∈ A.support, C (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) * X ^ m 2 :
        (PadicAlgCl p)[X][X]).map (algebraMap (PadicAlgCl p)[X] (hcoordEachInl p)) =
      C (RatFunc.X ^ N) * tendstoGtCoeff c A := by
  conv_rhs => rw [tendstoGtCoeff, A.as_sum, map_sum, Finset.mul_sum]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN m hm)
  have hX : (RatFunc.X : hcoordEachInl p) ≠ 0 := RatFunc.X_ne_zero
  have key : algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)))
      = RatFunc.X ^ N * (algebraMap (PadicAlgCl p) (hcoordEachInl p) (A.coeff m) * (RatFunc.X ^ m 0 *
        (algebraMap (PadicAlgCl p) (hcoordEachInl p) c / RatFunc.X) ^ m 1)) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C,
      hd, Nat.add_sub_cancel_left, map_mul, map_pow, div_pow]
    field_simp
    ring
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, key,
    Polynomial.algebraMap_apply]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]
  ring

theorem subNeZero_19 {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (thin : ‖c‖ < 1) (int : ∀ m, ‖Φ.coeff m‖ ≤ 1)
    (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) : (X - tendstoGtCoeff c Φ : (hcoordEachInl p)[X]) ≠ 0 := by
  intro h0
  obtain ⟨t, ht0Impl, ht1Impl, htc⟩ : ∃ t : PadicAlgCl p, 0 < ‖t‖ ∧ ‖t‖ < 1 ∧ ‖c‖ ≤ ‖t‖ ^ 2 := by
    by_cases hc : c = 0
    · obtain ⟨t, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
      exact ⟨t, h1, h2, by rw [hc, norm_zero]; positivity⟩
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
      have h2 : ‖t‖ ^ 2 = ‖c‖ := by rw [← norm_pow, ht]
      refine ⟨t, ?_, ?_, h2.ge⟩
      · rw [norm_pos_iff]
        rintro rfl
        exact hc (by rw [← ht]; ring)
      · by_contra hh
        push Not at hh
        nlinarith [norm_nonneg t]
  set N := Φ.support.sup (fun m => m 1) with hXIdentity_2
  have htlImpl : tendstoGtCoeff c Φ = X := (sub_eq_zero.mp h0).symm
  have hP := supportEqRatFunc c Φ N (fun m hm => Finset.le_sup (f := fun m => m 1) hm)
  rw [htlImpl] at hP
  have hP2 : (∑ m ∈ Φ.support, C (C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1))) * X ^ m 2 : (PadicAlgCl p)[X][X]) = C (X ^ N) * X := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (PadicAlgCl p)[X] (hcoordEachInl p))
    rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [map_pow, RatFunc.algebraMap_X]
  have logHeightLeFinrank := congrArg (fun Q : (PadicAlgCl p)[X][X] => (Q.coeff 1).eval t) hP2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.eval_finsetSum, apply_ite (Polynomial.eval t),
    Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ite_true] at logHeightLeFinrank
  have hlt : ‖t ^ N‖ < ‖t‖ ^ N := by
    rw [← logHeightLeFinrank]
    refine sumLtR _ _ (pow_pos ht0Impl N) (fun m hm => ?_)
    split_ifs with h1
    · have hN : m 1 ≤ N := Finset.le_sup (f := fun m => m 1) hm
      have hb : ‖Φ.coeff m * c ^ m 1 * t ^ (m 0 + (N - m 1))‖ ≤
          ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖c‖ ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1))
            ≤ (‖t‖ ^ 2) ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1)) := by gcongr
          _ = ‖t‖ ^ (N + (m 0 + m 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
      refine lt_of_le_of_lt hb ?_
      by_cases h01Impl : m 0 + m 1 = 0
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [h01Impl, add_zero, hm1]
        exact mul_lt_of_lt_one_left (pow_pos ht0Impl N) one
      · calc ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) ≤ 1 * ‖t‖ ^ (N + 1) :=
              mul_le_mul (int m) (pow_le_pow_of_le_one (norm_nonneg t) ht1Impl.le (by omega))
                (by positivity) zero_le_one
          _ < ‖t‖ ^ N := by
              rw [one_mul, pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos ht0Impl N) ht1Impl
    · simpa using pow_pos ht0Impl N
  rw [norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem toRingHomEqMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (tendstoGtCoeff c A).map (padicAlgCl_2 hz).toRingHom = MvPolynomial.aeval
      ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] A := by
  have hX : padicAlgCl_2 hz (RatFunc.X : hcoordEachInl p) = z := by
    rw [← RatFunc.algebraMap_X, algebraMapEqAeval_30]
    simp
  have h1 : (tendstoGtCoeff c A).map (padicAlgCl_2 hz).toRingHom = Polynomial.mapAlgHom (padicAlgCl_2 hz) (tendstoGtCoeff c A) := rfl
  rw [h1, tendstoGtCoeff, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  have hc : padicAlgCl_2 hz (RatFunc.C c) = algebraMap (PadicAlgCl p) F c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (padicAlgCl_2 hz).commutes c
  fin_cases i <;> simp [hX, hc, map_div₀]

theorem mvPolynomialIdentity_344 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, X] A).eval η = MvPolynomial.aeval ![z, w, η] A := by
  have h1 : (MvPolynomial.aeval ![C z, C w, X] A).eval η =
      ((Polynomial.aeval η).restrictScalars (PadicAlgCl p))
        (MvPolynomial.aeval ![C z, C w, X] A) := by
    simp [Polynomial.coe_aeval_eq_eval]
  rw [h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  fin_cases i <;> simp

theorem padicAlgClMembership {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (r : hcoordEachInl p) :
    padicAlgCl_2 hz r ∈ (PadicAlgCl p)⟮z⟯ := by
  have h : ∀ P : (PadicAlgCl p)[X], aeval z P ∈ (PadicAlgCl p)⟮z⟯ := fun P => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (fun i _ => IntermediateField.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) _))
  rw [padicAlgCl_2, RatFunc.liftAlgHom_apply]
  exact div_mem (h _) (h _)


theorem subDvdE {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    0 < (X - tendstoGtCoeff c Φ).natDegree ∧ ∀ E : (hcoordEachInl p)[X],
      E.eval₂ (padicAlgCl_2 hE.free).toRingHom η = 0 → (X - tendstoGtCoeff c Φ) ∣ E := by
  have hm0 : (X - tendstoGtCoeff c Φ : (hcoordEachInl p)[X]) ≠ 0 := subNeZero_19 hE.thin hE.int hE.one
  have hmapImpl : (X - tendstoGtCoeff c Φ).map (padicAlgCl_2 hE.free).toRingHom =
      (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_X, toRingHomEqMvPolynomial]
  have oneLeExpExp : (X - tendstoGtCoeff c Φ).eval₂ (padicAlgCl_2 hE.free).toRingHom η = 0 := by
    rw [← Polynomial.eval_map, hmapImpl, eval_sub, eval_X, mvPolynomialIdentity_344]
    exact sub_eq_zero.mpr hE.root
  refine ⟨Polynomial.natDegree_pos_of_eval₂_root hm0 _ oneLeExpExp
    (fun x hx => (map_eq_zero _).mp hx), fun E hE0 => ?_⟩
  let L := (PadicAlgCl p)⟮z⟯
  let germInProof : hcoordEachInl p →+* L := (padicAlgCl_2 hE.free).toRingHom.codRestrict L (padicAlgClMembership hE.free)
  have hcomp : (algebraMap L F).comp germInProof = (padicAlgCl_2 hE.free).toRingHom := by
    ext r
    rfl
  have logHeightLeFinrank : ∀ Q : (hcoordEachInl p)[X], aeval η (Q.map germInProof) = Q.eval₂ (padicAlgCl_2 hE.free).toRingHom η := by
    intro Q
    rw [aeval_def, eval₂_map, hcomp]
  have hSubNePolynomial : (X - tendstoGtCoeff c Φ).map germInProof ≠ 0 := Polynomial.map_ne_zero hm0
  have hdegImpl : ((X - tendstoGtCoeff c Φ).map germInProof).natDegree = Module.finrank L F := by
    rw [natDegree_map, ← natDegree_map (f := (padicAlgCl_2 hE.free).toRingHom), hmapImpl]
    exact hE.least
  have hu : ((X - tendstoGtCoeff c Φ).map germInProof).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr hSubNePolynomial)
  have hmonImpl : ((X - tendstoGtCoeff c Φ).map germInProof * C ((X - tendstoGtCoeff c Φ).map germInProof).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv hSubNePolynomial
  have hRenameInl : aeval η ((X - tendstoGtCoeff c Φ).map germInProof * C ((X - tendstoGtCoeff c Φ).map germInProof).leadingCoeff⁻¹) = 0 := by
    rw [map_mul, logHeightLeFinrank, oneLeExpExp, zero_mul]
  have hint : IsIntegral L η := ⟨_, hmonImpl, by rwa [← aeval_def]⟩
  have htop : L⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hE.gen
  have hfr : (minpoly L η).natDegree = Module.finrank L F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonImpl
    (minpoly.dvd L η hRenameInl) (by rw [natDegree_mul_C hu, hdegImpl, hfr])
  have hdvd : (X - tendstoGtCoeff c Φ).map germInProof ∣ E.map germInProof := by
    have h2 : minpoly L η ∣ E.map germInProof := minpoly.dvd L η (by rw [logHeightLeFinrank]; exact hE0)
    rw [← heq] at h2
    exact (dvd_mul_right _ _).trans h2
  exact (Polynomial.map_dvd_map' germInProof).mp hdvd

theorem oneIdentity_429 : mk 0 0 = 1 := rfl

theorem algebraMapIdentity_624 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) ∧
      (‖t‖ = 1 → v (algebraMap _ F t) = 1) := by
  by_cases ht : t = 0
  · subst ht
    simp
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [algebraMapBound v hr hn ht, ← oneIdentity_429]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [lieEqFinrank]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [lieEqFinrank] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · rw [h, Real.log_one]

theorem algebraMapStrictBound_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (htsImpl : ‖t‖ < ‖s‖) : v (algebraMap _ F t) < v (algebraMap _ F s) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at htsImpl
    exact absurd htsImpl (not_lt.mpr (norm_nonneg t))
  by_cases ht : t = 0
  · subst ht
    rw [map_zero, v.map_zero]
    exact zero_lt_iff.mpr (algebraMapBound v hr hn hs ▸ valueNeZero_93 _ _)
  rw [algebraMapBound v hr hn ht, algebraMapBound v hr hn hs]
  refine lt_of_not_ge fun h' => ?_
  rw [lieEqFinrank] at h'
  have := Real.log_lt_log (norm_pos_iff.mpr ht) htsImpl
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem mvPolynomialLeOne_26 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (m : Fin 3 →₀ ℕ) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) ≤ 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' hk (Finset.prod_le_one' fun i _ => ?_)
  rw [ψ.map_pow]
  exact pow_le_one' (hf i) _

theorem mvPolynomialLtOne_12 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (m : Fin 3 →₀ ℕ) (hm : m ≠ 0) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) < 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [← Finset.mul_prod_erase _ _ hi]
  have h1 : ψ (f i ^ m i) < 1 := by
    rw [ψ.map_pow]
    exact pow_lt_one' (hf i) (Finsupp.mem_support_iff.mp hi)
  have h2 : ∏ j ∈ m.support.erase i, ψ (f j ^ m j) ≤ 1 := Finset.prod_le_one' fun j _ => by
    rw [ψ.map_pow]
    exact pow_le_one' (hf j).le _
  calc ψ (algebraMap _ R k) * (ψ (f i ^ m i) * ∏ j ∈ m.support.erase i, ψ (f j ^ m j))
      ≤ 1 * (ψ (f i ^ m i) * 1) := mul_le_mul' hk (mul_le_mul' le_rfl h2)
    _ < 1 := by rwa [one_mul, mul_one]

theorem mvPolynomialLeOne_49 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ψ (MvPolynomial.aeval f A) ≤ 1 := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [map_sum]
  exact ψ.map_sum_le fun m _ => mvPolynomialLeOne_26 ψ f hf m _ (hc _ (hA m))

theorem mvPolynomialEqOne_32 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (hc1 : ∀ k : PadicAlgCl p, ‖k‖ = 1 → ψ (algebraMap _ R k) = 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (h0 : ‖A.coeff 0‖ = 1) : ψ (MvPolynomial.aeval f A) = 1 := by
  classical
  have hmem : (0 : Fin 3 →₀ ℕ) ∈ A.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    rw [h, norm_zero] at h0
    exact zero_ne_one h0
  have hrestImpl : ψ (MvPolynomial.aeval f (∑ m ∈ A.support.erase 0,
      MvPolynomial.monomial m (A.coeff m))) < 1 := by
    rw [map_sum]
    exact ψ.map_sum_lt one_ne_zero fun m hm =>
      mvPolynomialLtOne_12 ψ f hf m (Finset.ne_of_mem_erase hm) _ (hc _ (hA m))
  have e0 : MvPolynomial.aeval f (MvPolynomial.monomial 0 (A.coeff 0)) =
      algebraMap _ R (A.coeff 0) := by
    simp [MvPolynomial.aeval_monomial]
  have h1 := hc1 _ h0
  conv_lhs => rw [MvPolynomial.as_sum A, ← Finset.add_sum_erase _ _ hmem]
  rw [map_add, e0, ψ.map_add_eq_of_lt_left (h1.symm ▸ hrestImpl), h1]

theorem ratFuncEqZ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) : padicAlgCl_2 hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, algebraMapEqAeval_30, aeval_X]

theorem algebraMapStrictBound_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) :
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap _ F c / z) < 1 := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  have hcst := algebraMapIdentity_624 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  set P : (PadicAlgCl p)[X] := C a + C ρ * X with hP
  have hx : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P = z := by
    rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [mul_div_cancel₀ _ hAlgebraMapNeRoot_3]
    ring
  have hg := H.algebraicIndependentIdentity a ρ hA P
  rw [hx] at hg
  have ha1Impl : ‖a‖ < 1 := hA.1.elim (fun h => h.1) (fun h => by simp [h])
  have hcoefImpl : ∀ n, ‖P.coeff n‖ < 1 := by
    intro n
    rcases n with _ | _ | n
    · simpa [hP] using ha1Impl
    · simpa [hP] using hA.2.2.1
    · simp [hP]
  have hle : ∀ n, P.coeff n ≠ 0 → H.v a ρ (algebraMap _ F (P.coeff n)) ≤ H.v a ρ z := by
    intro n hn
    rw [hg]
    exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr hn)
  have hz1Impl : H.v a ρ z < 1 := by
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))]
    exact fun n _ => (hcst _).2.1 (hcoefImpl n)
  refine ⟨hz1Impl, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  have hlt : H.v a ρ (algebraMap _ F c) < H.v a ρ z := by
    rcases lt_max_iff.mp hA.2.2.2 with h | h
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have e : P.coeff 0 = a := by simp [hP]
      refine lt_of_lt_of_le (algebraMapStrictBound_11 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 0 (by rw [e]; exact ha)
      rwa [e] at h'
    · have e : P.coeff 1 = ρ := by simp [hP]
      refine lt_of_lt_of_le (algebraMapStrictBound_11 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 1 (by rw [e]; exact hρ)
      rwa [e] at h'
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
  exact hlt

theorem coeffEqMvPolynomial_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (tendstoGtCoeff c A).eval₂ (padicAlgCl_2 hE.free).toRingHom η =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) →
      supportSup_11 ((H.v a ρ).comap (padicAlgCl_2 hE.free).toRingHom) 1 (tendstoGtCoeff c A) ≤ 1) ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) → ‖A.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) := by
  set j := (padicAlgCl_2 hE.free).toRingHom with hj
  have hRatFuncEqHahnSeries : j RatFunc.X = z := ratFuncEqZ hE.free
  have hjc : ∀ k : PadicAlgCl p, j (algebraMap _ (hcoordEachInl p) k) = algebraMap _ F k :=
    fun k => (padicAlgCl_2 hE.free).commutes k
  have hAlgebraMapIdentity_250 : j (algebraMap _ (hcoordEachInl p) c / RatFunc.X) = algebraMap _ F c / z := by
    rw [map_div₀, hRatFuncEqHahnSeries, hjc]
  have hcst := algebraMapIdentity_624 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  obtain ⟨hz1Impl, hAevalEqMapMul⟩ := algebraMapStrictBound_6 H hA
  have hOneBound_22 : H.v a ρ η < 1 := hF.small a ρ hA
  refine ⟨?_, fun hA1 => ?_, fun hA1 h0 => ?_⟩
  · unfold tendstoGtCoeff
    induction A using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eval₂_C]
      exact hjc k
    | add A B hA' hB' => rw [map_add, eval₂_add, hA', hB', map_add]
    | mul_X A i hA' =>
      rw [map_mul, eval₂_mul, hA', map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      fin_cases i
      · exact (eval₂_C j η).trans hRatFuncEqHahnSeries
      · exact (eval₂_C j η).trans hAlgebraMapIdentity_250
      · exact eval₂_X j η
  · let φ := (H.v a ρ).comap j
    show valuationInProof_66 φ one_ne_zero (tendstoGtCoeff c A) ≤ 1
    have hφ : ∀ e : hcoordEachInl p, valuationInProof_66 φ one_ne_zero (Polynomial.C e) = H.v a ρ (j e) := fun e =>
      (supportSupIdentity_2 φ e).trans (Valuation.comap_apply _ _ _)
    refine mvPolynomialLeOne_49 _ _ (fun i => ?_) (fun k hk => ?_) A hA1
    · fin_cases i
      · exact (hφ RatFunc.X).trans_le (by rw [hRatFuncEqHahnSeries]; exact hz1Impl.le)
      · exact (hφ (algebraMap (PadicAlgCl p) (hcoordEachInl p) c / RatFunc.X)).trans_le
          (by rw [hAlgebraMapIdentity_250]; exact hAevalEqMapMul.le)
      · show supportSup_11 φ 1 X ≤ 1
        rw [supportSup_11, Polynomial.support_X]
        simp
    · rw [Polynomial.algebraMap_apply, hφ, hjc]
      exact (hcst k).1 hk
  · refine mvPolynomialEqOne_32 _ _ (fun i => ?_) (fun k hk => (hcst k).1 hk)
      (fun k hk => (hcst k).2.2 hk) A hA1 h0
    fin_cases i
    · exact hz1Impl
    · exact hAevalEqMapMul
    · exact hOneBound_22

theorem evalLeSupportSup_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (η : F) (hη : w η ≤ 1) (E : (hcoordEachInl p)[X]) :
    w (E.eval₂ j η) ≤ supportSup_11 (w.comap j) 1 E := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) :=
        mul_le_of_le_one_right' (pow_le_one' hη n)
    _ = (w.comap j) (E.coeff n) * 1 ^ n := by rw [Valuation.comap_apply, one_pow, mul_one]
    _ ≤ supportSup_11 (w.comap j) 1 E := coeffLeSupportSup _ _ _ n

theorem evalDistinct_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (hP : SubElimCondition z c η) (g : F) :
    ∃ E E' : (hcoordEachInl p)[X], E'.eval₂ (padicAlgCl_2 hE.free).toRingHom η ≠ 0 ∧
      g = E.eval₂ (padicAlgCl_2 hE.free).toRingHom η / E'.eval₂ (padicAlgCl_2 hE.free).toRingHom η ∧
      supportSup_11 ((H.v a ρ).comap (padicAlgCl_2 hE.free).toRingHom) 1 E ≤
        H.v a ρ (E.eval₂ (padicAlgCl_2 hE.free).toRingHom η) ∧
      supportSup_11 ((H.v a ρ).comap (padicAlgCl_2 hE.free).toRingHom) 1 E' ≤
        H.v a ρ (E'.eval₂ (padicAlgCl_2 hE.free).toRingHom η) := by
  by_cases hg : g = 0
  · refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · rw [supportSupEqZero_2]
      exact zero_le
    · rw [Polynomial.eval₂_one, Valuation.map_one, ← Polynomial.C_1, supportSupIdentity_2, Valuation.map_one]
  have hη : H.v a ρ η ≤ 1 := le_of_lt (hF.small a ρ hA)
  obtain ⟨P0, LatticeSubmoduleCondition, -, hP0, hAevalGtElim, hu, hu'⟩ := hP g hg
  obtain ⟨A, B, coeffInProof_62, hBi, hB0, hAB⟩ := hu
  obtain ⟨A', B', hHB0HAB, hHB0HAB_2, hB0', hAB'⟩ := hu'
  have hvle : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 := by
    intro A hA'
    rw [← (coeffEqMvPolynomial_11 hE H hF hA A).1]
    exact (evalLeSupportSup_2 _ _ η hη _).trans ((coeffEqMvPolynomial_11 hE H hF hA A).2.1 hA')
  have powBoundInProof_77 := (coeffEqMvPolynomial_11 hE H hF hA B).2.2 hBi hB0
  have hHB0Identity := (coeffEqMvPolynomial_11 hE H hF hA B').2.2 hHB0HAB_2 hB0'
  have hBDistinct : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at powBoundInProof_77
    exact zero_ne_one powBoundInProof_77
  have hPz : aeval z P0 ≠ 0 := fun h => hP0 (transcendental_iff.mp hE.free P0 h)
  have hQz : aeval z LatticeSubmoduleCondition ≠ 0 := fun h => hAevalGtElim (transcendental_iff.mp hE.free LatticeSubmoduleCondition h)
  have hu0 : g * aeval z LatticeSubmoduleCondition / aeval z P0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have h1 : H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) ≤ 1 := by
    rw [hAB, map_div₀, powBoundInProof_77, div_one]
    exact hvle A coeffInProof_62
  have h2 : H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0)⁻¹ ≤ 1 := by
    rw [inv_div, hAB', map_div₀, hHB0Identity, div_one]
    exact hvle A' hHB0HAB
  have valuationIff_5 : H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : Γ)
        = H.v a ρ ((g * aeval z LatticeSubmoduleCondition / aeval z P0) * (g * aeval z LatticeSubmoduleCondition / aeval z P0)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, Valuation.map_one]
      _ = H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) * H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0)⁻¹ :=
          Valuation.map_mul _ _ _
      _ ≤ H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) * 1 := mul_le_mul' le_rfl h2
      _ = H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) := mul_one _
  have hMvPolynomialIdentity_6 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
      (g * aeval z LatticeSubmoduleCondition / aeval z P0) *
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
    rw [hAB, div_mul_cancel₀ _ hBDistinct]
  have vA : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1 := by
    rw [hMvPolynomialIdentity_6, Valuation.map_mul, valuationIff_5, powBoundInProof_77, mul_one]
  set r : hcoordEachInl p := algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) P0 / algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) LatticeSubmoduleCondition
    with hr
  have hJNeR : (padicAlgCl_2 hE.free).toRingHom r = aeval z P0 / aeval z LatticeSubmoduleCondition := by
    rw [hr, map_div₀]
    exact congrArg₂ (· / ·) (algebraMapEqAeval_30 hE.free P0) (algebraMapEqAeval_30 hE.free LatticeSubmoduleCondition)
  refine ⟨Polynomial.C r * tendstoGtCoeff c A, tendstoGtCoeff c B, ?_, ?_, ?_, ?_⟩
  · rw [(coeffEqMvPolynomial_11 hE H hF hA B).1]
    exact hBDistinct
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, (coeffEqMvPolynomial_11 hE H hF hA A).1,
      (coeffEqMvPolynomial_11 hE H hF hA B).1, hJNeR, hMvPolynomialIdentity_6]
    field_simp
  · rw [supportSupIdentity_4 _ one_ne_zero, supportSupIdentity_2, Valuation.comap_apply, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, (coeffEqMvPolynomial_11 hE H hF hA A).1, Valuation.map_mul, vA, mul_one]
    exact mul_le_of_le_one_right' ((coeffEqMvPolynomial_11 hE H hF hA A).2.1 coeffInProof_62)
  · rw [(coeffEqMvPolynomial_11 hE H hF hA B).1, powBoundInProof_77]
    exact (coeffEqMvPolynomial_11 hE H hF hA B).2.1 hBi

theorem matrixLeMul_27 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' H : S) (γ : Γ)
    (hEImpl : ev E' ≠ 0) (hH : ev H ≠ 0) (intermediateFieldInProof_132 : N E ≤ γ * w (ev E'))
    (hLe_142 : N E' ≤ w (ev E')) (hNsubH : N H ≤ w (ev H)) :
    w (matrixInProof_4 ev Δ (E * H) (E' * H) - matrixInProof_4 ev Δ E E') ≤ w (p : F) * γ := by
  have he : w (ev E) ≤ γ * w (ev E') := (hQ.evalLeUniv_2 E).trans intermediateFieldInProof_132
  have hm1 := hQ.mul E H
  have hm2Impl := hQ.mul E' H
  rw [mul_comm (ev H) (Δ E)] at hm1
  rw [mul_comm (ev H) (Δ E')] at hm2Impl
  unfold matrixInProof_4
  rw [map_mul, map_mul, powEqMul_60 _ _ _ _ _ _ _ _ hEImpl hH]
  refine Valuation.map_sub_le _ ?_ ?_
  · have h := addSubmonoidInProof_4 w (w (p : F) * γ) (Δ (E * H) - ev E * Δ H - Δ E * ev H)
      (ev E' * ev H) (ev E' * ev H) 1 ?_ (div_self (mul_ne_zero hEImpl hH))
    · simpa using h
    · calc _ ≤ w (p : F) * (N E * N H) := hm1
        _ ≤ w (p : F) * ((γ * w (ev E')) * w (ev H)) :=
          mul_le_mul_right (mul_le_mul' intermediateFieldInProof_132 hNsubH) _
        _ = w (p : F) * γ * w (ev E' * ev H) := by rw [map_mul]; ac_rfl
  · have h := addSubmonoidInProof_4 w (w (p : F) * γ)
      (ev E * (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H))
      (ev E' * (ev E' * ev H)) (ev E' * (ev E' * ev H)) 1 ?_
      (div_self (mul_ne_zero hEImpl (mul_ne_zero hEImpl hH)))
    · simpa using h
    · calc _ = w (ev E) * w (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H) := map_mul _ _ _
        _ ≤ (γ * w (ev E')) * (w (p : F) * (N E' * N H)) := mul_le_mul' he hm2Impl
        _ ≤ (γ * w (ev E')) * (w (p : F) * (w (ev E') * w (ev H))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul' hLe_142 hNsubH) _) _
        _ = w (p : F) * γ * w (ev E' * (ev E' * ev H)) := by
          rw [map_mul, map_mul]; ac_rfl

theorem matrixLeMul_14 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (intermediateFieldInProof_132 : N E ≤ γ * w (ev E')) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ γ * w (ev G')) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ (G * E') (G' * E')) ≤ w (p : F) * γ := by
  have hd : ev E' * ev G' ≠ 0 := mul_ne_zero hEImpl hG'
  have key : matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ (G * E') (G' * E') =
      (Δ (E * G') - Δ (G * E')) / (ev E' * ev G') := by
    unfold matrixInProof_4
    rw [mul_comm G' E']
    simp only [map_mul]
    rw [heq]
    field_simp
    ring
  rw [key]
  set T := E * G' - G * E' with hT
  have hT0Impl : ev T = 0 := by rw [hT, map_sub, map_mul, map_mul, heq, sub_self]
  have zeroRe : T + G * E' = E * G' := sub_add_cancel _ _
  have hmax : max (N T) (N (G * E')) ≤ γ * w (ev E' * ev G') := by
    have h1 : N (E * G') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.hMulIdentity_9, map_mul, ← mul_assoc]; exact mul_le_mul' intermediateFieldInProof_132 hLe_116
    have h2 : N (G * E') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.hMulIdentity_9, map_mul, mul_comm (w (ev E')), ← mul_assoc]; exact mul_le_mul' hMulBound_25 hLe_142
    exact max_le ((hQ.hSubLeMax _ _).trans (max_le h1 h2)) h2
  have hnum : w (Δ (E * G') - Δ (G * E')) ≤ w (p : F) * γ * w (ev E' * ev G') := by
    have e : Δ (E * G') - Δ (G * E') = (Δ (T + G * E') - Δ T - Δ (G * E')) + Δ T := by
      rw [zeroRe]; ring
    rw [e, mul_assoc]
    refine (Valuation.map_add_le _ (hQ.add T (G * E')) ?_).trans (mul_le_mul_right hmax _)
    exact (hQ.ker T hT0Impl).trans (mul_le_mul_right (le_max_left _ _) _)
  have h := addSubmonoidInProof_4 w (w (p : F) * γ) (Δ (E * G') - Δ (G * E')) (ev E' * ev G')
    (ev E' * ev G') 1 hnum (div_self hd)
  simpa using h

theorem matrixLeMul_23 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (intermediateFieldInProof_132 : N E ≤ γ * w (ev E')) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ γ * w (ev G')) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ E E' - matrixInProof_4 ev Δ G G') ≤ w (p : F) * γ := by
  have h1 := matrixLeMul_27 hQ E E' G' γ hEImpl hG' intermediateFieldInProof_132 hLe_142 hLe_116
  have h2 := matrixLeMul_27 hQ G G' E' γ hG' hEImpl hMulBound_25 hLe_116 hLe_142
  have h3 := matrixLeMul_14 hQ E E' G G' γ hEImpl hG' heq intermediateFieldInProof_132 hLe_142 hMulBound_25 hLe_116
  have e : matrixInProof_4 ev Δ E E' - matrixInProof_4 ev Δ G G' =
      (matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ (G * E') (G' * E')) -
        (matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ E E') +
        (matrixInProof_4 ev Δ (G * E') (G' * E') - matrixInProof_4 ev Δ G G') := by ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h3 h1) h2

theorem kBound_19 {F : Type} [Field F] {w : Valuation F Γ} {x y : F} {K : Γ} (hy : y ≠ 0)
    (h : w x ≤ K * w y) : w (x / y) ≤ K := by
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))]
  exact h

theorem mulIdentity_1321 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    w x = w (x / y) * w y := by
  rw [← map_mul, div_mul_cancel₀ x hy]

theorem matrixLeMax_2 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (intermediateFieldInProof_132 : N E ≤ w (ev E)) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ w (ev G)) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ (E * G' + G * E') (E' * G') - matrixInProof_4 ev Δ E E' - matrixInProof_4 ev Δ G G') ≤
      w (p : F) * max (w (ev E / ev E')) (w (ev G / ev G')) := by
  set M := max (w (ev E / ev E')) (w (ev G / ev G')) with hM
  have hwa : w (ev E) ≤ M * w (ev E') := by
    rw [mulIdentity_1321 w hEImpl]
    exact mul_le_mul_left (le_max_left _ _) _
  have hwc : w (ev G) ≤ M * w (ev G') := by
    rw [mulIdentity_1321 w hG']
    exact mul_le_mul_left (le_max_right _ _) _
  have hbdImpl : ev E' * ev G' ≠ 0 := mul_ne_zero hEImpl hG'
  have h1 : N E * N G' ≤ M * (w (ev E') * w (ev G')) :=
    calc N E * N G' ≤ w (ev E) * w (ev G') := mul_le_mul' intermediateFieldInProof_132 hLe_116
      _ ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
      _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
  have h2 : N G * N E' ≤ M * (w (ev E') * w (ev G')) :=
    calc N G * N E' ≤ w (ev G) * w (ev E') := mul_le_mul' hMulBound_25 hLe_142
      _ ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
      _ = M * (w (ev E') * w (ev G')) := by ac_rfl
  have hfin : ∀ X : Γ, X ≤ M * (w (ev E') * w (ev G')) →
      w (p : F) * X ≤ (w (p : F) * M) * w (ev E' * ev G') := by
    intro X hX
    calc w (p : F) * X ≤ w (p : F) * (M * (w (ev E') * w (ev G'))) := mul_le_mul_right hX _
      _ = (w (p : F) * M) * w (ev E' * ev G') := by rw [map_mul]; ac_rfl
  have hidImpl := powEqAdd_30 (ev E) (ev E') (ev G) (ev G') (Δ E) (Δ E') (Δ G) (Δ G')
    (Δ (E * G' + G * E')) (Δ (E * G')) (Δ (G * E')) (Δ (E' * G')) hEImpl hG'
  simp only [matrixInProof_4, map_add, map_mul]
  rw [hidImpl]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · refine kBound_19 hbdImpl ?_
    refine le_trans (hQ.add _ _) (hfin _ (max_le ?_ ?_))
    · rw [hQ.hMulIdentity_9]; exact h1
    · rw [hQ.hMulIdentity_9]; exact h2
  · refine kBound_19 hbdImpl ?_
    have e : Δ (E * G') - ev E * Δ G' - Δ E * ev G' =
        Δ (E * G') - ev E * Δ G' - ev G' * Δ E := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h1)
  · refine kBound_19 hbdImpl ?_
    have e : Δ (G * E') - ev G * Δ E' - Δ G * ev E' =
        Δ (G * E') - ev G * Δ E' - ev E' * Δ G := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h2)
  · refine kBound_19 (mul_ne_zero hbdImpl hbdImpl) ?_
    have e : Δ (E' * G') - ev E' * Δ G' - Δ E' * ev G' =
        Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E' := by ring
    rw [map_mul, e]
    have hs : w (ev E * ev G' + ev G * ev E') ≤ M * (w (ev E') * w (ev G')) := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul]
        calc w (ev E) * w (ev G') ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
          _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
      · rw [map_mul]
        calc w (ev G) * w (ev E') ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
          _ = M * (w (ev E') * w (ev G')) := by ac_rfl
    have he : w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') ≤
        w (p : F) * (w (ev E') * w (ev G')) :=
      le_trans (hQ.mul _ _) (mul_le_mul_right (mul_le_mul' hLe_142 hLe_116) _)
    calc w (ev E * ev G' + ev G * ev E') * w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E')
        ≤ (M * (w (ev E') * w (ev G'))) * (w (p : F) * (w (ev E') * w (ev G'))) :=
          mul_le_mul' hs he
      _ = (w (p : F) * M) * w (ev E' * ev G' * (ev E' * ev G')) := by
          rw [map_mul, map_mul]; ac_rfl

theorem gBound_6 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (g : Γ)
    (hy : y ≠ 0) (h : w x ≤ g * w y) : w (x / y) ≤ g := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  rw [Valuation.map_div, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ g * w y * (w y)⁻¹ := mul_le_mul_left h _
    _ = g := by rw [mul_assoc, mul_inv_cancel₀ hy', mul_one]

theorem matrixEqMul_80 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F)
    (E E' G G' : S) (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) :
    matrixInProof_4 ev Δ (E * G) (E' * G') - ev E / ev E' * matrixInProof_4 ev Δ G G' - ev G / ev G' * matrixInProof_4 ev Δ E E' =
      (Δ (E * G) - ev E * Δ G - ev G * Δ E) / (ev E' * ev G') -
        ev E / ev E' * (ev G / ev G') *
          ((Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') / (ev E' * ev G')) := by
  unfold matrixInProof_4
  rw [map_mul, map_mul]
  field_simp
  ring

theorem matrixLeMul_18 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (intermediateFieldInProof_132 : N E ≤ w (ev E)) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ w (ev G)) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ (E * G) (E' * G') - ev E / ev E' * matrixInProof_4 ev Δ G G' -
        ev G / ev G' * matrixInProof_4 ev Δ E E') ≤
      w (p : F) * (w (ev E / ev E') * w (ev G / ev G')) := by
  have hidImpl := matrixEqMul_80 ev Δ E E' G G' hEImpl hG'
  rw [hidImpl]
  have hLeAntisymmIdentity_9 : N E = w (ev E) := le_antisymm intermediateFieldInProof_132 (hQ.evalLeUniv_2 E)
  have hLeAntisymmIdentity_10 : N E' = w (ev E') := le_antisymm hLe_142 (hQ.evalLeUniv_2 E')
  have hLeAntisymmIdentity_12 : N G = w (ev G) := le_antisymm hMulBound_25 (hQ.evalLeUniv_2 G)
  have hLeAntisymmIdentity_11 : N G' = w (ev G') := le_antisymm hLe_116 (hQ.evalLeUniv_2 G')
  have hb : w (ev E') ≠ 0 := (Valuation.ne_zero_iff w).2 hEImpl
  have hd : w (ev G') ≠ 0 := (Valuation.ne_zero_iff w).2 hG'
  have hbdImpl : ev E' * ev G' ≠ 0 := mul_ne_zero hEImpl hG'
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · apply gBound_6 w _ _ _ hbdImpl
    have h1 := hQ.mul E G
    rw [hLeAntisymmIdentity_9, hLeAntisymmIdentity_12] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Valuation.map_div, Valuation.map_div, Valuation.map_mul, div_eq_mul_inv,
      div_eq_mul_inv]
    have key : w (ev E) * (w (ev E'))⁻¹ * (w (ev G) * (w (ev G'))⁻¹) *
        (w (ev E') * w (ev G')) = w (ev E) * w (ev G) := by
      calc _ = w (ev E) * w (ev G) * (w (ev E') * (w (ev E'))⁻¹) *
            (w (ev G') * (w (ev G'))⁻¹) := by ac_rfl
        _ = w (ev E) * w (ev G) := by
          rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hd, mul_one, mul_one]
    rw [mul_assoc, key]
  · have h2 := hQ.mul E' G'
    rw [hLeAntisymmIdentity_10, hLeAntisymmIdentity_11, ← Valuation.map_mul] at h2
    have h3 := gBound_6 w _ _ _ hbdImpl h2
    rw [Valuation.map_mul, Valuation.map_mul, mul_comm (w (p : F))]
    exact mul_le_mul_right h3 _

theorem matrixBound_228 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ)
    (hrep : ∀ g : F, ∃ E E' : S, ev E' ≠ 0 ∧ g = ev E / ev E' ∧ N E ≤ w (ev E) ∧
      N E' ≤ w (ev E')) :
    ∃ δ : F → F, (∀ g h, w (δ (g + h) - δ g - δ h) ≤ w (p : F) * max (w g) (w h)) ∧
      (∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w (p : F) * (w g * w h)) ∧
      ∀ E E' : S, ev E' ≠ 0 → N E ≤ w (ev E) → N E' ≤ w (ev E') →
        w (δ (ev E / ev E') - matrixInProof_4 ev Δ E E') ≤ w (p : F) * w (ev E / ev E') := by
  choose E E' hEImpl hg hN hN' using hrep
  have hOneLeMul_5 : ∀ g, ev (E g) = g * ev (E' g) := fun g =>
    ((eq_div_iff (hEImpl g)).mp (hg g)).symm
  have hwE : ∀ g, w (ev (E g)) = w g * w (ev (E' g)) := fun g => by rw [hOneLeMul_5 g, map_mul]
  refine ⟨fun g => matrixInProof_4 ev Δ (E g) (E' g), ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hEImpl g) (hEImpl h)
    have heq : ev (E (g + h)) * ev (E' g * E' h) =
        ev (E g * E' h + E h * E' g) * ev (E' (g + h)) := by
      simp only [map_mul, map_add]
      rw [hOneLeMul_5 (g + h), hOneLeMul_5 g, hOneLeMul_5 h]
      ring
    have hN1 : N (E (g + h)) ≤ max (w g) (w h) * w (ev (E' (g + h))) :=
      (hN _).trans (by rw [hwE]; gcongr; exact w.map_add g h)
    have hN2 : N (E g * E' h + E h * E' g) ≤ max (w g) (w h) * w (ev (E' g * E' h)) := by
      refine (hQ.N_add _ _).trans ?_
      rw [hQ.hMulIdentity_9, hQ.hMulIdentity_9, map_mul, map_mul]
      refine max_le ?_ ?_
      · calc N (E g) * N (E' h) ≤ w (ev (E g)) * w (ev (E' h)) := mul_le_mul' (hN g) (hN' h)
          _ = w g * (w (ev (E' g)) * w (ev (E' h))) := by rw [hwE, mul_assoc]
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc N (E h) * N (E' g) ≤ w (ev (E h)) * w (ev (E' g)) := mul_le_mul' (hN h) (hN' g)
          _ = w h * (w (ev (E' g)) * w (ev (E' h))) := by rw [hwE, mul_assoc, mul_comm (w (ev (E' h)))]
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have hPowBound_4 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.hMulIdentity_9, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := matrixLeMul_23 hQ (E (g + h)) (E' (g + h)) (E g * E' h + E h * E' g)
      (E' g * E' h) (max (w g) (w h)) (hEImpl _) hB heq hN1 (hN' _) hN2 hPowBound_4
    have hH := matrixLeMax_2 hQ (E g) (E' g) (E h) (E' h) (hEImpl g) (hEImpl h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hH
    have e : matrixInProof_4 ev Δ (E (g + h)) (E' (g + h)) - matrixInProof_4 ev Δ (E g) (E' g) - matrixInProof_4 ev Δ (E h) (E' h) =
        (matrixInProof_4 ev Δ (E (g + h)) (E' (g + h)) - matrixInProof_4 ev Δ (E g * E' h + E h * E' g) (E' g * E' h))
        + (matrixInProof_4 ev Δ (E g * E' h + E h * E' g) (E' g * E' h) - matrixInProof_4 ev Δ (E g) (E' g)
          - matrixInProof_4 ev Δ (E h) (E' h)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hH)
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hEImpl g) (hEImpl h)
    have heq : ev (E (g * h)) * ev (E' g * E' h) = ev (E g * E h) * ev (E' (g * h)) := by
      simp only [map_mul]
      rw [hOneLeMul_5 (g * h), hOneLeMul_5 g, hOneLeMul_5 h]
      ring
    have hN1 : N (E (g * h)) ≤ w g * w h * w (ev (E' (g * h))) :=
      (hN _).trans (le_of_eq (by rw [hwE, map_mul]))
    have hN2 : N (E g * E h) ≤ w g * w h * w (ev (E' g * E' h)) := by
      rw [hQ.hMulIdentity_9, map_mul]
      calc N (E g) * N (E h) ≤ w (ev (E g)) * w (ev (E h)) := mul_le_mul' (hN g) (hN h)
        _ = _ := by rw [hwE, hwE, map_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    have hPowBound_4 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.hMulIdentity_9, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := matrixLeMul_23 hQ (E (g * h)) (E' (g * h)) (E g * E h) (E' g * E' h)
      (w g * w h) (hEImpl _) hB heq hN1 (hN' _) hN2 hPowBound_4
    have hI := matrixLeMul_18 hQ (E g) (E' g) (E h) (E' h) (hEImpl g) (hEImpl h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hI
    have e : matrixInProof_4 ev Δ (E (g * h)) (E' (g * h)) - g * matrixInProof_4 ev Δ (E h) (E' h)
        - h * matrixInProof_4 ev Δ (E g) (E' g) =
        (matrixInProof_4 ev Δ (E (g * h)) (E' (g * h)) - matrixInProof_4 ev Δ (E g * E h) (E' g * E' h))
        + (matrixInProof_4 ev Δ (E g * E h) (E' g * E' h) - g * matrixInProof_4 ev Δ (E h) (E' h)
          - h * matrixInProof_4 ev Δ (E g) (E' g)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hI)
  · intro A A' hA' hNoetherian hAHNoetherian
    dsimp only
    generalize hgd : ev A / ev A' = g
    have hMatrixNonneg : ev A = g * ev A' := by rw [← hgd, div_mul_cancel₀ _ hA']
    have heq : ev A * ev (E' g) = ev (E g) * ev A' := by rw [hMatrixNonneg, hOneLeMul_5 g]; ring
    have intermediateFieldInProof_132 : N A ≤ w g * w (ev A') := hNoetherian.trans (le_of_eq (by rw [hMatrixNonneg, map_mul]))
    have hMulBound_25 : N (E g) ≤ w g * w (ev (E' g)) := (hN g).trans (le_of_eq (hwE g))
    have key := matrixLeMul_23 hQ A A' (E g) (E' g) (w g) hA' (hEImpl g) heq intermediateFieldInProof_132 hAHNoetherian hMulBound_25 (hN' g)
    rw [w.map_sub_swap]
    exact key

theorem intermediateFieldEqZero_5 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : intermediateFieldInProof_79 l a 0 = 0 := by
  simp [intermediateFieldInProof_79, ex]

theorem intermediateFieldIdentity_62 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : intermediateFieldInProof_79 l a 1 = C (l 1) := by
  rw [← C_1, intermediateFieldEqMul_3, one_mul]

theorem matrixIdentityEqAlgebraMap_2 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    matrixIdentity_10 l a (algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) P) =
      algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l a P - C (l 1) * P) := by
  unfold matrixIdentity_10
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, intermediateFieldIdentity_62]
  simp only [map_one, one_mul, one_pow, div_one, map_sub, map_mul]
  ring

theorem matrixIdentityEqZero_5 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : matrixIdentity_10 l a 0 = 0 := by
  have h := matrixIdentityEqAlgebraMap_2 l a 0
  rw [map_zero, intermediateFieldEqZero_5, mul_zero, sub_zero, map_zero] at h
  exact h

theorem matrixIdentityEqAlgebraMap_4 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a t : PadicAlgCl p) :
    matrixIdentity_10 l a (algebraMap (PadicAlgCl p) (hcoordEachInl p) t) =
      algebraMap (PadicAlgCl p) (hcoordEachInl p) (t * l t - t * l 1) := by
  have e : ∀ x : PadicAlgCl p, algebraMap (PadicAlgCl p) (hcoordEachInl p) x =
      algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) (PadicAlgCl p)[X] (hcoordEachInl p),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, e, matrixIdentityEqAlgebraMap_2, intermediateFieldEqMul_3, ← C_mul, ← C_sub, mul_comm (l 1) t]

theorem matrixIdentityEqZero_6 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : matrixIdentity_10 l a 1 = 0 := by
  have h := matrixIdentityEqAlgebraMap_4 l a 1
  rw [map_one, one_mul, sub_self, map_zero] at h
  exact h

theorem matrixIdentityEqZero_8 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) :
    matrixIdentity_10 l a (RatFunc.X - algebraMap (PadicAlgCl p) (hcoordEachInl p) a) = 0 := by
  have e : RatFunc.X - algebraMap (PadicAlgCl p) (hcoordEachInl p) a =
      algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hx : ex a (X - C a) = X := by simp [ex]
  have hd : intermediateFieldInProof_79 l a (X - C a) = C (l 1) * (X - C a) := by
    unfold intermediateFieldInProof_79
    rw [hx, Polynomial.sum_X_index (by simp)]
    simp
  rw [e, matrixIdentityEqAlgebraMap_2, hd, sub_self, map_zero]

theorem toRingHomIdentity_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l) {z : F}
    (hz : Transcendental (PadicAlgCl p) z) (w : Valuation F Γ) (hr : ∀ g, primrecSucc (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) (a : PadicAlgCl p)
    (η s : F) :
    diagonalEqSubmoduleZMod (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a) η s 1 = 0 ∧
    (∀ e, diagonalEqSubmoduleZMod (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a) η s (Polynomial.C e) = padicAlgCl_2 hz (matrixIdentity_10 l a e)) ∧
    (∀ t, w (padicAlgCl_2 hz (matrixIdentity_10 l a (algebraMap (PadicAlgCl p) (hcoordEachInl p) t)) - algebraMap _ F (t * l t)) ≤
      w (p : F) * w (algebraMap _ F t)) ∧
    padicAlgCl_2 hz (matrixIdentity_10 l a (RatFunc.X - algebraMap (PadicAlgCl p) (hcoordEachInl p) a)) = 0 := by
  have hj0 : (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a 0) = 0 := by rw [matrixIdentityEqZero_5, map_zero]
  have hC : ∀ e, diagonalEqSubmoduleZMod (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a) η s (Polynomial.C e) = padicAlgCl_2 hz (matrixIdentity_10 l a e) := by
    intro e
    unfold diagonalEqSubmoduleZMod
    rw [Polynomial.sum_C_index (by rw [hj0, zero_mul]), derivative_C, eval₂_zero, zero_mul,
      add_zero, pow_zero, mul_one]
    rfl
  refine ⟨?_, hC, ?_, ?_⟩
  · rw [← C_1, hC, ← map_one (algebraMap (PadicAlgCl p) (hcoordEachInl p)), matrixIdentityEqAlgebraMap_4, one_mul,
      sub_self, map_zero, map_zero]
  · intro t
    rw [matrixIdentityEqAlgebraMap_4, AlgHom.commutes, ← map_sub,
      show t * l t - t * l 1 - t * l t = -(t * l 1) by ring, map_neg, Valuation.map_neg]
    refine valuationLeMax_2 w hr hn _ _ ?_
    have h1 : ‖l 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ := by
      have := hl.1 1 1 one_ne_zero one_ne_zero
      rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [matrixIdentityEqZero_8, map_zero]

end singleIdentityFderiv

theorem singleIdentityFderiv : SpaceAnalyticAtCondition := by
  intro p _ F _ _ D l z c η Φ hl hE H hF a ρ hA
  have hP : SubElimCondition z c η := singleIdentityFderiv.freeInvDiv p F D z c η Φ hE H hF
  obtain ⟨j, hj⟩ : ∃ j : singleIdentityFderiv.hcoordEachInl p →+* F, j = (singleIdentityFderiv.padicAlgCl_2 hE.free).toRingHom := ⟨_, rfl⟩
  have hap : IsHomogeneousSubalgebraCondition p ((H.v a ρ).comap j) (singleIdentityFderiv.matrixIdentity_10 l a) := hj ▸ singleIdentityFderiv.comapToRingHom_4 hl H hE.free hA
  have hη : H.v a ρ η ≤ 1 := (hF.small a ρ hA).le
  obtain ⟨hdegImpl, hdvd⟩ := singleIdentityFderiv.subDvdE hE
  rw [← hj] at hdvd
  obtain ⟨m, hm⟩ : ∃ m : (singleIdentityFderiv.hcoordEachInl p)[X], m = X - singleIdentityFderiv.tendstoGtCoeff c Φ := ⟨_, rfl⟩
  rw [← hm] at hdegImpl hdvd
  have logHeightLeFinrank : m.eval₂ j η = 0 := by
    have h1 := (singleIdentityFderiv.coeffEqMvPolynomial_11 hE H hF hA Φ).1
    rw [← hj] at h1
    rw [hm, eval₂_sub, eval₂_X, h1, ← hE.root, sub_self]
  have hm' : (derivative m).eval₂ j η ≠ 0 := by
    intro h0
    have hd := hdvd _ h0
    have hNeInProof : derivative m ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.mp h
      omega
    have h1 := natDegree_le_of_dvd hd hNeInProof
    have h2 := natDegree_derivative_lt (p := m) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s : F, s = -(m.sum fun n e => j (singleIdentityFderiv.matrixIdentity_10 l a e) * η ^ n) /
      (derivative m).eval₂ j η := ⟨_, rfl⟩
  have hMulNeMulNeZero_2 : singleIdentityFderiv.diagonalEqSubmoduleZMod j (singleIdentityFderiv.matrixIdentity_10 l a) η s m = 0 := by
    rw [singleIdentityFderiv.diagonalEqSubmoduleZMod, hs]
    field_simp
    ring
  obtain ⟨hAlgebraicNumbers, hsub, hMatrixIdentity_250⟩ := singleIdentityFderiv.evalLeMax (H.v a ρ) j (singleIdentityFderiv.matrixIdentity_10 l a) hap η s hη
  have hMatrixIdentityIdentity_9 := singleIdentityFderiv.evalLeSupportSup (H.v a ρ) j (singleIdentityFderiv.matrixIdentity_10 l a) hap η s hη
  have hQ : singleIdentityFderiv.ValuationMaxNAddPadicAlgClData p (H.v a ρ) (Polynomial.eval₂RingHom j η) (singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1)
      (singleIdentityFderiv.diagonalEqSubmoduleZMod j (singleIdentityFderiv.matrixIdentity_10 l a) η s) :=
    { evalLeUniv_2 := hAlgebraicNumbers
      mulIdentity_95 := singleIdentityFderiv.supportSupEqZero_2 _ _
      hSubLeMax := hsub
      N_add := singleIdentityFderiv.supportSupLeMax _ _
      hMulIdentity_9 := singleIdentityFderiv.supportSupIdentity_4 _ one_ne_zero
      add := hMatrixIdentity_250
      mul := hMatrixIdentityIdentity_9
      ker := by
        intro E hE0
        obtain ⟨S, rfl⟩ := hdvd E hE0
        have h1 := hMatrixIdentityIdentity_9 m S
        rw [logHeightLeFinrank, hMulNeMulNeZero_2, zero_mul, mul_zero, sub_zero, sub_zero] at h1
        rwa [singleIdentityFderiv.supportSupIdentity_4 _ one_ne_zero] }
  have hrep : ∀ g : F, ∃ E E' : (singleIdentityFderiv.hcoordEachInl p)[X], Polynomial.eval₂RingHom j η E' ≠ 0 ∧
      g = Polynomial.eval₂RingHom j η E / Polynomial.eval₂RingHom j η E' ∧
      singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1 E ≤ H.v a ρ (Polynomial.eval₂RingHom j η E) ∧
      singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1 E' ≤ H.v a ρ (Polynomial.eval₂RingHom j η E') := by
    intro g
    have h1 := singleIdentityFderiv.evalDistinct_30 hE H hF hA hP g
    rw [← hj] at h1
    simpa using h1
  obtain ⟨δ', haddImpl, hmul, hcomp⟩ := singleIdentityFderiv.matrixBound_228 hQ hrep
  obtain ⟨hK1, hK2, subgroupInProof_124, extInProof_14⟩ := singleIdentityFderiv.toRingHomIdentity_7 l hl hE.free (H.v a ρ) (H.real a ρ) (H.norm a ρ) a η s
  rw [← hj] at hK1 hK2
  have hjj : ∀ e, singleIdentityFderiv.padicAlgCl_2 hE.free e = j e := fun e => by rw [hj]; rfl
  simp only [hjj] at hK2 subgroupInProof_124 extInProof_14
  have honeImpl : singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1 (1 : (singleIdentityFderiv.hcoordEachInl p)[X]) ≤
      H.v a ρ (Polynomial.eval₂RingHom j η 1) := by
    rw [← Polynomial.C_1, singleIdentityFderiv.supportSupIdentity_2]
    simp
  have key : ∀ e : singleIdentityFderiv.hcoordEachInl p, H.v a ρ (δ' (j e) - j (singleIdentityFderiv.matrixIdentity_10 l a e)) ≤ H.v a ρ (p : F) * H.v a ρ (j e) := by
    intro e
    have h1 := hcomp (Polynomial.C e) 1 (by simp) (by rw [singleIdentityFderiv.supportSupIdentity_2]; simp) honeImpl
    simpa [singleIdentityFderiv.matrixInProof_4, hK1, hK2] using h1
  have hprime : H.v a ρ (δ' p - p) ≤ H.v a ρ (p : F) * H.v a ρ (p : F) := by
    have h1 := key (p : singleIdentityFderiv.hcoordEachInl p)
    have h2 := hap.prime
    rw [Valuation.comap_apply, Valuation.comap_apply, map_sub, map_natCast] at h2
    rw [map_natCast] at h1
    calc H.v a ρ (δ' p - p) = H.v a ρ ((δ' p - j (singleIdentityFderiv.matrixIdentity_10 l a p)) + (j (singleIdentityFderiv.matrixIdentity_10 l a p) - p)) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hc : ∀ t, H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      H.v a ρ (p : F) * H.v a ρ (algebraMap _ F t) := by
    intro t
    have h1 := key (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t)
    have h2 := subgroupInProof_124 t
    have ht : j (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t) = algebraMap _ F t := by
      rw [hj]; exact (singleIdentityFderiv.padicAlgCl_2 hE.free).commutes t
    rw [ht] at h1
    calc H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) =
        H.v a ρ ((δ' (algebraMap _ F t) - j (singleIdentityFderiv.matrixIdentity_10 l a (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t))) +
          (j (singleIdentityFderiv.matrixIdentity_10 l a (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t)) - algebraMap _ F (t * l t))) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hz0Impl : H.v a ρ (δ' (z - algebraMap _ F a)) ≤ H.v a ρ (p : F) * H.v a ρ (z - algebraMap _ F a) := by
    have h1 := key (RatFunc.X - algebraMap _ (singleIdentityFderiv.hcoordEachInl p) a)
    have maxNonnegative_9 : j (RatFunc.X - algebraMap _ (singleIdentityFderiv.hcoordEachInl p) a) = z - algebraMap _ F a := by
      have hX : singleIdentityFderiv.padicAlgCl_2 hE.free RatFunc.X = z := by
        have := singleIdentityFderiv.algebraMapEqAeval_30 hE.free (Polynomial.X : (PadicAlgCl p)[X])
        rwa [RatFunc.algebraMap_X, aeval_X] at this
      rw [hj]
      show singleIdentityFderiv.padicAlgCl_2 hE.free (RatFunc.X - algebraMap _ (singleIdentityFderiv.hcoordEachInl p) a) = _
      rw [map_sub, hX, AlgHom.commutes]
    rw [maxNonnegative_9, extInProof_14, sub_zero] at h1
    exact h1
  exact singleIdentityFderiv.algebraMapIdentity_20 l z hE.free a (H.v a ρ) (H.real a ρ) (H.norm a ρ) hl.2.2 δ' ⟨haddImpl, hmul, hprime⟩
    hc hz0Impl

end Arithmetic.PadicValuationGraphs
