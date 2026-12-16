import P.EffectiveAbelianVarieties.RiemannForms.FlatMap

namespace ComputableAlgebraicNumbers

open Complex ComplexConjugate

def EncArrTopEncData {A : Type} [Primcodable A] (f : A → ℂ) : Prop :=
  ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - ((q (a, n)).1.1 + (q (a, n)).1.2 * I) / ((q (a, n)).2 + 1)‖ ≤ 1 / 2 ^ n

variable {A B : Type} [Primcodable A] [Primcodable B] {f g : A → ℂ}

noncomputable def subalgebraMatrix_21 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

def subalgebraMatrix_22 (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * (t.2 + 1) + t.1.1 * (s.2 + 1), s.1.2 * (t.2 + 1) + t.1.2 * (s.2 + 1)),
    s.2 * t.2 + s.2 + t.2)

def subalgebraMatrix_24 (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * t.1.1 - s.1.2 * t.1.2, s.1.1 * t.1.2 + s.1.2 * t.1.1), s.2 * t.2 + s.2 + t.2)

def natAbsInProof_18 (t : (ℤ × ℤ) × ℕ) : ℕ := t.1.1.natAbs + t.1.2.natAbs

@[fun_prop] theorem computableGt_153 {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => subalgebraMatrix_22 (s a) (t a) := by
  unfold subalgebraMatrix_22
  fun_prop

@[fun_prop] theorem computableGt_248 {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => subalgebraMatrix_24 (s a) (t a) := by
  unfold subalgebraMatrix_24
  fun_prop

@[fun_prop] theorem computableGtNatAbs_2 {s : A → (ℤ × ℤ) × ℕ} (hs : Computable s) :
    Computable fun a => natAbsInProof_18 (s a) := by
  unfold natAbsInProof_18
  fun_prop

theorem addIdentity_783 (s t : ℕ) : ((s * t + s + t : ℕ) : ℂ) + 1 = (s + 1) * (t + 1) := by
  push_cast
  ring

theorem addIdentity_1005 (s t : (ℤ × ℤ) × ℕ) : subalgebraMatrix_21 (subalgebraMatrix_22 s t) = subalgebraMatrix_21 s + subalgebraMatrix_21 t := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) s.2
  have := Nat.cast_add_one_ne_zero (R := ℂ) t.2
  simp only [subalgebraMatrix_21, subalgebraMatrix_22, addIdentity_783]
  push_cast
  field_simp
  ring

theorem mulIdentity_1088 (s t : (ℤ × ℤ) × ℕ) : subalgebraMatrix_21 (subalgebraMatrix_24 s t) = subalgebraMatrix_21 s * subalgebraMatrix_21 t := by
  simp only [subalgebraMatrix_21, subalgebraMatrix_24, addIdentity_783]
  rw [div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(s.1.2 * t.1.2 : ℂ)) * I_mul_I

theorem addIdentity_912 (t : (ℤ × ℤ) × ℕ) : (subalgebraMatrix_21 t).re = t.1.1 / (t.2 + 1) := by
  rw [subalgebraMatrix_21, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_re]
  simp

theorem addIdentity_724 (t : (ℤ × ℤ) × ℕ) : (subalgebraMatrix_21 t).im = t.1.2 / (t.2 + 1) := by
  rw [subalgebraMatrix_21, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_im]
  simp

theorem normLeNatAbs_3 (t : (ℤ × ℤ) × ℕ) : ‖subalgebraMatrix_21 t‖ ≤ natAbsInProof_18 t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : (1 : ℝ) ≤ |(t.2 : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    simp
  simp only [addIdentity_912, addIdentity_724, abs_div, natAbsInProof_18, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  exact add_le_add (div_le_self (abs_nonneg _) this) (div_le_self (abs_nonneg _) this)

theorem normStrictBound_15 (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ t, ‖z - subalgebraMatrix_21 t‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h)
  have u : ∀ x : ℝ, |x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1)| ≤ 1 / (k + 1) := fun x => by
    have mvPolynomialInProof : (0 : ℝ) < k + 1 := by positivity
    rw [show x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1) = Int.fract (x * (k + 1)) / (k + 1) by
      rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) mvPolynomialInProof.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le mvPolynomialInProof.le
  refine ⟨((⌊z.re * (k + 1)⌋, ⌊z.im * (k + 1)⌋), k), (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [sub_re, sub_im, addIdentity_912, addIdentity_724]
  linarith [u z.re, u z.im]

theorem computableLePow : EncArrTopEncData f ↔ ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - subalgebraMatrix_21 (q (a, n))‖ ≤ 1 / 2 ^ n := Iff.rfl

theorem funPropLtTwoPowSelf {q : A × ℕ → (ℤ × ℤ) × ℕ} {c : A → ℕ} (hq : Computable q) (hc : Computable c)
    (h : ∀ a n, ‖f a - subalgebraMatrix_21 (q (a, n))‖ ≤ c a / 2 ^ n) : EncArrTopEncData f := by
  refine computableLePow.2 ⟨fun x => q (x.1, x.2 + c x.1), by fun_prop, fun a n => (h a _).trans ?_⟩
  have : (c a : ℝ) ≤ 2 ^ c a := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem funPropGt {t : A → (ℤ × ℤ) × ℕ} (h : Computable t) : EncArrTopEncData fun a => subalgebraMatrix_21 (t a) :=
  computableLePow.2 ⟨fun x => t x.1, by fun_prop, fun a n => by simp⟩

theorem rEPredGt_9 (h : EncArrTopEncData f) : REPred fun a => 0 < (f a).re := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine (OptionToListOptionSomeIffTheory.rEPredGt_7 (q := fun x => (q x).2 + 1 < (q x).1.1.toNat * 2 ^ x.2)
    (affineHeightIdeal.prodIff (by fun_prop) (by fun_prop))).of_eq fun x => ?_
  have e : ∀ n, (q (x, n)).2 + 1 < (q (x, n)).1.1.toNat * 2 ^ n ↔
      1 / 2 ^ n < (subalgebraMatrix_21 (q (x, n))).re := fun n => by
    rw [addIdentity_912, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    generalize (q (x, n)).1.1 = z
    generalize (q (x, n)).2 = k
    rcases le_total 0 z with c | c
    · lift z to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast]
      norm_cast
    · refine iff_of_false (by simp [Int.toNat_eq_zero.2 c]) (not_lt.2 ?_)
      have : (z : ℝ) ≤ 0 := by exact_mod_cast c
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
  have u : ∀ n, |(f x).re - (subalgebraMatrix_21 (q (x, n))).re| ≤ 1 / 2 ^ n := fun n =>
    (abs_re_le_norm (f x - _)).trans (b x n)
  simp only [e]
  refine ⟨fun ⟨n, hn⟩ => by linarith [(abs_le.1 (u n)).1], fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos c) (one_half_lt_one (α := ℝ))
  rw [one_div, inv_pow, ← one_div] at hn
  exact ⟨n, by linarith [(abs_le.1 (u n)).2]⟩

theorem normLeAdd_20 {x y : ℂ} {c : ℝ} {n : ℕ} (h : ‖x‖ ≤ c) (k : ‖x - y‖ ≤ 1 / 2 ^ n) :
    ‖y‖ ≤ c + 1 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  linarith [norm_le_insert x y]

theorem normLeAdd_14 {x y x' y' : ℂ} {a b c d : ℝ} (h : ‖x - x'‖ ≤ a) (k : ‖y - y'‖ ≤ b)
    (h' : ‖y‖ ≤ c) (k' : ‖x'‖ ≤ d) : ‖x * y - x' * y'‖ ≤ a * c + d * b := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact norm_add_le_of_le (norm_mul_le_of_le h h') (norm_mul_le_of_le k' k)

theorem EncArrTopEncData.of_eqImpl (h : EncArrTopEncData f) (k : ∀ a, f a = g a) : EncArrTopEncData g := by
  obtain rfl : f = g := funext k
  exact h

theorem EncArrTopEncData.comp (h : EncArrTopEncData f) {s : B → A} (hs : Computable s) : EncArrTopEncData fun b => f (s b) := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨fun x => q (s x.1, x.2), by fun_prop, fun x n => b _ _⟩

theorem EncArrTopEncData.int {n : A → ℤ} (h : Computable n) : EncArrTopEncData fun a => (n a : ℂ) := by
  exact (funPropGt (t := fun a => ((n a, 0), 0)) (by fun_prop)).of_eqImpl fun a => by simp [subalgebraMatrix_21]

theorem EncArrTopEncData.contDiffAtEqFderiv_2 {n : A → ℕ} (h : Computable n) : EncArrTopEncData fun a => (n a : ℂ) := by
  exact (EncArrTopEncData.int (affineHeightIdeal.natCast h)).of_eqImpl fun a => by simp

theorem EncArrTopEncData.i : EncArrTopEncData fun _ : A => I := by
  exact (funPropGt (t := fun _ => ((0, 1), 0)) (by fun_prop)).of_eqImpl fun a => by simp [subalgebraMatrix_21]

theorem EncArrTopEncData.bound (h : EncArrTopEncData f) : ∃ b : A → ℕ, Computable b ∧ ∀ a, ‖f a‖ ≤ b a := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine ⟨fun x => natAbsInProof_18 (q (x, 0)) + 1, by fun_prop, fun x => ?_⟩
  have := b x 0
  have := normLeNatAbs_3 (q (x, 0))
  have := norm_le_insert' (f x) (subalgebraMatrix_21 (q (x, 0)))
  push_cast
  norm_num at *
  linarith

theorem EncArrTopEncData.add (h : EncArrTopEncData f) (k : EncArrTopEncData g) : EncArrTopEncData fun a => f a + g a := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  obtain ⟨q', a', b'⟩ := computableLePow.1 k
  refine funPropLtTwoPowSelf (q := fun x => subalgebraMatrix_22 (q x) (q' x)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  rw [addIdentity_1005, add_sub_add_comm]
  refine (norm_add_le_of_le (b x n) (b' x n)).trans_eq ?_
  push_cast
  ring

theorem EncArrTopEncData.existsCharZeroIsAlgClosed (h : EncArrTopEncData f) : EncArrTopEncData fun a => -f a := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine computableLePow.2 ⟨fun x => ((-(q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← norm_neg]
  congr 1
  simp only [subalgebraMatrix_21]
  push_cast
  ring

theorem EncArrTopEncData.intermediateFieldGt (h : EncArrTopEncData f) (k : EncArrTopEncData g) : EncArrTopEncData fun a => f a - g a := by
  exact (h.add k.existsCharZeroIsAlgClosed).of_eqImpl fun a => (sub_eq_add_neg _ _).symm

theorem EncArrTopEncData.mul (h : EncArrTopEncData f) (k : EncArrTopEncData g) : EncArrTopEncData fun a => f a * g a := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨d, d₁, d₂⟩ := k.bound
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  obtain ⟨q', a', b'⟩ := computableLePow.1 k
  refine funPropLtTwoPowSelf (q := fun x => subalgebraMatrix_24 (q x) (q' x)) (c := fun x => c x + d x + 1) (by fun_prop)
    (by fun_prop) fun x n => ?_
  have := normLeAdd_14 (b x n) (b' x n) (d₂ x) ((normLeAdd_20 (c₂ x) (b x n)))
  rw [mulIdentity_1088]
  refine this.trans_eq ?_
  push_cast
  ring

theorem EncArrTopEncData.conj (h : EncArrTopEncData f) : EncArrTopEncData fun a => conj (f a) := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine computableLePow.2 ⟨fun x => (((q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← Complex.norm_conj (f x - _)]
  congr 1
  simp [subalgebraMatrix_21]

theorem EncArrTopEncData.computableGt_2 {p : A → Prop} [DecidablePred p] (hp : ComputablePred p) (h : EncArrTopEncData f) (k : EncArrTopEncData g) :
    EncArrTopEncData fun a => if p a then f a else g a := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  obtain ⟨q', a', b'⟩ := computableLePow.1 k
  refine computableLePow.2 ⟨fun x => if p x.1 then q x else q' x,
    affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredGt hp Computable.fst) a a', fun x n => ?_⟩
  by_cases c : p x
  · simpa only [if_pos c] using b x n
  · simpa only [if_neg c] using b' x n

theorem EncArrTopEncData.valuationStrictBound_2 (h : EncArrTopEncData f) (k : EncArrTopEncData g) : REPred fun a => ‖f a‖ < ‖g a‖ := by
  refine (rEPredGt_9 ((k.mul k.conj).intermediateFieldGt (h.mul h.conj))).of_eq fun a => ?_
  rw [mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_re, sub_pos]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

theorem EncArrTopEncData.evalIffFilter (h : EncArrTopEncData f) (k : EncArrTopEncData g) : REPred fun a => f a ≠ g a := by
  exact ((EncArrTopEncData.contDiffAtEqFderiv_2 (Computable.const 0)).valuationStrictBound_2 (h.intermediateFieldGt k)).of_eq fun a => by simp [sub_eq_zero]

theorem EncArrTopEncData.fderivIdentity (h : EncArrTopEncData f) (k : ∀ a, f a ≠ 0) : EncArrTopEncData fun a => (f a)⁻¹ := by
  obtain ⟨c, c₁, c₂⟩ := OptionToListOptionSomeIffTheory.existsPartrecDom ((EncArrTopEncData.contDiffAtEqFderiv_2 (Computable.const 1)).valuationStrictBound_2
    ((h.comp Computable.fst).mul (EncArrTopEncData.contDiffAtEqFderiv_2 (A := A × ℕ) Computable.snd))) fun a => by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖f a‖⁻¹
      refine ⟨m, ?_⟩
      rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 (k a))] at hm
      simpa using hm
  obtain ⟨q, q₁, q₂⟩ := OptionToListOptionSomeIffTheory.existsPartrecDom (A := A × ℕ) (B := (ℤ × ℤ) × ℕ)
    (((((h.comp (s := fun x : (A × ℕ) × (ℤ × ℤ) × ℕ => x.1.1) (by fun_prop)).mul
      (funPropGt Computable.snd)).intermediateFieldGt (EncArrTopEncData.contDiffAtEqFderiv_2 (Computable.const 1))).mul
      (EncArrTopEncData.contDiffAtEqFderiv_2 (n := fun x => 2 ^ x.1.2) (by fun_prop))).valuationStrictBound_2 (EncArrTopEncData.contDiffAtEqFderiv_2 (Computable.const 1)))
    fun a => by
      have pairIdentity := norm_pos_iff.2 (k a.1)
      obtain ⟨t, ht⟩ := normStrictBound_15 (f a.1)⁻¹ (ε := (‖f a.1‖ * 2 ^ a.2)⁻¹) (by positivity)
      refine ⟨t, ?_⟩
      have e : f a.1 * subalgebraMatrix_21 t - 1 = -(f a.1 * ((f a.1)⁻¹ - subalgebraMatrix_21 t)) := by
        rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
      rw [← one_div (_ * _), lt_div_iff₀ (by positivity)] at ht
      simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
        Nat.cast_ofNat, Complex.norm_ofNat]
      linarith
  refine funPropLtTwoPowSelf q₁ c₁ fun a n => ?_
  have u := c₂ a
  have v := q₂ (a, n)
  have e : f a * subalgebraMatrix_21 (q (a, n)) - 1 = -(f a * ((f a)⁻¹ - subalgebraMatrix_21 (q (a, n)))) := by
    rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
  simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
    Nat.cast_ofNat, Complex.norm_ofNat, Complex.norm_natCast] at u v
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ‖(f a)⁻¹ - subalgebraMatrix_21 (q (a, n))‖ * 2 ^ n := by positivity
  have : (0 : ℝ) ≤ c a := by positivity
  nlinarith

theorem EncArrTopEncData.mvPolynomialIffHyperfilter {s : A × ℕ → ℂ} (h : EncArrTopEncData s) (k : ∀ a n, ‖f a - s (a, n)‖ ≤ 1 / 2 ^ n) : EncArrTopEncData f := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine funPropLtTwoPowSelf (q := fun x => q (x, x.2)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s (x, n)) _).trans
    ((add_le_add (k x n) (b (x, n) n)).trans_eq ?_)
  push_cast
  ring

theorem EncArrTopEncData.instRangeSum {s : A × B → ℂ} (h : EncArrTopEncData s) {l : A → List B} (hl : Computable l) :
    EncArrTopEncData fun a => ((l a).map fun b => s (a, b)).sum := by
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine funPropLtTwoPowSelf (q := fun x => (l x.1).foldr (fun y t => subalgebraMatrix_22 (q ((x.1, y), x.2)) t) ((0, 0), 0))
    (c := fun x => (l x).length) (by fun_prop) (by fun_prop) fun x n => ?_
  dsimp only
  induction l x with
  | nil => simp [subalgebraMatrix_21]
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, addIdentity_1005, add_sub_add_comm]
    refine (norm_add_le_of_le (b _ n) ih).trans_eq ?_
    rw [List.length_cons]
    push_cast
    ring

theorem EncArrTopEncData.prodGt_6 {s : A × B → ℂ} (h : EncArrTopEncData s) {l : A → List B} (hl : Computable l) :
    EncArrTopEncData fun a => ((l a).map fun b => s (a, b)).prod := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨q, a, b⟩ := computableLePow.1 h
  refine funPropLtTwoPowSelf (q := fun x => (l x.1).foldr (fun y t => subalgebraMatrix_24 (q ((x.1, y), x.2)) t) ((1, 0), 0))
    (c := fun x => (l x).length * (((l x).map fun y => c (x, y)).sum + 1) ^ (l x).length)
    (by fun_prop) (by fun_prop) fun x n => ?_
  have hM : ∀ y ∈ l x, c (x, y) ≤ ((l x).map fun y => c (x, y)).sum := fun y hy =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  dsimp only
  generalize ((l x).map fun y => c (x, y)).sum = M at hM
  have M1Impl : (0 : ℝ) ≤ M := by positivity
  suffices ‖((l x).map fun b => s (x, b)).prod‖ ≤ (M + 1) ^ (l x).length ∧ _ from this.2
  generalize l x = L at hM ⊢
  induction L with
  | nil => simp [subalgebraMatrix_21]
  | cons y L ih =>
    obtain ⟨i₁, i₂⟩ := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have u : ‖s (x, y)‖ ≤ M := (c₂ _).trans (Nat.cast_le.2 (hM y List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, List.foldr_cons, mulIdentity_1088, List.length_cons, norm_mul]
    have : (0 : ℝ) ≤ (M + 1) ^ L.length := by positivity
    refine ⟨?_, (normLeAdd_14 (b _ n) i₂ i₁ (normLeAdd_20 u (b _ n))).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul (by linarith) i₁ (norm_nonneg _) (by positivity)
    · rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity

theorem EncArrTopEncData.submonoidGtRange {s : A × ℕ → ℂ} (h : EncArrTopEncData s) {n : A → ℕ} (hn : Computable n) :
    EncArrTopEncData fun a => ∑ k ∈ Finset.range (n a), s (a, k) := by
  exact (h.instRangeSum (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun a => by
    induction n a with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem EncArrTopEncData.pow (h : EncArrTopEncData f) {n : A → ℕ} (hn : Computable n) : EncArrTopEncData fun a => f a ^ n a := by
  exact ((h.comp (B := A × ℕ) Computable.fst).prodGt_6 (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun a => by simp

end ComputableAlgebraicNumbers
