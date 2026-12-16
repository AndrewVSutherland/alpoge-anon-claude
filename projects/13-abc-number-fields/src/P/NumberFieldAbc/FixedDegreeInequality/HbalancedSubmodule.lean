import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition
import P.NumberFieldAbc.FixedDegreeInequality.Matrix

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.RelativeForm.NumberFieldMatrixCondition_4 NumberFieldInfinitePlaceCondition_6
open AbcStatement (ht)
open Fintype (card)

namespace CardBoundCondition_2
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem valueEqZero_19 : ht (0 : F) = 0 := by simp [ht]

theorem singleIdentity_7 : ht (1 : F) = 0 := by simp [ht]

theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← unfoldLogHeightEq y]
  exact mulLeAdd_2 x y⁻¹

theorem addLeLog_2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem sumLeCard_2 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [valueEqZero_19]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := addLeLog_2 (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem powLeNatAbs (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [powEqMul_3]
  · simp [unfoldLogHeightEq, powEqMul_3]

theorem logBound_10 (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [valueEqZero_19]
  | succ n ih =>
    push_cast
    have := addLeLog_2 (n : F) 1
    rw [singleIdentity_7] at this
    linarith

theorem abcStatementLeLog (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using logBound_10 (F := F) m
  · simpa [unfoldLogHeightEq_2] using logBound_10 (F := F) m

theorem logBound_318 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using oneBound_27 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have hvImpl (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, hvImpl, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem posLogIdentity {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem addBound_305 {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (posLogIdentity (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← unfoldLogHeightEq u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem powLeAdd_12 (hF : MonotoneConditionCondition) (g : ℕ) :
    1000 ≤ (arithmeticInProof 0)^[10] g ∧ g ≤ (arithmeticInProof 0)^[10] g ∧ existsLogCard 0 1 ((g + 1) ^ 3) ≤ (arithmeticInProof 0)^[10] g ∧
      ((arithmeticInProof 0)^[10] g) ^ 16 ≤ existsLogCard 0 2 g := by
  obtain ⟨hcastInProof, -, hPowEqMatrix⟩ := hF 0
  obtain ⟨hmono, hpowImpl, hmul, -⟩ := hPowEqMatrix (arithmeticInProof 0) hcastInProof
  have hQ : ∀ i j, i ≤ j → (arithmeticInProof 0)^[i] g ≤ (arithmeticInProof 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (arithmeticInProof 0)^[i] g → x ^ 2 ≤ (arithmeticInProof 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have hPowEqLeTrans_2 : 1000 ≤ (arithmeticInProof 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have toIntegerInProof : (g + 1) ^ 3 ≤ (arithmeticInProof 0)^[1] g := by
    refine hpowImpl 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : existsLogCard 0 1 ((g + 1) ^ 3) ≤ (arithmeticInProof 0)^[10] g := by
    calc existsLogCard 0 1 ((g + 1) ^ 3) = (arithmeticInProof 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (arithmeticInProof 0)^[9] ((arithmeticInProof 0)^[1] g) := hmono _ _ _ _ le_rfl toIntegerInProof
      _ = (arithmeticInProof 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨hPowEqLeTrans_2.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have expInProof_148 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((arithmeticInProof 0)^[10] g) ^ 16 = (((((arithmeticInProof 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact expInProof_148.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem mulLeAdd_49 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem cardBound_172 (hQ : NumberFieldQuotOfSizeCondition (existsLogCard 0 1)) (leadInProof_7 : MatrixLeadCondition) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((mulEqFactorial M τ).1 l i) ≤ existsLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((mulEqFactorial M τ).2 i k) ≤ existsLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ existsLogCard 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ existsLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have hCBound_2 : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have hlowImpl : ∀ x : F, ht x ≤ B → ht x ≤ existsLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG hCBound_2))
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B', hSubmoduleDepMembership⟩ := leadInProof_7 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      ComputableMatrixCondition M τ p.1 p.2) ⟨(Y, B'), hSubmoduleDepMembership⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => hlowImpl _ (hM l i), fun i k => hlowImpl _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [singleIdentity_7, valueEqZero_19, hB]

theorem addBound_448 {ι : Type} [Fintype ι] [DecidableEq ι] {κ : DepTauCardDepData ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (hValueNeZero_21 : κ.ShiftCondition W) (a b : ι) : ht (matrixInProof_138 κ u a b) ≤ ht u + 2 * W := by
  have hu0 := valueNonneg_2 u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (abcStatementLeLog _).trans (by exact_mod_cast hValueNeZero_21.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have honeImpl : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [valueEqZero_19, singleIdentity_7] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := matrixEqOne_25 (Int.cast_ne_zero.2 (hValueNeZero_21.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixInProof_286,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [logBound_11 u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [logBound_11 (-(κ.e a : F)) (κ.e κ.i₀ : F), unfoldLogHeightEq_2 (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact honeImpl _ (by split_ifs <;> simp)
  · simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.one_apply]
    exact honeImpl _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem logNonneg_28 (d : NumberFieldMatrixInfinitePlaceData F s r) (hJImpl : 0 ≤ d.J) (hOneLeMul_2 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.logEvalIff ∧ d.logEvalIff ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg hJImpl (by linarith)
  have hyJImpl : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self hJImpl hOneLeMul_2
  have hpos : 0 < d.evalIff := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.evalIff : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold NumberFieldMatrixInfinitePlaceData.evalIff
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold NumberFieldMatrixInfinitePlaceData.logEvalIff
  calc Real.log d.evalIff ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem sizeLeLog (d : NumberFieldMatrixInfinitePlaceData F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (hValueNonneg_23 : 0 ≤ Λ) (hS : 0 ≤ d.logEvalIff) :
    ht (d.factorialInProof_19 b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
  have hl2Impl : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, Bool.false_eq_true, ↓reduceIte, one_pow, singleIdentity_7]
    linarith
  · simp only [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, ↓reduceIte]
    rw [powEqMul_3, unfoldLogHeightEq]
    have hscImpl : ht (d.evalIff : F) ≤ d.logEvalIff := logBound_318 (F := F) d.evalIff
    have heightLeFinrank : (d.size j k : ℝ) * d.logEvalIff ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
      unfold NumberFieldMatrixInfinitePlaceData.size
      split_ifs with h
      · refine (mulLeAdd_49 (add_nonneg (le_max_right _ _) hl2Impl) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) hValueNonneg_23
        linarith
      · exact (mulLeAdd_49 hl2Impl hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.evalIff : F) ≤ d.size j k * d.logEvalIff :=
          mul_le_mul_of_nonneg_left hscImpl (Nat.cast_nonneg _)
      _ ≤ _ := heightLeFinrank

theorem fieldIdentityLeB (d : NumberFieldMatrixInfinitePlaceData F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.fieldIdentity π j l k) ≤ B := by
  unfold NumberFieldMatrixInfinitePlaceData.fieldIdentity
  split_ifs
  · exact hν _ _
  · rwa [singleIdentity_7]
  · rwa [valueEqZero_19]

theorem logBound_455 (d : NumberFieldMatrixInfinitePlaceData F s r) (ch : ShapeOrderClsShapeData s r φ)
    (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (j : ℕ) {BsImpl shapeInProof_6 ElimInlCondition : ℝ} (hValueNonneg_115 : 0 ≤ shapeInProof_6)
    (hs : ∀ a b, ht (matrixInProof_138 κ (d.u κ.real) a b) ≤ BsImpl) (hν : ∀ l a, ht (d.ν l a) ≤ shapeInProof_6)
    (hvImpl : ∀ k, ht (d.factorialInProof_19 κ.real ^ d.size j k) ≤ ElimInlCondition) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.matrixInProof_173 ch κ j l k) ≤ (s + r) * (BsImpl + shapeInProof_6 + Real.log 2) + ElimInlCondition := by
  unfold NumberFieldMatrixInfinitePlaceData.matrixInProof_173
  rw [Matrix.mul_diagonal]
  refine (mulLeAdd_2 _ _).trans (add_le_add ?_ (hvImpl k))
  rw [Matrix.mul_apply]
  refine (sumLeCard_2 _ _).trans ?_
  have h : ∑ m, ht (matrixInProof_138 κ (d.u κ.real) l m * d.fieldIdentity (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (BsImpl + shapeInProof_6) := Finset.sum_le_sum fun m _ =>
    (mulLeAdd_2 _ _).trans (add_le_add (hs l m) (fieldIdentityLeB d _ j hValueNonneg_115 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem addBound_307 {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι} {κ₁ : FinitePlace F → DepTauCardDepData ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S)
    (hMin : MatrixDetCondition_13 x V (fun w => matrixInProof_138 (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine addBound_305 hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨hValueNeZero_21, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((matrixInProof_138 (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := matrixEqOne_25
      (Int.cast_ne_zero.2 (hValueNeZero_21.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : matrixInProof_138 (κ₁ w) (u false) = matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact matrixEqAdd_14 _ _ (fun i =>
          (matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact oneBound_27 w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : matrixInProof_138 (κ₁ w) (u false) = 1 := by simp [matrixInProof_138, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem valueEqZero_342 {N J : ℝ} (hN : 1000 ≤ N) (hJImpl : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) hJImpl
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end CardBoundCondition_2
open CardBoundCondition_2

theorem hbalancedSubmodule : CardBoundCondition_2 := by
  intro hF hQ leadInProof_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, hbalanced, -, hKW, -, -, hTotalDegreeLeG, -, -, hJImpl, hsum, -, hAevalIdentity_26, hHbalanced, hMin, hL, -⟩ := hP
  obtain ⟨hPowEqLeTrans_2, hCoeffLeN, hHN, hMulBound_25⟩ := powLeAdd_12 hF g
  generalize (arithmeticInProof 0)^[10] g = submoduleInProof_35 at hPowEqLeTrans_2 hCoeffLeN hHN hMulBound_25
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℝ, N = submoduleInProof_35 := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [hXIdentity_2]; exact_mod_cast hPowEqLeTrans_2
  have inlInr : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (existsLogCard 0 2 g : ℝ) := by rw [hXIdentity_2]; exact_mod_cast hMulBound_25
  have hGenusEqG : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans hTotalDegreeLeG)
  have hKN : (d.K : ℝ) ≤ N := by rw [hXIdentity_2]; exact_mod_cast hGenusEqG.trans hCoeffLeN
  have hWDvdN : (d.W : ℝ) ≤ N := by rw [hXIdentity_2]; exact_mod_cast hTotalDegreeLeG.trans hCoeffLeN
  have hnN : (s : ℝ) + r ≤ N := by rw [hXIdentity_2]; exact_mod_cast (hK.trans hGenusEqG).trans hCoeffLeN
  have hn0Impl : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have hPowIdentity_153 : (existsLogCard 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [hXIdentity_2]; exact_mod_cast hHN
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ cfInProof_2 F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold cfInProof_2
    positivity
  have hc1 : 1 ≤ heightImpl c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => valueNonneg_2 (c i)
    unfold heightImpl
    linarith
  have hG1Impl : (1 : ℝ) ≤ existsLogCard 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have hcJ : heightImpl c + cfInProof_2 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) hG1Impl) hJImpl
  have hJ1 : 1 ≤ d.J := by linarith
  have hJ0Impl : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ valueEqZero_342 hN hJ0Impl a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) hJ0Impl
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg inlInr a) hJ0Impl
  have hIdealEqBy_2 : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN hJ0Impl)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => valueNonneg_2 (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (hHbalanced.1 a).2
    have h6Impl := mul_le_mul_of_nonneg_right hKN hJ0Impl
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, hIdealEqBy_2 1]
  have hVbImpl : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (hAevalIdentity_26 a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold heightImpl at hcJ; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [hIdealEqBy_2 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valueNonneg_2 (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valueNonneg_2 (d.x i)]
    have h1 := mul_le_mul hPowIdentity_153 hB h0 inlInr
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (matrixInProof_153 d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := logBound_11 (V b l) (d.x l)
    unfold matrixInProof_153
    linarith [hVbImpl b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have hL0Impl : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg hJ0Impl (Nat.cast_nonneg k)) (hL a).le
  have hLbImpl : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (matrixInProof_153 d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have hs2Impl : ∑ l, ∑ b, ht (matrixInProof_153 d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg inlInr (hP0 4)))
    have e6 : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, hIdealEqBy_2 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := addBound_307 hHbalanced hMin hL0Impl l a
    linarith [hLbImpl a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have hOneLeMul_2 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := logNonneg_28 d hJ0Impl hOneLeMul_2
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hvImpl : ∀ b, ht (d.factorialInProof_19 b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, Bool.false_eq_true, ↓reduceIte, singleIdentity_7]; exact hP0 1
    · simp only [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, ↓reduceIte, unfoldLogHeightEq]
      have := logBound_318 (F := F) d.evalIff
      have : Real.log d.evalIff = d.logEvalIff := rfl
      linarith [hIdealEqBy_2 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j kkImpl, ht (d.factorialInProof_19 b ^ d.size j kkImpl) ≤ N ^ 8 * d.J := by
    intro b j kkImpl
    have h := sizeLeLog d b j kkImpl hLbImpl (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ hn0Impl hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (hl2Impl.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), hIdealEqBy_2 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (matrixInProof_138 (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := addBound_448 (hHbalanced.1 (ch.shape f).real).1 (hC.1 f) a b
    have hW2Impl : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right hWDvdN hJ0Impl
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l kkImpl, ht (d.matrixInProof_173 ch (ch.shape f) j l kkImpl) ≤ N ^ 10 * d.J := by
    intro f j l kkImpl
    have h := logBound_455 d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l kkImpl
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), hIdealEqBy_2 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, hLogIdentity_3]) inlInr
    have intermediateFieldIndepConditionMap : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.matrixInProof_155 ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i kkImpl, ht ((d.matrixInProof_155 ch f j).2 i kkImpl) ≤ N ^ 14 * d.J := by
    intro f j
    have h := cardBound_172 hQ leadInProof_7 (d.matrixInProof_173 ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (existsLogCard 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ hPowIdentity_153
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (arithmeticInProof 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN hn0Impl inlInr) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg inlInr inlInr)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (existsLogCard 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [hIdealEqBy_2 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 inlInr
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold NumberFieldMatrixInfinitePlaceData.matrixInProof_155
    exact ⟨fun l i => (h.1 l i).trans hB, fun i kkImpl => (h.2 i kkImpl).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ existsLogCard 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG hJ0Impl))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun kkImpl => key 8 (by norm_num) _ (hν l kkImpl)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (hvImpl a)⟩, fun j f i => ?_⟩
  have hValueNeZero_21 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := mulLeAdd_2 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := powLeNatAbs (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast hValueNeZero_21.1 l) hWDvdN
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (valueNonneg_2 _) inlInr
    have e3Impl : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    refine (logBound_11 _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, singleIdentity_7]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [valueEqZero_19]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [valueEqZero_19]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hvImpl (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using (hfac f _).2 q.1 q.2

end Arithmetic.FixedDegree
