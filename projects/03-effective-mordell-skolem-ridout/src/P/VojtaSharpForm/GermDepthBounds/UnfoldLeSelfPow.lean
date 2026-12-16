import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
open Fintype (card)

namespace TowerConditionTowerCondition_2

private theorem towerIdentity (h k x : ℕ) : tower (h + k) x = tower h (tower k x) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement.tower, ih, AbcStatement.tower]

private theorem monotoneTower (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem yLeTower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem towerBoundInProof_31 (h x : ℕ) : tower h x + 1 ≤ tower h (x + 1) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih =>
    rw [AbcStatement.tower, AbcStatement.tower]
    calc 2 ^ tower h x + 1 ≤ 2 ^ tower h x * 2 := by have := Nat.one_le_two_pow (n := tower h x); omega
      _ = 2 ^ (tower h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem towerBoundInProof_23 (h x : ℕ) : 2 * tower (h + 1) x ≤ tower (h + 1) (x + 1) := by
  rw [AbcStatement.tower, AbcStatement.tower]
  calc 2 * 2 ^ tower h x = 2 ^ (tower h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right (by norm_num) (towerBoundInProof_31 h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem addLeTower_5 (n d β : ℕ) : towerInProof (n + d) β ≤ tower 5 (top n d β) := by
  unfold towerInProof top
  rw [show (5 : ℕ) = 4 + 1 from rfl, towerIdentity]
  refine monotoneTower 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = tower 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem topLePow_4 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem addBound_121 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    towerInProof (n + d) (2 * (g + 1)) ≤ towerInProof_2 g :=
  (addLeTower_5 n d _).trans (monotoneTower 5 (by have := topLePow_4 hn hd; omega))

private theorem addBound_179 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + towerInProof (n + d) (2 * (g + 1))) ≤ towerInProof_2 g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := addLeTower_5 n d (2 * (g + 1))
  rw [← hA] at hT
  have finsuppSingle_53 : d * (n + 1) ≤ tower 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (yLeTower 5 A)
  have h4 : 4 * tower 5 A ≤ tower 5 (A + 2) := by
    have h1 := towerBoundInProof_23 4 A
    have h2 := towerBoundInProof_23 4 (A + 1)
    have h3 : 2 * tower 5 A ≤ tower 5 (A + 1) := h1
    have h3Impl : 2 * tower 5 (A + 1) ≤ tower 5 (A + 2) := h2
    omega
  have hB : tower 5 (A + 2) ≤ towerInProof_2 g := monotoneTower 5 (topLePow_4 hn hd)
  set T := tower 5 A
  set S := towerInProof (n + d) (2 * (g + 1))
  omega

private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem supportIdentity_4 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem mvPolynomialLeAdd {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (supportBound) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := supportBound _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem mvPolynomialLeOne_45 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem boundedDegreeMvPolynomial_11 {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    Bounded b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(mvPolynomialLeOne_45 f).trans (by omega),
    (mvPolynomialLeAdd f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem boundedDegreeMvPolynomial {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvPolynomialNeZero_6 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def mvPolynomialEmpty_2 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def existsMvPolynomialAeval_2 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - mvPolynomialEmpty_2 n k

private theorem boundedDegree_101 {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : Bounded b (existsMvPolynomialAeval_2 n k) := by
  classical
  have hdegImpl : (mvPolynomialEmpty_2 n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact mvPolynomialLeOne_45 _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (mvPolynomialEmpty_2 n k).support, ((mvPolynomialEmpty_2 n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact mvPolynomialLeAdd _
    | some i => simp [mvPolynomialEmpty_2, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold existsMvPolynomialAeval_2
  rw [sub_eq_add_neg]
  refine (supportBound _ _).trans ?_
  rw [supportIdentity_4]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def algebraMapIff {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def arithmeticPoints {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def elimInProof_33 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem matrixEqOne_28 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (elimInProof_33 s (arithmeticPoints k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (elimInProof_33 s (arithmeticPoints none t) : F)) = 1 := by
      ext s t
      simp [elimInProof_33, arithmeticPoints, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (elimInProof_33 s (arithmeticPoints (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [elimInProof_33, arithmeticPoints, Matrix.mul_apply]
        · simp [elimInProof_33, arithmeticPoints, Matrix.mul_apply, hs]
      · simp [elimInProof_33, arithmeticPoints, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

private theorem elimEqProd {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : matrixDet_3 z elimInProof_33 (arithmeticPoints k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => elimInProof_33 s (arithmeticPoints k t) / z (arithmeticPoints k t)) =
      (Matrix.of fun s t : Fin n => (elimInProof_33 s (arithmeticPoints k t) : F)) *
        Matrix.diagonal fun t => (z (arithmeticPoints k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [matrixDet_3, hM, Matrix.det_mul, matrixEqOne_28, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [arithmeticPoints, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (arithmeticPoints (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [arithmeticPoints]
      · exact Finset.prod_congr rfl fun t ht => by simp [arithmeticPoints, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

private theorem logHeightEqZero {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have hNeInProof : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have hvImpl : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq hNeInProof]
  simp [hvImpl]

private def elimSucc {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem finrankBound_15 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (algebraMapIff x) := by
  have hA : logHeight (elimSucc (F := F) n) = 0 := by
    refine logHeightEqZero _ (fun e => ?_) (0, none) (by simp [elimSucc])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [elimSucc, hj]
    · by_cases hj : j = 0
      · simp [elimSucc, hj]
      · by_cases h : j = i.succ <;> simp [elimSucc, hj, h]
  have hy : (fun j => ∑ k, elimSucc n (j, k) * algebraMapIff x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [elimSucc, algebraMapIff, Fintype.sum_option]
    | succ i => simp [elimSucc, algebraMapIff, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (elimSucc (F := F) n) (algebraMapIff x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ PairForm.normFinrank w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem heightOneSpectrumMemAsIdeal {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, algebraMapIff x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem existsCardGen {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, algebraMapIff x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, matrixDet_3 (algebraMapIff x) elimInProof_33 (a w) ≠ 0) ∧ (∀ w, matrixDet_3 (algebraMapIff x) elimInProof_33 (b w) ≠ 0) ∧
      logHeight (algebraMapIff x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        PairForm.normFinrank w ≤ infinitePlaceMult (matrixDet_3 (algebraMapIff x) elimInProof_33) (fun I s => algebraMapIff x (I s)) a b := by
  set z := algebraMapIff x with ratFunc_83
  set P := ∏ k, z k with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with hJdef
  have hJImpl : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, matrixDet_3 z elimInProof_33 (arithmeticPoints k) = J k := elimEqProd z hz
  choose submatrixEqMul hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw complexInProof_8 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => arithmeticPoints (submatrixEqMul v), fun w => arithmeticPoints (kw w), fun v => by rw [hJ']; exact hJImpl _,
    fun w => by rw [hJ']; exact hJImpl _, ?_⟩
  have hfin := heightOneSpectrumMemAsIdeal x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), PairForm.normFinrank w =
      ∑ w ∈ S, PairForm.normFinrank w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have hgood : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have hFinitePlaceIdentity_3 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [hPdef, map_prod]; exact Finset.prod_eq_one fun k _ => hgood w hw k
    simp [hJdef, map_div₀, hgood w hw, hwP]
  have hInfinitePlace_2 : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (hJImpl none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have hFinitePlace_3 : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (hJImpl none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have hJz : J = P⁻¹ • z := funext fun k => by simp [hJdef, div_eq_inv_mul]
    have hJ0Impl : J ≠ 0 := fun h => hJImpl none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← hJz, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hJ0Impl, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hInfinitePlace_2 v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (hFinitePlace_3 w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (hInfinitePlace_2 v).ne'), Real.log_prod (fun w _ => (hFinitePlace_3 w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra hwS
      exact hw (hFinitePlaceIdentity_3 w hwS)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ PairForm.normFinrank w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, PairForm.normFinrank w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra hwS
      exact hw (by simp [hFinitePlaceIdentity_3 w hwS, hc0 w hwS])
  rw [infinitePlaceMult]
  simp only [hJ', hkv, complexInProof_8]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact logNonneg_3 w
  · simp [hgood w hw]

private theorem logHeightCons_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem dualNumberEqInr {n : ℕ} (k : Option (Fin n)) : dualNumber_3 (existsMvPolynomialAeval_2 n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [dualNumber_3, existsMvPolynomialAeval_2, mvPolynomialEmpty_2, map_sum]

private theorem tangentGtElim_2 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    TangentImpl (dualNumber_3 (existsMvPolynomialAeval_2 n)) (Sum.elim x (algebraMapIff x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => elimInProof_33 s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [dualNumberEqInr, algebraMapIff, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (algebraMapIff x)) (pderiv (Sum.inr j) (dualNumber_3 (existsMvPolynomialAeval_2 n) i))) = 1 := by
      ext i j
      cases i <;> simp [dualNumberEqInr, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [dualNumberEqInr, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      elimInProof_33, Finset.sum_ite_eq, Finset.filter_eq']

private theorem boundedDegree {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : Bounded e H) (he : e ≤ e') :
    Bounded e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem expBound_8 {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (hlowImpl : T - N ≤ FS)
    (hupImpl : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (realInProof_179 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have differentiableOnEqExp : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with hLogIdentity_17
  have hα0 : 0 ≤ α := by positivity
  have hPowBound_88 : α * n ≤ 1 / (g + 2) := by
    rw [hLogIdentity_17, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hLogHeightIdentity_4 : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hPowBound_88 hY)
  set K : ℝ := d * Real.log (n + 1) + s with hLogIdentity_4
  have hLogNonneg : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have hAddIdentity_21 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have hOneIdentity_12 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have hidImpl : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [hidImpl]
    exact mul_le_mul_of_nonneg_left hAddIdentity_21 (by positivity)
  have hFinrankLeFactorial : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have hCardEqBy_11 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [hLogIdentity_4]; linarith
      _ ≤ c := hC
  rw [mul_add] at hOneIdentity_12
  linarith

end TowerConditionTowerCondition_2

open TowerConditionTowerCondition_2 in
theorem unfoldLeSelfPow : TowerConditionTowerCondition_2 := by
  intro _ hD g n hn F _ _ hHcoordEachIdentity x
  have hMaxEqAdd : g + 2 ≤ towerInProof_2 g := by
    unfold towerInProof_2
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (yLeTower 5 _)
  by_cases hz : ∃ k, algebraMapIff x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize towerInProof_2 g = c at hMaxEqAdd
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, mvPolynomialNeZero_6 id, boundedDegreeMvPolynomial_11 (by omega) id, ?_⟩
      simpa [algebraMapIff] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, boundedDegreeMvPolynomial (by omega) i, by simpa [algebraMapIff] using hk⟩
  push Not at hz
  clear hMaxEqAdd
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have realInProof_179 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (existsMvPolynomialAeval_2 n) (by simp) (by simp; omega) (boundedDegree_101 hn2) F
    (Sum.elim x (algebraMapIff x)) _ (tangentGtElim_2 x)
  clear hD
  rcases hQ with hE | hallImpl
  · left
    obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hE
    exact ⟨H, hH0, boundedDegree boundedDegree_138 (addBound_121 hn hHcoordEachIdentity), hAevalIdentity_5⟩
  right
  obtain ⟨a, b, ha, hb, hlowImpl⟩ := existsCardGen x hz
  have hupImpl := hallImpl (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear hallImpl
  change infinitePlaceMult (matrixDet_3 (algebraMapIff x) elimInProof_33) (fun I s => algebraMapIff x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (towerInProof (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at hupImpl
  have hC := addBound_179 hn hHcoordEachIdentity
  generalize towerInProof (n + finrank ℚ F) (2 * (g + 1)) = s at hC hupImpl
  generalize towerInProof_2 g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => logHeightCons_2 x i
  exact expBound_8 (logHeight_nonneg _) hS1 (finrankBound_15 x) hlowImpl hupImpl (by exact_mod_cast realInProof_179)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end Arithmetic.V.SharpForm
