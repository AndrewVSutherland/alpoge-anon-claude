import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2

noncomputable section
namespace Arithmetic.PointsImpl.UnivGcdCondition
open NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveForm (Bounded Exceptional TangentImpl matrixDet_3)
open Fintype (card)

def algebraMapIff {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def arithmeticPoints {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def elimInProof_33 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem matrixEqOne_28 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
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

theorem elimEqProd {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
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

theorem logHeightEqZero {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have hNeInProof : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have hvImpl : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq hNeInProof]
  simp [hvImpl]

def elimSucc {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem finrankBound_15 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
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

theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ PairForm.normFinrank w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem heightOneSpectrumMemAsIdeal {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, algebraMapIff x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem existsCardGen {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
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

theorem logHeightCons_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end Arithmetic.PointsImpl.UnivGcdCondition
