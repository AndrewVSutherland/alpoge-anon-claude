module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.BombieriLangHeights.DivisorialModels.LogNonneg
import P.BombieriLangHeights.DivisorialModels.TprodPiTensorProduct

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Real

section Value
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [LiftLangCondition.pointEq z z.A.zero_mem]
  exact map_zero z.φ

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [LiftLangCondition.pointEq z z.A.one_mem]
  exact map_one z.φ

private theorem addNePadicValRat {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [LiftLangCondition.pointEq z ha, LiftLangCondition.pointEq z hc, LiftLangCondition.pointEq z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem mapNegNegMemEq {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [LiftLangCondition.pointEq z ha, LiftLangCondition.pointEq z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem prodIdentity_4 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, LiftLangCondition.pointEq z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (LiftLangCondition.pointEq z (hf i)).symm

private theorem mulEqOne_48 {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← LiftLangCondition.algebraMapInProof_2 z ha hai, mul_inv_cancel₀ h0, valuationEqOne]

end Value

section Norms
variable (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem normEqOne : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem normIdentity_13 (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem normIdentity_70 (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← normIdentity_13 hL, neg_mul_neg, one_mul, normEqOne hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, normIdentity_13 hL, hm, one_mul]

private theorem normIdentity_25 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := normEqOne hL w, map_mul' := normIdentity_13 hL w }
  exact map_prod φ f Finset.univ

private theorem boundBound {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem boundIdentity (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem normEqOne_56 (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [normEqOne hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, normEqOne hL, normIdentity_70 hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem factorialDivisibility_4 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem logBound_451 {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem normFinrankNonneg_2 {F ι : Type} [Field F] [NumberField F] (hL : NumberFieldPlaceCondition) (w : Place F) (u : ι → F) :
    0 ≤ normNormFinrank w u ∧ normNormFinrank w u ≤ w.logNorm := by
  have h0 : 0 ≤ w.logNorm := ((hL F).2.1 w 1 1).2.2.1
  unfold normNormFinrank
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def arithmeticInProof_245 {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private def indepInProof_33 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    FieldCharZeroCharZeroQuotData where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem algOfSize_38 {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (l : Fin P.n) (c : Fin 3) :
    AlgOfSize (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ AlgOfSize (G^[2] g) (P.x ∘ T) (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) c) ∧
      AlgOfSize (G^[3] g) (P.x ∘ T) (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) c)⁻¹ := by
  let E := indepInProof_33 P T hP.2.1
  have hτ : AlgOfSize g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : AlgOfSize (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : AlgOfSize (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have hDerivativeIdentity_2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hG2Impl : G^[2] g = G (G g) := rfl
  have hG3 : G^[3] g = G (G (G g)) := rfl
  have hu : AlgOfSize (G^[2] g) E.y (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) c) := by
    rw [hG2Impl]
    have ha := (hS.1 E (G g) _ _ h1 (LiftLangCondition.algOfSize hDerivativeIdentity_2 hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := LiftLangCondition.algOfSize (hDerivativeIdentity_2.trans (hG.valuationStrictBound_2 (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [hG3]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem normIdentity_42 (hL : NumberFieldPlaceCondition) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : PointImpl K F) (w : Place F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 x c)) = 1 ∧ arithmeticInProof_245 x c ∈ z.A ∧
      0 < w.norm (z.val (arithmeticInProof_245 x c)) ∧ -log (w.norm (z.val (arithmeticInProof_245 x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have honeImpl : w.norm (z.val 1) = 1 := by rw [valuationEqOne, normEqOne hL]
  have hplImpl : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← normIdentity_13 hL, mulEqOne_48 z hx hxi hx0, normEqOne hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show arithmeticInProof_245 x 1 = 1 from rfl, honeImpl]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [addNePadicValRat z z.A.one_mem hx, valuationEqOne]
      exact normEqOne_56 hL w h2 h
    · rw [show arithmeticInProof_245 x 1 = 1 from rfl, honeImpl, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show arithmeticInProof_245 x 0 = 1 from rfl, honeImpl]; norm_num, ?_⟩
    rw [show arithmeticInProof_245 x 0 = 1 from rfl, honeImpl, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have hilImpl : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : arithmeticInProof_245 x 2 = -(x⁻¹ * x⁻¹) := by simp [arithmeticInProof_245, sq]
    have hfnImpl : w.norm (z.val (arithmeticInProof_245 x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, mapNegNegMemEq z (z.A.mul_mem hxi hxi), normIdentity_70 hL, LiftLangCondition.algebraMapInProof_2 z hxi hxi, normIdentity_13 hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [hfnImpl]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [addNePadicValRat z z.A.one_mem hxi, valuationEqOne]
      exact normEqOne_56 hL w h2 hilImpl
    · rw [hfnImpl, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := logBound_451 (x := w.norm (z.val x))
      linarith

private theorem matrixDetEqProd_2 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : HeightBounds.ArithmeticEffectiveFormCondition P T)
    (c : Fin P.n → Fin 3) : P.matrixDet (fun l => MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l)) =
      ∏ l, arithmeticInProof_245 (P.x (T l)) (c l) * (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.matrixDet, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [MapAevalToRatAlgHomTheory.powIdentity_196, hD i j]
  split_ifs with h
  · subst h; simp [arithmeticInProof_245, div_eq_mul_inv]
  · simp

private theorem normStrictBound_11 (hL : NumberFieldPlaceCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) {F : Type} [Field F]
    [NumberField F] (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G^[3] g) (P.x ∘ T) z) (w : Place F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, OrthonormalCondition (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.matrixDet u)) ∧
        -log (w.norm (z.val (P.matrixDet u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have hPowIdentity_283 : g ≤ G^[3] g := hG.bLePow 3 g
  have hPowEqLeRfl_8 : G g ≤ G^[3] g := hG.powLeSize (i := 1) (by norm_num) le_rfl
  have hPowEqLeRfl_7 : G^[2] g ≤ G^[3] g := hG.powLeSize (by norm_num) le_rfl
  have hMulEqMapMul : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (LiftLangCondition.algOfSize hPowIdentity_283 (hP.2.2.1 (T l)))
  have hBoundInProof_10 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (LiftLangCondition.algOfSize hPowEqLeRfl_8 (algOfSize_38 hG hS hP l 0).1)
  choose c hc using fun l => normIdentity_42 hL z w h2 (hMulEqMapMul l) (hBoundInProof_10 l) (P.x_ne (T l))
  have heightLeFinrank := fun l => algOfSize_38 hG hS hP l (c l)
  have hMem_23 : ∀ l, MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (LiftLangCondition.algOfSize hPowEqLeRfl_7 (heightLeFinrank l).2.1)
  have extraInProof_2 : ∀ l, (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (heightLeFinrank l).2.2
  have hIdealIdentity_5 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, valueEqZero_2, hIdealIdentity_5] at h
    exact zero_ne_one h
  have hfA : ∀ l, arithmeticInProof_245 (P.x (T l)) (c l) * (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (extraInProof_2 l)
  have hnorm : w.norm (z.val (P.matrixDet fun l => MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (arithmeticInProof_245 (P.x (T l)) (c l))) := by
    rw [matrixDetEqProd_2 hD c, prodIdentity_4 z _ hfA, normIdentity_25 hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [LiftLangCondition.algebraMapInProof_2 z (hc l).2.1 (extraInProof_2 l), normIdentity_13 hL]
    have hinv : w.norm (z.val (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))) *
        w.norm (z.val (MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← normIdentity_13 hL, mulEqOne_48 z (hMem_23 l) (extraInProof_2 l) (hu0 l), normEqOne hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.matrixDet fun l => MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => MapAevalToRatAlgHomTheory.arithmeticSchemeSetting_4 (P.x (T l)) (c l), ⟨fun l => (heightLeFinrank l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, valueEqZero_2, hIdealIdentity_5] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem logBound_596 {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem logBound_308 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem logBound_273 {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (hMulLeAdd : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (hbig : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) hMulLeAdd) h
  rw [log_mul (exp_pos _).ne' hMulLeAdd.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact logBound_451
  rw [sub_zero]
  nlinarith

theorem hgoodProper : LiftCondition_36 := by
  intro hL G G' hG hS absoluteValueInProof_13 hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, hbSImpl, hb0Impl, hdivImpl⟩ := hreg
  have hgood := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hLeTransIdentity_15 : g ≤ G^[2] g := hgood.bLePow 2 g
  have hPowEqHgood_2 : g + 1 ≤ G^[2] g := by have := hgood.addLeMax 2 g; omega
  have hPowEqIterateSuccApply : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := hgood.addLeMax 3 g; omega
    exact hG.le (hgood.mulLeMax h1 hPowEqIterateSuccApply.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have hLogBound_43 : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (boundBound hL w h)
  have hLogIdentity_276 : log (w.bound (factorial (G g))) ≤ log (w.bound (factorial (G' g))) :=
    hLogBound_43 (Nat.factorial_dvd_factorial hGG')
  have hLogIdentity_321 : log (w.bound (factorial (G g))) ≤ log (w.bound (factorial (G (G^[2] g)))) :=
    hLogBound_43 (Nat.factorial_dvd_factorial (hgood.1 hLeTransIdentity_15))
  have hNB : (e + 1) * log (w.bound (factorial (G (G^[2] g)))) ≤ log (w.bound (factorial (G' g))) := by
    have h := hLogBound_43 (N := factorial (G (G^[2] g)) ^ (e + 1)) (N' := factorial (G' g))
      (by rw [PNat.pow_coe]
          exact (factorialDivisibility_4 (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [boundIdentity hL, log_pow] at h
    push_cast at h
    exact h
  have hLogEqLogNonneg_16 : 0 ≤ log (w.bound (factorial (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨powMemMem, i₀, hsA, hJA, hA⟩ := absoluteValueInProof_13 g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => hbSImpl) ⟨0, hb0Impl⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := hdivImpl O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (LiftLangCondition.algOfSize hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * normNormFinrank w (z.val ∘ powMemMem) + log (w.bound (factorial (G g))) ≤
      log (w.bound (factorial (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, OrthonormalCondition (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u)) + log (w.bound (factorial (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨powMemMem, ⟨fun l => LiftLangCondition.algOfSize hGG' (hsA l), hJA⟩,
      logBound_596 e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := normFinrankNonneg_2 hL w (z.val ∘ powMemMem)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : normNormFinrank (Sum.inl v : Place F) (z.val ∘ powMemMem) = 0 := by simp [normNormFinrank, Place.logNorm]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : Place.bound (.inr v) (factorial (G (G^[2] g))) = 1
    ·
      have h2 : Place.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((boundBound hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := hgood.valuationStrictBound_2 (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, hMatrixDistinct_3⟩ := normStrictBound_11 hL hgood hS hP hD z
        (fun f hf => hz f (LiftLangCondition.algOfSize h3 hf)) (.inr v) h2
      have hSequenceIdentity : AlgOfSizeValuationSubringCondition (G^[2] g) P T e t b := ⟨LiftLangCondition.boundedDegree_9 hLeTransIdentity_15 hP, hD, hs.trans hLeTransIdentity_15,
        he.trans hLeTransIdentity_15, fun j => LiftLangCondition.algOfSize hLeTransIdentity_15 (htS j), LiftLangCondition.algOfSize hLeTransIdentity_15 hbSImpl, hb0Impl, hdivImpl⟩
      obtain ⟨u', hF', hU', aMemB⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial hPowEqHgood_2 hSequenceIdentity hF₀ F z v
        (fun f hf => hz f (LiftLangCondition.algOfSize (hPowEqIterateSuccApply.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : normNormFinrank (Sum.inr v : Place F) (z.val ∘ u') = 0 := by
        unfold normNormFinrank
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have hEquivPermEqBy : OrthonormalCondition (G' g) P T u' :=
        ⟨fun l => LiftLangCondition.algOfSize (hPowEqIterateSuccApply.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases aMemB with h1 | h1
      · exact ⟨u', hEquivPermEqBy, by rw [hc']; exact logBound_308 e hLogEqLogNonneg_16 hQ h1⟩
      · by_cases hbig : log⁺ (Place.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (Place.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * Place.logNorm (.inr v)
        · exact ⟨u', hEquivPermEqBy, by rw [hc']; exact logBound_273 e (g + 1) hLogEqLogNonneg_16 hQ hJ₀ hMatrixDistinct_3 h1 hbig⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have hOneIdentity_13 : (e : ℝ) * Place.logNorm (.inr v) ≤
              (log⁺ (Place.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (Place.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at hbig
            nlinarith
          have qIdentity := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have differentiableOnEqExp := ((hL F).2.1 (.inr v) (factorial (G (G^[2] g))) 1).2.2.2 hN
      have qIdentity := mul_le_mul_of_nonneg_left (hΛ.2.trans differentiableOnEqExp) he0
      push_cast at hNB
      nlinarith

end Arithmetic.DivisorialModels
