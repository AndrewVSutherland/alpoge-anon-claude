import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomial
import P.TranscendenceValuations.ProjectiveLineMaps.ContainsSpecialLinearNumberField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace EvalDistinctExpSymCondition

theorem cNeArithmeticAction {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineEndomorphism K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.arithmeticActionImpl^[n] (homogeneousCoords x) = c • homogeneousCoords ((evalDistinct f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, smImpl⟩ := M.mvPolynomialModel K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := Pt.existsAlgebraMapRange (ne _ (Pt.valueNeZero_10 ((evalDistinct f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, smImpl, evalDistinct.eq_1 f ((evalDistinct f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem wlogMulNeZero {K : Type} [Field K] {de : ℕ} (f : ProjectiveLineEndomorphism K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (evalDistinct f)^[m] x = (evalDistinct f)^[n] x) : IsPreperiodicPt f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := cNeArithmeticAction f x m
  obtain ⟨b, hb, e₂⟩ := cNeArithmeticAction f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem valuationLtOne_14 (de : ℕ) : ContainsSpecialLinearNumberField_9 de := by
  intro hde factorialBound
  obtain ⟨c, hc, h⟩ := binaryPolynomialLam de hde factorialBound
  have t := mvPolynomialInProof_237
  have hPowEqLeMulOfPosRight_3 := t.maxLeMaxRightMap t.m0 (t.prodEqMul binaryPolynomialSubIff.ofNatCond t.m0)
  obtain ⟨C, -, maxLeMaxRightMap⟩ := hPowEqLeMulOfPosRight_3 de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.mvPolynomialIInfNonnegMap hPowEqLeMulOfPosRight_3 (t.modelInProof t.m0 hPowEqLeMulOfPosRight_3) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have inlInr_2 : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h inlInr_2 ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, canonicalHeight f ((evalDistinct f)^[n] x) = (de : ℝ) ^ n * canonicalHeight f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', sizeIdentity_5, evalDistinct.eq_1 f ((evalDistinct f)^[n] x),
        (maxLeMaxRightMap K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (Pt.valueNeZero_10 _))).2.2.2.2.2, (maxLeMaxRightMap K f _ (Pt.valueNeZero_10 _)).2.2.2.1,
        ← sizeIdentity_5, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (evalDistinct f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (maxLeMaxRightMap K f _ (Pt.valueNeZero_10 x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 inlInr_2)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (wlogMulNeZero f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def updateGt_6 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : ProjectiveLineEndomorphism K 4 where
  F := M.natDegreeIdentity 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.natDegreeIdentity 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  isHomogeneous_F := M.isHomogeneousInProof_29 _ _
  isHomogeneous_G := M.isHomogeneousInProof_29 _ _
  no_common_zero v hvImpl := by
    by_contra hn
    push Not at hn
    rw [M.aevalEqPow, M.aevalEqPow] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => hvImpl (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem updateGtEqPow {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (updateGt_6 W).arithmeticActionImpl ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [ProjectiveLineEndomorphism.arithmeticActionImpl, updateGt_6]
  simp only [M.mvPolynomialEqSum_3]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem evalDistinctEqXRep {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    evalDistinct (updateGt_6 W) (abelianVarietyGrpProper P.xRep) = abelianVarietyGrpProper (P + P).xRep := by
  cases P with
  | zero =>
    change evalDistinct (updateGt_6 W) (abelianVarietyGrpProper (homogeneousCoords none)) = abelianVarietyGrpProper ((0 : W.toAffine.Point) + 0).xRep
    rw [Pt.sizeEqX, add_zero, evalDistinct, homogeneousCoords, updateGtEqPow, Point.xRep_zero]
    simp [abelianVarietyGrpProper]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = homogeneousCoords (some x) from rfl, Pt.sizeEqX, evalDistinct, homogeneousCoords, updateGtEqPow, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [abelianVarietyGrpProper]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [abelianVarietyGrpProper, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem nNeValuation : ContainsSpecialLinearNumberField_7 := by
  intro factorialBound
  obtain ⟨c, -, h⟩ := mvPolynomialInProof_583 4 (by norm_num) factorialBound
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (evalDistinct (updateGt_6 W))^[n] (abelianVarietyGrpProper P.xRep) = abelianVarietyGrpProper (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, evalDistinctEqXRep, pow_succ', mul_smul, two_smul]
  have a := h K (updateGt_6 W) (T.image fun P => abelianVarietyGrpProper P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact wlogMulNeZero _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, homogeneousCoords (abelianVarietyGrpProper P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg homogeneousCoords (Pt.sizeEqX none)
    | some x y h => exact congrArg homogeneousCoords (Pt.sizeEqX (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => abelianVarietyGrpProper P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg homogeneousCoords (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end EvalDistinctExpSymCondition

end ProjectiveLineDynamics.mvPolynomialInProof_2

theorem ProjectiveLineDynamics.mvPolynomialInProof_830 : ProjectiveLineDynamics.ContainsSpecialLinearNumberField_7 := ProjectiveLineDynamics.mvPolynomialInProof_2.EvalDistinctExpSymCondition.nNeValuation

theorem ProjectiveLineDynamics.mvPolynomialInProof_939 (de : ℕ) : ProjectiveLineDynamics.ContainsSpecialLinearNumberField_9 de := ProjectiveLineDynamics.mvPolynomialInProof_2.EvalDistinctExpSymCondition.valuationLtOne_14 de
