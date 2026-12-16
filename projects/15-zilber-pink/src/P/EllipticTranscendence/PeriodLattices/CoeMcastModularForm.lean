import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.J.QuotientFuncMkToCuspFormApplyTheory

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem powerSeriesEqOne_5 (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem polynomialEqDiscriminant : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (JInvariantUnlikelyIntersections.discriminantInProof τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have hEcImpl : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, hEcImpl, powerSeriesEqOne_5, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', hdegImpl, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hdegImpl.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (JInvariantUnlikelyIntersections.discriminantInProof τ * discriminant τ) ^ (m + 1) := by
        rw [hEcImpl, ModularForm.coe_pow, Pi.pow_apply, JInvariantUnlikelyIntersections.discriminantEqPow, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def matrixGeneralLinearGroup_3 (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def matrixGeneralLinearGroup_2 (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (matrixGeneralLinearGroup_3 n)

theorem matrixEqAdd_17 (n : ℕ) : (matrixGeneralLinearGroup_2 n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixGeneralLinearGroup_2, matrixGeneralLinearGroup_3, Matrix.GeneralLinearGroup.map]

theorem detEqAdd_2 (n : ℕ) : ((matrixGeneralLinearGroup_2 n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, matrixEqAdd_17, Matrix.det_fin_two_of]; ring

theorem detPos_5 (n : ℕ) : 0 < ((matrixGeneralLinearGroup_2 n).det : ℝ) := by
  rw [detEqAdd_2]; positivity

instance instConjActToConjAct (n : ℕ) : (ConjAct.toConjAct (matrixGeneralLinearGroup_2 n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (matrixGeneralLinearGroup_3 n)⁻¹
  rwa [map_inv] at h

theorem addIdentity_439 (n : ℕ) (w : ℍ) : ((matrixGeneralLinearGroup_2 n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (detPos_5 n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, matrixEqAdd_17]

theorem upperHalfPlaneEqZ (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (matrixGeneralLinearGroup_2 n) z = z := by
  have h := detPos_5 n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem upperHalfPlaneEqOne (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (matrixGeneralLinearGroup_2 n) w = 1 := by
  simp [UpperHalfPlane.denom, matrixEqAdd_17]

def FractionRingMvPolynomialCarrier (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem quotientFuncIdentity {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (matrixGeneralLinearGroup_2 n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (matrixGeneralLinearGroup_2 n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] matrixGeneralLinearGroup_2 n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] matrixGeneralLinearGroup_2 n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem mulIdentity_1310 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] matrixGeneralLinearGroup_2 n) ∣[(12 : ℤ)] γ⁻¹) τ =
      FractionRingMvPolynomialCarrier n γ τ * f (matrixGeneralLinearGroup_2 n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, upperHalfPlaneEqZ, upperHalfPlaneEqOne, detEqAdd_2, FractionRingMvPolynomialCarrier]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem valueNeZero_295 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : FractionRingMvPolynomialCarrier n γ τ ≠ 0 := by
  unfold FractionRingMvPolynomialCarrier
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev subgroupInProof_3 (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (matrixGeneralLinearGroup_2 n)⁻¹ • 𝒮ℒ

abbrev SubgroupSubgroupOfCarrier (n : ℕ) : Type := 𝒮ℒ ⧸ (subgroupInProof_3 n).subgroupOf 𝒮ℒ

def E3 : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def modularFormInProof_9 : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def modularFormInProof (y : ℂ) : ModularForm 𝒮ℒ 12 := E3 - y • modularFormInProof_9

theorem powIdentity_759 (w : ℍ) : E3 w = E₄ w ^ 3 := by
  have h : ⇑E3 = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem modularFormEqDiscriminant (w : ℍ) : modularFormInProof_9 w = discriminant w := rfl

theorem modularFormEqDiscriminant_2 (y : ℂ) (w : ℍ) : modularFormInProof y w = discriminant w * (JInvariantUnlikelyIntersections.discriminantInProof w - y) := by
  have h1 : modularFormInProof y w = E3 w - y * modularFormInProof_9 w := rfl
  rw [h1, powIdentity_759, modularFormEqDiscriminant, ← JInvariantUnlikelyIntersections.discriminantEqPow]
  ring

def matrixInProof_17 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : SubgroupSubgroupOfCarrier n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (matrixGeneralLinearGroup_2 n)) q τ

def matrixSpecialLinearGroup (n : ℕ) (γ : SL(2, ℤ)) : SubgroupSubgroupOfCarrier n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : SubgroupSubgroupOfCarrier n) : ∃ γ : SL(2, ℤ), q = matrixSpecialLinearGroup n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem matrixEqMul_58 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    matrixInProof_17 f n (matrixSpecialLinearGroup n γ) τ = FractionRingMvPolynomialCarrier n γ τ * f (matrixGeneralLinearGroup_2 n • (γ⁻¹ • τ)) := by
  unfold matrixInProof_17 matrixSpecialLinearGroup
  rw [quotientFuncIdentity, mulIdentity_1310]

theorem matrixIdentity_904 (n : ℕ) (y : ℂ) (q : SubgroupSubgroupOfCarrier n) (τ : ℍ) :
    matrixInProof_17 (modularFormInProof y) n q τ = matrixInProof_17 E3 n q τ - y * matrixInProof_17 modularFormInProof_9 n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [matrixEqMul_58, matrixEqMul_58, matrixEqMul_58, modularFormEqDiscriminant_2, powIdentity_759, modularFormEqDiscriminant, ← JInvariantUnlikelyIntersections.discriminantEqPow]
  ring

def polynomialInProof_53 (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (SubgroupSubgroupOfCarrier n)
  ∏ q : SubgroupSubgroupOfCarrier n, (Polynomial.C (matrixInProof_17 E3 n q τ) - Polynomial.C (matrixInProof_17 modularFormInProof_9 n q τ) * Polynomial.X)

theorem modularFormEqPolynomial (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (modularFormInProof y) (matrixGeneralLinearGroup_2 n))) τ = (polynomialInProof_53 n τ).eval y := by
  let _ := Fintype.ofFinite (SubgroupSubgroupOfCarrier n)
  rw [ModularForm.coe_norm, Finset.prod_apply, polynomialInProof_53, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := matrixIdentity_904 n y q τ
  unfold matrixInProof_17 at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, matrixInProof_17]
  ring

theorem polynomialLeCard_5 (n : ℕ) (τ : ℍ) : (polynomialInProof_53 n τ).natDegree ≤ Nat.card (SubgroupSubgroupOfCarrier n) := by
  let _ := Fintype.ofFinite (SubgroupSubgroupOfCarrier n)
  rw [Nat.card_eq_fintype_card, polynomialInProof_53]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : SubgroupSubgroupOfCarrier n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (SubgroupSubgroupOfCarrier n) := by simp

theorem polynomialEqMatrix_3 (n : ℕ) (y : ℂ) (q : SubgroupSubgroupOfCarrier n) (τ : ℍ) :
    (Polynomial.C (matrixInProof_17 E3 n q τ) - Polynomial.C (matrixInProof_17 modularFormInProof_9 n q τ) * Polynomial.X).eval y =
      matrixInProof_17 (modularFormInProof y) n q τ := by
  rw [matrixIdentity_904]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem polynomialIffDiscriminant (n : ℕ) (τ : ℍ) (y : ℂ) :
    (polynomialInProof_53 n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), JInvariantUnlikelyIntersections.discriminantInProof (matrixGeneralLinearGroup_2 n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (SubgroupSubgroupOfCarrier n)
  rw [polynomialInProof_53, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [polynomialEqMatrix_3, matrixEqMul_58, modularFormEqDiscriminant_2] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (valueNeZero_295 n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨matrixSpecialLinearGroup n γ, Finset.mem_univ _, ?_⟩
    rw [polynomialEqMatrix_3, matrixEqMul_58, modularFormEqDiscriminant_2, hγ, sub_self, mul_zero, mul_zero]

theorem polynomialNeZero_15 (n : ℕ) (τ : ℍ) : polynomialInProof_53 n τ ≠ 0 := by
  let _ := Fintype.ofFinite (SubgroupSubgroupOfCarrier n)
  rw [polynomialInProof_53, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (matrixInProof_17 E3 n (matrixSpecialLinearGroup n γ) τ) -
      Polynomial.C (matrixInProof_17 modularFormInProof_9 n (matrixSpecialLinearGroup n γ) τ) * Polynomial.X).coeff 1 =
        -matrixInProof_17 modularFormInProof_9 n (matrixSpecialLinearGroup n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, matrixEqMul_58, modularFormEqDiscriminant] at h1
  exact mul_ne_zero (valueNeZero_295 n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def modularFormCard (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (SubgroupSubgroupOfCarrier n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (modularFormInProof y) (matrixGeneralLinearGroup_2 n)))

def polynomialInProof_3 (n k : ℕ) : Polynomial ℂ := Classical.choose (polynomialEqDiscriminant _ (modularFormCard n k))

theorem polynomialEqDiscriminant_2 (n k : ℕ) (τ : ℍ) :
    (polynomialInProof_53 n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n) * (polynomialInProof_3 n k).eval (JInvariantUnlikelyIntersections.discriminantInProof τ) := by
  rw [← modularFormEqPolynomial]
  have h := (Classical.choose_spec (polynomialEqDiscriminant _ (modularFormCard n k))).2 τ
  rw [show modularFormCard n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def polynomialInProof_2 (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (SubgroupSubgroupOfCarrier n) + 1),
    Polynomial.C (polynomialInProof_3 n k) *
      (Lagrange.basis (Finset.range (Nat.card (SubgroupSubgroupOfCarrier n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem polynomialIdentity_84 (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (JInvariantUnlikelyIntersections.discriminantInProof τ) y (polynomialInProof_2 n) =
      (polynomialInProof_53 n τ).eval y / discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n) := by
  have hΔ : discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := polynomialInProof_53 n τ * Polynomial.C (discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n))⁻¹ with hR
  have hdegImpl : R.degree < ((Finset.range (Nat.card (SubgroupSubgroupOfCarrier n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (polynomialLeCard_5 n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (SubgroupSubgroupOfCarrier n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj hdegImpl
  have hvImpl : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (polynomialInProof_3 n i).eval (JInvariantUnlikelyIntersections.discriminantInProof τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, polynomialEqDiscriminant_2]
    field_simp
  rw [hvImpl] at hL
  have h2 : Polynomial.evalEval (JInvariantUnlikelyIntersections.discriminantInProof τ) y (polynomialInProof_2 n) =
      (Lagrange.interpolate (Finset.range (Nat.card (SubgroupSubgroupOfCarrier n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (polynomialInProof_3 n i).eval (JInvariantUnlikelyIntersections.discriminantInProof τ)).eval y := by
    rw [Lagrange.interpolate_apply, polynomialInProof_2, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem polynomialUpperHalfPlane : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨polynomialInProof_2 n, ?_, fun x y => ?_⟩
  · intro h0
    apply polynomialNeZero_15 n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := polynomialIdentity_84 n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := JInvariantUnlikelyIntersections.J.symOfApply x
      rw [polynomialIdentity_84, div_eq_zero_iff, or_iff_left (hΔ τ), polynomialIffDiscriminant] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, matrixGeneralLinearGroup_2 n • (γ⁻¹ • τ), addIdentity_439 n _, ?_, hγ.symm⟩
      exact ((JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory.discriminantIdentity_3 γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [polynomialIdentity_84, div_eq_zero_iff, or_iff_left (hΔ σ), polynomialIffDiscriminant]
      refine ⟨1, ?_⟩
      have h1 : matrixGeneralLinearGroup_2 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, addIdentity_439, hσ']
      rw [h1]

end

end JInvariantUnlikelyIntersections.J.QuotientFuncMkToCuspFormApplyTheory

namespace JInvariantUnlikelyIntersections.J

theorem coeMcast_3 : JInvariantUnlikelyIntersections.J.ModularFormPolynomialCondition := QuotientFuncMkToCuspFormApplyTheory.polynomialEqDiscriminant

theorem coeMcast : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition := QuotientFuncMkToCuspFormApplyTheory.polynomialUpperHalfPlane

theorem coeMcast_2 : JInvariantUnlikelyIntersections.J.SubmoduleIdealConditionCondition := ⟨coeMcast_3, coeMcast⟩

end JInvariantUnlikelyIntersections.J
