module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Disjoint
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogLeComapSubmodule
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.WeierstrassPIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EvalIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open RadialMetricAction ArithmeticGaussianGeometry Matrix SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry}

def rangeBound : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem rangeBoundNeZero (v : Fin 3) : (rangeBound v).det = 1 := by
  fin_cases v <;> simp [rangeBound, Matrix.det_fin_two]
theorem matrixNeZero_47 (v : Fin 3) : (intMatrixCast ℚ (rangeBound v)).det ≠ 0 := by
  rw [intMatrixCast, ← Int.cast_det, rangeBoundNeZero]
  simp
theorem univSupLeOne_2 (v : Fin 3) : maxEntryNatAbs (rangeBound v) ≤ 1 := by
  fin_cases v <;> decide
namespace SubIffFamCondition
variable {a b c : ℕ} {E : BinaryForms.Data A.M 4} {R₀ R₁ : ℕ} {ν : CharZeroInjectiveCondition A} (h : SubIffFamCondition a b c E R₀ R₁ ν)
include h

theorem matrixEqCastSucc (v : Fin 3) : intMatrixCast ℚ (rangeBound v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.mvPolynomialIffEval v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [rangeBound]
theorem matrixInProof_15 : Pairwise fun v w : Fin 3 => intMatrixCast ℚ (rangeBound v) 0 0 * intMatrixCast ℚ (rangeBound w) 0 1 ≠
    intMatrixCast ℚ (rangeBound v) 0 1 * intMatrixCast ℚ (rangeBound w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [rangeBound] at hvw ⊢
def aevalIdentity_8 : SupportMonomialDataMatrixDegData A 3 :=
  ⟨⟨fun v => intMatrixCast ℚ (rangeBound v), matrixNeZero_47, h.matrixInProof_15, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    rangeBound, fun _ => rfl, rangeBoundNeZero, fun _ => h.fin _, 1, univSupLeOne_2⟩

theorem aevalIdentityEqMul : h.aevalIdentity_8.sumR = 3 * R₀ := by
  simp [aevalIdentity_8, BinaryForms.Data.sumR]
theorem aevalIdentityLeRangeBound (e : ℕ) (v : Fin 3) :
    h.aevalIdentity_8.sections e ≤ existsIdealMvPolynomial (intMatrixCast ℚ (rangeBound v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem aevalIdentityIdentity_86 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.sections e =
      h.aevalIdentity_8.sections e ⊓ (BinaryForms.mulEqPrime (E.z 3) R₁).comap (intMatrixCast ℚ (aevalIdentity_10 (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [lastIdentity_3 E h.aevalIdentity_8.toData h.matrixEqCastSucc (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [aevalIdentity_8, h.range]) e, aevalIdentityIdentity_45 he, hR,
    comapSubmoduleIdentity_38 (Nat.cast_ne_zero.2 h.algebraMapDistinct_2) (E.det _) (congrFun h.mvPolynomialIffEval (Fin.last 3))
      (hR ▸ h.rangeInt) he]
  rfl
theorem logHeightLeLog : 2 * R₁ ≤ 2 * E.sumR := by
  rw [h.dEqAdd]
  omega
theorem gEqInl :
    rationalImage (fromCols (aevalIdentity_10 (a : ℤ) c (2 * R₁) (2 * E.sumR))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (directSumSubspace (h.aevalIdentity_8.sections (2 * E.sumR)) (BinaryForms.mulEqPrime (E.z 3) R₁)) = ⊤ := by
  refine evalDistinctEqTop_2 _ ?_
  rw [← h.aevalIdentityIdentity_86 h.logHeightLeLog, sumIdentity_125 _ le_rfl, sumIdentity_125 _ (by rw [h.aevalIdentityEqMul, h.dEqAdd]; omega),
    addIdentity_204 h.rangeInt, h.aevalIdentityEqMul]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, aevalIdentity_8, h.range, h.dEqAdd, A.mass]
  ring
variable (d : ArakelovDegree A)

include d in
theorem mvPolynomialLeLog_6 :
    A.mvPolynomialInProof_4 a (E.z 3) (E.z 0) + A.mvPolynomialInProof_4 b (E.z 3) (E.z 1) + A.mvPolynomialInProof_4 c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁)) ≤
    ∑ ℓ ∈ idealNeZero a ∪ idealNeZero b ∪ idealNeZero c, Real.log ℓ * A.localImageDefect ℓ
      (fromCols (aevalIdentity_10 (a : ℤ) c (2 * R₁) (2 * E.sumR)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (directSumSubspace (h.aevalIdentity_8.sections (2 * E.sumR)) (BinaryForms.mulEqPrime (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (hvImpl : rangeBound v 0 0 * a + rangeBound v 0 1 * c = (u : ℤ)) := by
    have := mvPolynomialLeLog_3 d (finInProof _ h.aevalIdentity_8.fin _) (h.fin _) (h.fin 3) h.rangeInt (rangeBoundNeZero v)
      (h.aevalIdentityLeRangeBound _ v) h.gEqInl hu fun j i => by rw [← hvImpl]; exact powDvdAevalIdentity h.logHeightLeLog _ _ j i
    rwa [sumEqSchemeSetting h.rangeInt (R₀ - (E.z v.castSucc).firstMoment) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).firstMoment) fun j => by ring, one_mul] at this
  have ha := key 0 a h.valueNeZero_44 (by simp [rangeBound])
  have hb := key 1 b h.aevalNeZero_9 (by simp [rangeBound]; have := h.add; omega)
  have hc := key 2 c h.algebraMapDistinct_2 (by simp [rangeBound])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨filterDisjoint h.valueNeZero_44 h.algebraMapDistinct_2 h.coprimeInProof_3,
    filterDisjoint h.aevalNeZero_9 h.algebraMapDistinct_2 h.coprimeInProof_2⟩),
    Finset.sum_union (filterDisjoint h.valueNeZero_44 h.aevalNeZero_9 h.isRelPrimeBind)]
  linarith
theorem finitePlaceEqFinrank {m : ℝ} (sectionsInProof_2 : d.rationalMapDegreeDefect (subInProof_37 (E.z 0) R₀) (matrixInProof_110 (c / a) R₀) ≤
      (E.z 0).firstMoment * Real.log (c / a) + m) :
    d.degSupp ν (h.aevalIdentity_8.sections (2 * E.sumR)) - d.suppLog ν (E.z 3) + A.mvPolynomialInProof_4 a (E.z 3) (E.z 0) +
        A.mvPolynomialInProof_4 b (E.z 3) (E.z 1) + A.mvPolynomialInProof_4 c (E.z 3) (E.z 2) + d.logBound_16 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.sumR + ∑ v, (E.z v).firstMoment) * (R₁ - (E.z 3).firstMoment) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.sumR + R₀)) + lamBinEntropy (2 * E.sumR + 2 * R₁) +
          2 * R₁ * (m + 3 * lamBinEntropy (4 * R₀ + 3)) +
          3 * lamBinEntropy ((2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁))) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  have hΓ := finInProof _ h.aevalIdentity_8.fin (2 * E.sumR)
  have hS : A.IsStepGenerated (BinaryForms.mulEqPrime (E.z 3) R₁) := submoduleSystem fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.disjointImpl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.valueNeZero_44,
      h.disjointImpl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.aevalNeZero_9⟩,
      h.disjointImpl (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.algebraMapDistinct_2⟩
  have aMemIntermediateField_2 := h.aevalIdentityLeRangeBound (2 * E.sumR) 0
  rw [show intMatrixCast ℚ (rangeBound 0) = 1 by simp [rangeBound], submoduleSystemSubEq_2] at aMemIntermediateField_2
  have top := h.gEqInl
  rw [rationalImage, matrixIdentity_150, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, aevalIdentityIdentity_45 h.logHeightLeLog] at top
  obtain ⟨q, hq, hvImpl⟩ := supportMonomialPos d h.a_pos (by have := h.add; omega) h.logHeightLeLog hΓ (h.fin 0) (h.int 0)
    (h.fin 3) aMemIntermediateField_2 top sectionsInProof_2
  have hSubmoduleSystemIdentity_7 := logLeComapSubmodule_2 d _ ν hΓ hS h.gEqInl _ hs hq
  rw [← h.aevalIdentityIdentity_86 h.logHeightLeLog, aevalIdentityIdentity_45 h.logHeightLeLog] at hSubmoduleSystemIdentity_7
  have hSuppLogEqLog : d.degSupp ν (BinaryForms.mulEqPrime (E.z 3) R₁) = -d.suppLog ν (E.z 3) := by
    rw [BinaryForms.mulEqPrime, d.supportMonomialEqSum_2 ν fun j => (h.fin 3).2 _, d.iocIdentity_2 ν (h.fin 3) h.rangeInt, neg_neg,
      iocEqRange R₁ fun x => d.degSupp ν ((E.z 3).step x)]
  have loc := h.mvPolynomialLeLog_6 d
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.aevalNeZero_9
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.algebraMapDistinct_2
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.valueNeZero_44)] at hvImpl
  have hsum : ∑ j, subInProof_50 (E.z 3) R₁ j * ((2 * E.sumR : ℕ) * Real.log 2 +
      ((2 * E.sumR : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).firstMoment) * (Real.log c - Real.log a)) = _ :=
    sumEqSchemeSetting h.rangeInt ((2 * E.sumR : ℕ) * Real.log 2 + ((2 * E.sumR : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).firstMoment) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at hvImpl
  have hLogIdentity_255 : Real.log b ≤ Real.log c :=
    Real.log_le_log hb0Impl (Nat.cast_le.2 (by have := h.add; omega))
  have hLogEqBy_215 : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb0Impl.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have intermediateFieldFrame : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have R1Impl : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have IsOpenIsConnectedCondition := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (rBound_5 (h.int 1) : |(E.z 1).firstMoment| ≤ R₀)
  have hAbsLeIdentity_4 := abs_le.1 (rBound_5 h.rangeInt)
  have M0 := schemeSettingNonneg (z := E.z 3) (R := R₁)
  have M1Impl := schemeSettingLePow (z := E.z 3) (R := R₁)
  have D0Impl := sub_nonneg.2 hAbsLeIdentity_4.2
  have D1 : (R₁ : ℝ) - (E.z 3).firstMoment ≤ 2 * R₁ := by linarith
  have xNeZeroIsHomogeneousXNotMem := sub_nonneg.2 μ1.2
  have hcoordEach := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg xNeZeroIsHomogeneousXNotMem D0Impl)
  have NumberFieldLamCondition := mul_le_mul_of_nonneg_right hLogIdentity_255 M0
  have hscalarImpl := mul_le_mul_of_nonneg_left M1Impl IsOpenIsConnectedCondition
  have FrameCondition_2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).firstMoment) ^ 2 ≤ 4 * R₁ ^ 2) IsOpenIsConnectedCondition
  have CardMvPolynomialCondition_2 := mul_nonneg IsOpenIsConnectedCondition D0Impl
  have ClosedConditionSubmoduleCondition := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).firstMoment ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.dEqAdd, Fintype.card_fin, Fin.sum_univ_four] at hvImpl hSubmoduleSystemIdentity_7 ⊢
  linarith
end SubIffFamCondition
end FromColsSubTheory
end ArithmeticProofFramework
