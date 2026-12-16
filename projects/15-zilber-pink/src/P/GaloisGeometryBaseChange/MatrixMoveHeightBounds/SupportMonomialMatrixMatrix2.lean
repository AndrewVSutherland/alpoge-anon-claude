module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace CoeffMulXZeroCoeffMulXTheory_2

variable {L : Type} [Field L] [NumberField L]

theorem numberFieldEqZero : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem numberFieldLeMul (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have hH0 : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have hbpImpl : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) hH0)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) hH0)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem numberFieldLePow_6 (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := numberFieldLeMul (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem numberFieldLeSum_3 {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have hreImpl : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [hreImpl]
    have := numberFieldLePow_6 (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def supportMonomialMatrixMatrix_3 {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, BinaryForms.rowPolynomial (existsIsUnitFactorial v) 0 ^ (2 * R v)

theorem numberFieldLeSum {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((supportMonomialMatrixMatrix_3 existsIsUnitFactorial R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [numberFieldEqZero]
  have := numberFieldLeSum_3 (fun v => existsIsUnitFactorial v 0 0) (fun v => existsIsUnitFactorial v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [supportMonomialMatrixMatrix_3, BinaryForms.rowPolynomial] using this

theorem numberFieldLeSum_2 {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_3 existsIsUnitFactorial R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [BinaryForms.polyMulMatrix, coeff_mul_X_pow']
  split_ifs
  · exact numberFieldLeSum existsIsUnitFactorial R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [numberFieldEqZero] using this

end CoeffMulXZeroCoeffMulXTheory_2

namespace CoeffMulXZeroCoeffMulXTheory_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem unfoldSupportMonomial {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) : h.W.IsStepGenerated (E.sections e) := by
  unfold BinaryForms.Data.sections
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

theorem unfoldSupportMonomial_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e e' : ℕ) : h.W.IsStepGenerated (E.generatedSections e e') := by
  unfold BinaryForms.Data.generatedSections
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (SubmoduleSystem.GeneratedBy.bot _) (fun _ h1 _ h2 => SubmoduleSystem.GeneratedBy.sup h1 h2) ?_
  intro i _
  exact SubmoduleSystem.GeneratedBy.map _ (unfoldSupportMonomial h E e)

theorem supportMonomialEqToF {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e e' : ℕ) :
    BinaryForms.polyMulMatrix E.vanishingPoly e e' = toF (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_3 E.existsIsUnitFactorial E.R) e e') := by
  show _ = (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_3 E.existsIsUnitFactorial E.R) e e').map (algebraMap (𝓞 L) L)
  rw [BinaryForms.matrixIdentity_66]
  congr 1
  simp only [BinaryForms.Data.vanishingPoly, supportMonomialMatrixMatrix_3, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [BinaryForms.rowPolynomial, toF, Matrix.map_apply]

end CoeffMulXZeroCoeffMulXTheory_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

open CoeffMulXZeroCoeffMulXTheory_2 in
theorem eLeAdd : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.sumR →
    -h.onePoint (E.saturatedHullFamily e e) ≤ -h.onePoint (E.generatedSections e (e + 2 * E.sumR)) + heightLog h c E 1 := by
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hreg⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  have hLeadingCoeffNeMapZero : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  have hOneLeLogDiscr : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 he2Impl
  have hF : E.saturatedHullFamily e e =
      (E.generatedSections e (e + 2 * E.sumR)).comap (toF (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_3 E.existsIsUnitFactorial E.R) e (e + 2 * E.sumR))) := by
    rw [← supportMonomialEqToF h E]
    simp only [BinaryForms.Data.saturatedHullFamily, min_eq_left (by omega : e ≤ 2 * E.sumR + 1)]
  have expInProof_149 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hSumIdentity_11 : E.sumR = ∑ v, E.R v := rfl
  have logMax_18 : ∀ i j, NumberField.house
      (((BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_3 E.existsIsUnitFactorial E.R) e (e + 2 * E.sumR)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.sumR) := by
    intro i j
    have := numberFieldLeSum_2 E.existsIsUnitFactorial E.R expInProof_149 (fun v a b => E.bound v a b) e _ i j
    rwa [← hSumIdentity_11] at this
  have hRangeEqOneLePow : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.sumR) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ algebraMapInProof * (2 * (E.H : ℝ)) ^ (2 * E.sumR) := by nlinarith
  have key := h.toExt.submoduleBound_9 (E.generatedSections e (e + 2 * E.sumR)) (unfoldSupportMonomial_2 h E e _)
    (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_3 E.existsIsUnitFactorial E.R) e (e + 2 * E.sumR)) hN (hreg _ _ logMax_18)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.sumR : ℝ)) * Real.log (algebraMapInProof * (2 * (E.H : ℝ)) ^ (2 * E.sumR)) +
      3 * lamBinEntropy (e + 2 * (e + 2 * E.sumR)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.sumR : ℝ))) * Real.log (Fintype.card h.D) ≤
      heightLog h (4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have hC0Impl : 0 ≤ 4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : 1 ≤ E.sumR)
    have hE1Bound : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have hExpEqBy : (e : ℝ) ≤ 2 * E.sumR := by exact_mod_cast he2Impl
    set x : ℝ := (E.sumR : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have hMulIdentity_213 : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have hLogEqLeTrans : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) hMulIdentity_213
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have hLogEqLogNonneg_54 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hLogEqLogNonneg_35 : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have hLogBound_38 : Real.log (algebraMapInProof * (2 * (E.H : ℝ)) ^ (2 * E.sumR)) =
        Real.log algebraMapInProof + 2 * (E.sumR : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.sumR) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.sumR) ≤ 10 * x := by linarith
    have hmgImpl : lamBinEntropy (e + 2 * (e + 2 * E.sumR)) ≤ 10 * x * (5 * ℓ) := by
      unfold lamBinEntropy
      push_cast
      have differentiableOnEqExp : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.sumR))) ≤ 5 * ℓ := by
        have hMulEqLog_5 : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [hMulEqLog_5]
        apply Real.log_le_log (by linarith)
        have hLogIdentity_13 : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) hMulIdentity_213 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right hLogIdentity_13 (by linarith)
        nlinarith
      have hLogNonneg : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.sumR))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 differentiableOnEqExp hLogNonneg (by linarith)
    have hPowIdentity_301 : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left hPowIdentity_301 (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have hdimLe : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.sumR : ℝ) ≤ 4 * x := by linarith
    have hA0Impl : 0 ≤ (e : ℝ) + 2 * (E.sumR : ℝ) := by linarith
    have hLogEqBy_178 : ((e : ℝ) + 2 * (E.sumR : ℝ)) * Real.log algebraMapInProof ≤ 4 * Real.log algebraMapInProof * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA hLeadingCoeffNeMapZero
      have := mul_le_mul_of_nonneg_left hP1 hLeadingCoeffNeMapZero
      linarith
    have hLogEqBy_175 : ((e : ℝ) + 2 * (E.sumR : ℝ)) * (2 * (E.sumR : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.sumR : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) hLogEqLogNonneg_35 hLogEqLogNonneg_54 (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) hLogEqLogNonneg_54) (by linarith)
      linarith
    have t3Impl : 3 * lamBinEntropy (e + 2 * (e + 2 * E.sumR)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have univPiFinset : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.sumR : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 hOneLeLogDiscr
      have := mul_le_mul_of_nonneg_left hP1 hOneLeLogDiscr
      linarith
    have hS := heightNonneg_2 h E
    have hSumMemPowerset : heightLog h (4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.heightImpl (E.z v)) +
          (4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [heightLog, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log algebraMapInProof + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.heightImpl (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [hLogBound_38, mul_add, hSumMemPowerset]
    linarith
  linarith

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
