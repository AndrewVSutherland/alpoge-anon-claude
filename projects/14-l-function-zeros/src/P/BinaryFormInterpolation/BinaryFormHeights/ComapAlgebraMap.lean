module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.RationalMapPullbacks.Matrix4
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow2

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction

namespace SumAntidiagonalEqSumRangeSuccMulEqTheory

variable {L : Type} [Field L] [NumberField L]

theorem numberFieldIdentity_2 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem numberFieldEqOne_2 : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def CoeffSubmoduleDepCondition (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem polynomialCoeffOne : CoeffSubmoduleDepCondition (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [numberFieldEqOne_2]
  · simp [NumberField.house]

theorem leTransNumberField {c H : ℝ} {F : (𝓞 L)[X]} (hF : CoeffSubmoduleDepCondition c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    CoeffSubmoduleDepCondition (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem supportMonomialMatrixMatrix_5 {c H : ℝ} {F : (𝓞 L)[X]} (hF : CoeffSubmoduleDepCondition c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    CoeffSubmoduleDepCondition ((2 * H) ^ n * c) (BinaryForms.rowPolynomial g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := leTransNumberField ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : BinaryForms.rowPolynomial g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (BinaryForms.rowPolynomial g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end SumAntidiagonalEqSumRangeSuccMulEqTheory

namespace SumAntidiagonalEqSumRangeSuccMulEqTheory

theorem polynomialEqCoeff_3 {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem supportMonomialIdentity_9 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    BinaryForms.polyMulMatrix Q n n * BinaryForms.polyMulMatrix R n n = BinaryForms.polyMulMatrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, BinaryForms.polyMulMatrix]
  rw [polynomialEqCoeff_3 Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem supportMonomialEqOne_2 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], BinaryForms.polyMulMatrix Q n n * BinaryForms.polyMulMatrix R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [supportMonomialIdentity_9]
  have hQc : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [BinaryForms.polyMulMatrix, Matrix.one_apply]
  rw [hQc, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def detEqFromCols (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem fromBlocksIdentity_2 (f g : Fin k → Matrix (Fin m) (Fin m) L) : detEqFromCols f * detEqFromCols g = detEqFromCols fun v => f v * g v := by
  ext p p'
  simp only [detEqFromCols, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem matrixInProof_278 : detEqFromCols (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [detEqFromCols, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end SumAntidiagonalEqSumRangeSuccMulEqTheory

namespace SumAntidiagonalEqSumRangeSuccMulEqTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem adjugateIdentity_16 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : (E.existsIsUnitFactorial v)⁻¹ = (E.existsIsUnitFactorial v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem numberFieldBound_2 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.existsIsUnitFactorial v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem numberFieldBound_8 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.existsIsUnitFactorial v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [adjugateIdentity_16, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [numberFieldIdentity_2, numberFieldBound_2]

theorem cardMemPow_2 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (s : Finset (Fin k)) :
    CoeffSubmoduleDepCondition ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, normLeN E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using polynomialCoeffOne (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := supportMonomialMatrixMatrix_5 ih (g := E.existsIsUnitFactorial a) (i := 0) (fun j => numberFieldBound_2 E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem mulBoundInProof_281 (E : h.SupportMonomialDataMatrixExtData k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem numberFieldLeEvalIdentity_5 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (evalIdentity k b)) :
    NumberField.house (algebraMap (𝓞 L) L (trdegEqCardinal E b p j)) ≤ (2 * (E.H : ℝ)) ^ evalIdentity k b := by
  have h1 := supportMonomialMatrixMatrix_5 (polynomialCoeffOne (L := L)) (g := (E.existsIsUnitFactorial p.1)⁻¹) (i := 1)
    (fun j => numberFieldBound_8 E p.1 1 j) (evalIdentity k b - 1 - j)
  have h2 := supportMonomialMatrixMatrix_5 h1 (g := (E.existsIsUnitFactorial p.1)⁻¹) (i := 0) (fun j => numberFieldBound_8 E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (mulBoundInProof_281 E) ?_)
  have := j.2; omega

theorem numberFieldLeEvalIdentity_4 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (r : Fin (evalIdentity k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (isPullbackSpec E b r p)) ≤ (2 * (E.H : ℝ)) ^ evalIdentity k b := by
  have h0 := cardMemPow_2 E b (Finset.univ.erase p.1)
  have h1 := supportMonomialMatrixMatrix_5 h0 (g := E.existsIsUnitFactorial p.1) (i := 1) (fun j => numberFieldBound_2 E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := supportMonomialMatrixMatrix_5 h1 (g := E.existsIsUnitFactorial p.1) (i := 0) (fun j => numberFieldBound_2 E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (mulBoundInProof_281 E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold evalIdentity; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem algebraMapEqSupportMonomial (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) :
    (SubstInverseOneTheory.matrixInProof_450 E b).map (algebraMap (𝓞 L) L) =
      detEqFromCols fun v => BinaryForms.polyMulMatrix ((SubstInverseOneTheory.submoduleMatrixProjectiveVarieties E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [SubstInverseOneTheory.matrixInProof_450, detEqFromCols, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [BinaryForms.polyMulMatrix, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem toFEqSupportMonomial_3 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) :
    (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) =
      detEqFromCols fun v => BinaryForms.polyMulMatrix ((SubstInverseOneTheory.submoduleMatrixProjectiveVarieties E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, SubstInverseOneTheory.mulEqMatrix_2, algebraMapEqSupportMonomial]

theorem submoduleSystemBound_7 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    SubmoduleSystem.Sub.map (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) (subInProof_38 h z b) ≤ subInProof_38 h z b := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
  unfold subInProof_38 at hx ⊢
  rw [BinaryForms.iffEquivIdentity] at hx ⊢
  intro p
  rw [arithmeticActionEqSum]
  have e : (fun _ : Unit => ∑ p', (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact SubmoduleSystem.Sub.iffIffConst.mp hle (hx p')
  · have h0 : (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [detEqFromCols, Matrix.of_apply, BinaryForms.polyMulMatrix]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def comapAlgebraMap_2 (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (evalIdentity k b) :=
  finProdFinEquiv.trans (finCongr (by unfold evalIdentity; ring))

theorem submoduleSystemEqOne (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, SubmoduleSystem.Sub.map D (subInProof_38 h z b) ≤ subInProof_38 h z b) ∧
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) * D * (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) = 1 := by
  choose R hR using fun v => supportMonomialEqOne_2 ((SubstInverseOneTheory.submoduleMatrixProjectiveVarieties E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (SubstInverseOneTheory.coeffNeZero_11 E b v))
    (2 * b)
  refine ⟨detEqFromCols fun v => BinaryForms.polyMulMatrix (R v) (2 * b) (2 * b), fun z => submoduleSystemBound_7 z b R, ?_⟩
  have h1 : (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      ((toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) *
        detEqFromCols fun v => BinaryForms.polyMulMatrix (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, toFEqSupportMonomial_3, fromBlocksIdentity_2]
    simp only [hR]
    exact matrixInProof_278
  exact (Matrix.mul_eq_one_comm_of_equiv (comapAlgebraMap_2 k b)).mp h1

theorem algebraMapIdentity_484 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem arithmeticActionIdentity_151 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (x : Fin (evalIdentity k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < evalIdentity k b) :
    arithmeticAction _ (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) x p = arithmeticAction _ (BinaryForms.symPowMatrix (E.g p.1)⁻¹ (evalIdentity k b)) x ⟨p.2, hp⟩ := by
  rw [arithmeticActionEqSum, arithmeticActionEqSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, algebraMapIdentity_484 _ (E.one p.1), ← BinaryForms.ValInjValAddNatTheory.matrixIdentity_35]
  rfl

end SumAntidiagonalEqSumRangeSuccMulEqTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)
variable {k : ℕ}

theorem numberFieldLeEvalIdentity_2 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (evalIdentity k b)) :
    NumberField.house ((trdegEqCardinal E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ evalIdentity k b := by
  simpa using SumAntidiagonalEqSumRangeSuccMulEqTheory.numberFieldLeEvalIdentity_5 E b p j

theorem numberFieldLeEvalIdentity_3 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (r : Fin (evalIdentity k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((isPullbackSpec E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ evalIdentity k b := by
  simpa using SumAntidiagonalEqSumRangeSuccMulEqTheory.numberFieldLeEvalIdentity_4 E b r p

theorem injectiveToF (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Function.Injective (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L).mulVec := by
  obtain ⟨D, -, hToF_4⟩ := SumAntidiagonalEqSumRangeSuccMulEqTheory.submoduleSystemEqOne E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, hToF_4] using this

theorem gamEqSubmoduleSystem (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (b : ℕ) :
    gam h E z b = SubmoduleSystem.Sub.map (toF (isPullbackSpec E b)) (subInProof_38 h z b) := by
  obtain ⟨D, hD, hToF_4⟩ := SumAntidiagonalEqSumRangeSuccMulEqTheory.submoduleSystemEqOne E b
  apply le_antisymm
  · calc gam h E z b = SubmoduleSystem.Sub.map ((toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) * D * (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L)) (gam h E z b) := by
          rw [hToF_4, SubmoduleSystem.Sub.matrixEqS]
      _ = SubmoduleSystem.Sub.map (toF (isPullbackSpec E b)) (SubmoduleSystem.Sub.map D (SubmoduleSystem.Sub.map (toF (trdegEqCardinal E b)) (gam h E z b))) := by
          simp only [SubmoduleSystem.Sub.hIdentity, Matrix.mul_assoc]
      _ ≤ SubmoduleSystem.Sub.map (toF (isPullbackSpec E b)) (SubmoduleSystem.Sub.map D (subInProof_38 h z b)) :=
          SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleIff.mpr le_rfl))
      _ ≤ SubmoduleSystem.Sub.map (toF (isPullbackSpec E b)) (subInProof_38 h z b) := SubmoduleSystem.Sub.monoIdentity _ (hD z)
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff]
    unfold gam
    rw [SubmoduleSystem.Sub.comapEqV, ← SubmoduleSystem.Sub.comapSubmoduleIff, SumAntidiagonalEqSumRangeSuccMulEqTheory.toFEqSupportMonomial_3]
    exact SumAntidiagonalEqSumRangeSuccMulEqTheory.submoduleSystemBound_7 z b _

theorem gamEqEvalIdentity (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) b) :
    gam h E z b = ⨅ v, subInProof_90 E z v b (evalIdentity k b) := by
  have hnd : ∀ v, subInProof_90 E z v b (evalIdentity k b) = SubmoduleSystem.Sub.comap (BinaryForms.symPowMatrix (E.g v)⁻¹ (evalIdentity k b))
      (BinaryForms.piSubspace fun i : Fin (evalIdentity k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold subInProof_90
    rw [BinaryForms.SubSatTheory.matrixEqComapSubmodule (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (evalIdentity k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    unfold gam subInProof_38 at hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, BinaryForms.iffEquivIdentity] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [SumAntidiagonalEqSumRangeSuccMulEqTheory.arithmeticActionIdentity_151 E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), SubmoduleSystem.Sub.subEqTop_6]
      exact Submodule.mem_top
  · rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    have hvImpl : ∀ v, x ∈ (subInProof_90 E z v b (evalIdentity k b)).1 := fun v => SubmoduleSystem.Sub.iffIffConst.mp (iInf_le _ v) hx
    unfold gam subInProof_38
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, BinaryForms.iffEquivIdentity]
    intro p
    have hp : (p.2 : ℕ) < evalIdentity k b := by
      have := p.2.2; have := p.1.2; unfold evalIdentity; nlinarith
    have h3 := hvImpl p.1
    rw [hnd, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, BinaryForms.iffEquivIdentity] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [SumAntidiagonalEqSumRangeSuccMulEqTheory.arithmeticActionIdentity_151 E b x p hp]
    simpa using h4

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
