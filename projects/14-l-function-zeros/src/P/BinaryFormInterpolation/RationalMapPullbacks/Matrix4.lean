module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.SubstInverseOneTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
open ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory (val rangeIdentity_11 algebraMapInProof_2 matrixMatrixEqPow matrixMatrixIdentity_2 matrixMatrixIdentity natDegreeLeN)

section Subst

variable {A : Type} [CommRing A]

theorem sumEqProd_16 {ι : Type} (s : Finset ι) (p : A × A) (f : ι → A[X]) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    val p (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, val p (n i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rangeIdentity_11]
  | @insert a s ha ih =>
    have hrestImpl : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      algebraMapInProof_2 p (hf a (Finset.mem_insert_self a s)) hrestImpl,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem coeffEqSub_2 {e : ℕ} (he : 0 < e) (F : A[X]) (a c : A[X]) :
    ∑ j : Fin e, C (F.coeff j) * (a ^ (j : ℕ) * c ^ (e - 1 - j)) = val (a, c) (e - 1) (F.map C) := by
  rw [rangeIdentity_11]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem supportMonomialIdentity_29 (γ g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val (BinaryForms.rowPolynomial γ 0, BinaryForms.rowPolynomial γ 1) n ((BinaryForms.rowPolynomial g i ^ n).map C) = BinaryForms.rowPolynomial (g * γ) i ^ n := by
  rw [Polynomial.map_pow, matrixMatrixIdentity, matrixMatrixEqPow, matrixMatrixIdentity_2]
  simp [Matrix.map_apply]

end Subst

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

def submoduleMatrixProjectiveVarieties (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (v : Fin k) : (𝓞 L)[X] :=
  ∏ w ∈ Finset.univ.erase v, BinaryForms.rowPolynomial (E.existsIsUnitFactorial w * (E.existsIsUnitFactorial v)⁻¹) 0 ^ (2 * b)

def matrixInProof_450 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  Matrix.of fun p p' => if p.1 = p'.1 then BinaryForms.polyMulMatrix (submoduleMatrixProjectiveVarieties E b p.1) (2 * b) (2 * b) p.2 p'.2 else 0

theorem mulEqOne_107 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : E.existsIsUnitFactorial v * (E.existsIsUnitFactorial v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [E.one v]; exact isUnit_one)

theorem mulEqMatrix_2 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : trdegEqCardinal E b * isPullbackSpec E b = matrixInProof_450 E b := by
  refine Matrix.ext fun p p' => ?_
  obtain ⟨v, i⟩ := p
  obtain ⟨v', i'⟩ := p'
  have hb : 0 < b := by have := i.2; omega
  have hk : 0 < k := Fin.pos v
  have he : 0 < evalIdentity k b := by unfold evalIdentity; positivity
  have hsum : (trdegEqCardinal E b * isPullbackSpec E b) (v, i) (v', i') =
      (∑ j : Fin (evalIdentity k b), C ((normLeN E v' ^ (i' : ℕ) * supportMonomialMatrixMatrix E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', normLeN E w ^ (2 * b)).coeff j) *
        (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v)⁻¹ 0 ^ (j : ℕ) * BinaryForms.rowPolynomial (E.existsIsUnitFactorial v)⁻¹ 1 ^ (evalIdentity k b - 1 - j))).coeff i := by
    simp only [Matrix.mul_apply, trdegEqCardinal, isPullbackSpec, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdegImpl : evalIdentity k b - 1 = ((i' : ℕ) + (2 * b - 1 - i')) + ∑ w ∈ Finset.univ.erase v', 2 * b := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    unfold evalIdentity
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi := i'.2
    have h2 : 2 * (k' + 1) * b = (k' + 1 - 1) * (2 * b) + 2 * b := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h2]
    generalize (k' + 1 - 1) * (2 * b) = M
    omega
  have hmapImpl : (normLeN E v' ^ (i' : ℕ) * supportMonomialMatrixMatrix E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', normLeN E w ^ (2 * b)).map C =
      ((BinaryForms.rowPolynomial (E.existsIsUnitFactorial v') 0 ^ (i' : ℕ)).map C * (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v') 1 ^ (2 * b - 1 - i')).map C) *
        ∏ w ∈ Finset.univ.erase v', (BinaryForms.rowPolynomial (E.existsIsUnitFactorial w) 0 ^ (2 * b)).map C := by
    simp only [normLeN, supportMonomialMatrixMatrix, Polynomial.map_mul, Polynomial.map_prod]
  have hd1Impl : ((BinaryForms.rowPolynomial (E.existsIsUnitFactorial v') 0 ^ (i' : ℕ)).map C).natDegree ≤ i' :=
    Polynomial.natDegree_map_le.trans (natDegreeLeN _ _ _)
  have hd2Impl : ((BinaryForms.rowPolynomial (E.existsIsUnitFactorial v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ 2 * b - 1 - i' :=
    Polynomial.natDegree_map_le.trans (natDegreeLeN _ _ _)
  have hD3EqAdd : ∀ w ∈ Finset.univ.erase v', ((BinaryForms.rowPolynomial (E.existsIsUnitFactorial w) 0 ^ (2 * b)).map C).natDegree ≤ 2 * b :=
    fun w _ => Polynomial.natDegree_map_le.trans (natDegreeLeN _ _ _)
  have hPowEqDivLeDivOfNonnegLeft : ((BinaryForms.rowPolynomial (E.existsIsUnitFactorial v') 0 ^ (i' : ℕ)).map C *
      (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ (i' : ℕ) + (2 * b - 1 - i') :=
    Polynomial.natDegree_mul_le.trans (add_le_add hd1Impl hd2Impl)
  have distInProof_14 : (∏ w ∈ Finset.univ.erase v', (BinaryForms.rowPolynomial (E.existsIsUnitFactorial w) 0 ^ (2 * b)).map C).natDegree ≤
      ∑ w ∈ Finset.univ.erase v', 2 * b :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum hD3EqAdd)
  have hvalImpl := coeffEqSub_2 he (normLeN E v' ^ (i' : ℕ) * supportMonomialMatrixMatrix E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', normLeN E w ^ (2 * b)) (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v)⁻¹ 0) (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v)⁻¹ 1)
  have hval2 : val (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v)⁻¹ 0, BinaryForms.rowPolynomial (E.existsIsUnitFactorial v)⁻¹ 1) (evalIdentity k b - 1)
      ((normLeN E v' ^ (i' : ℕ) * supportMonomialMatrixMatrix E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', normLeN E w ^ (2 * b)).map C) =
      BinaryForms.rowPolynomial (E.existsIsUnitFactorial v' * (E.existsIsUnitFactorial v)⁻¹) 0 ^ (i' : ℕ) * BinaryForms.rowPolynomial (E.existsIsUnitFactorial v' * (E.existsIsUnitFactorial v)⁻¹) 1 ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', BinaryForms.rowPolynomial (E.existsIsUnitFactorial w * (E.existsIsUnitFactorial v)⁻¹) 0 ^ (2 * b) := by
    rw [hmapImpl, hdegImpl, algebraMapInProof_2 _ hPowEqDivLeDivOfNonnegLeft distInProof_14, algebraMapInProof_2 _ hd1Impl hd2Impl, sumEqProd_16 _ _ _ _ hD3EqAdd]
    simp only [supportMonomialIdentity_29]
  rw [hsum, hvalImpl, hval2]
  have hX : BinaryForms.rowPolynomial (E.existsIsUnitFactorial v * (E.existsIsUnitFactorial v)⁻¹) 0 = X := by
    rw [mulEqOne_107]; simp [BinaryForms.rowPolynomial]
  by_cases hvImpl : v = v'
  · subst hvImpl
    have h1 : BinaryForms.rowPolynomial (E.existsIsUnitFactorial v * (E.existsIsUnitFactorial v)⁻¹) 1 = 1 := by
      rw [mulEqOne_107]; simp [BinaryForms.rowPolynomial]
    rw [hX, h1, one_pow, mul_one]
    simp only [matrixInProof_450, Matrix.of_apply, if_true, BinaryForms.polyMulMatrix, submoduleMatrixProjectiveVarieties]
    rw [mul_comm]
  · have hmem : v ∈ Finset.univ.erase v' := Finset.mem_erase.mpr ⟨hvImpl, Finset.mem_univ _⟩
    have hdvd : (X : (𝓞 L)[X]) ^ (2 * b) ∣ ∏ w ∈ Finset.univ.erase v',
        BinaryForms.rowPolynomial (E.existsIsUnitFactorial w * (E.existsIsUnitFactorial v)⁻¹) 0 ^ (2 * b) := by
      have := Finset.dvd_prod_of_mem (fun w => BinaryForms.rowPolynomial (E.existsIsUnitFactorial w * (E.existsIsUnitFactorial v)⁻¹) 0 ^ (2 * b)) hmem
      simpa only [hX] using this
    have h0 := Polynomial.X_pow_dvd_iff.mp (Dvd.dvd.mul_left hdvd
      (BinaryForms.rowPolynomial (E.existsIsUnitFactorial v' * (E.existsIsUnitFactorial v)⁻¹) 0 ^ (i' : ℕ) * BinaryForms.rowPolynomial (E.existsIsUnitFactorial v' * (E.existsIsUnitFactorial v)⁻¹) 1 ^ (2 * b - 1 - i')))
      i i.2
    rw [h0]
    simp [matrixInProof_450, hvImpl]

theorem mulIdentity_1418 (E : h.SupportMonomialDataMatrixExtData k) (v w : Fin k) :
    (E.existsIsUnitFactorial w * (E.existsIsUnitFactorial v)⁻¹) 0 1 = E.existsIsUnitFactorial w 0 1 * E.existsIsUnitFactorial v 0 0 - E.existsIsUnitFactorial w 0 0 * E.existsIsUnitFactorial v 0 1 := by
  rw [Matrix.inv_def, E.one v, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp
  ring

theorem coeffNeZero_11 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (v : Fin k) : (submoduleMatrixProjectiveVarieties E b v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, submoduleMatrixProjectiveVarieties, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow]
  refine pow_ne_zero _ ?_
  have hw' : w ≠ v := Finset.ne_of_mem_erase hw
  have hc : ∀ u i j, E.g u i j = ((E.existsIsUnitFactorial u i j : 𝓞 L) : L) := fun u i j => by rw [E.cast u]; rfl
  simp only [BinaryForms.rowPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  rw [mulIdentity_1418]
  intro h0
  apply E.pairwise_point_ne hw'
  rw [hc, hc, hc, hc]
  exact_mod_cast (show E.existsIsUnitFactorial w 0 0 * E.existsIsUnitFactorial v 0 1 = E.existsIsUnitFactorial w 0 1 * E.existsIsUnitFactorial v 0 0 by linear_combination -h0)

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.SubstInverseOneTheory
