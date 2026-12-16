import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def infinitePlaceInProof_38 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def infinitePlaceInProof_34 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def toAffinePoint_6 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def matrixInfinitePlace (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - toAffinePoint_6 K u) *
      Matrix.replicateRow Unit (fun u ↦ toAffinePoint_6 K u + infinitePlaceInProof_34 K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -toAffinePoint_6 K u) * Matrix.replicateRow Unit (infinitePlaceInProof_34 K)) *
      Matrix.diagonal (infinitePlaceInProof_38 K))

private theorem matrixEqAdd_33 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem infinitePlaceIdentity_28 (x : InfinitePlace K → ℝ) :
    infinitePlaceInProof_34 K ⬝ᵥ (fun u ↦ infinitePlaceInProof_38 K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [infinitePlaceInProof_34, infinitePlaceInProof_38, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem infinitePlaceEqZero_13 : infinitePlaceInProof_34 K ⬝ᵥ toAffinePoint_6 K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [infinitePlaceInProof_34, toAffinePoint_6, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem dotProductSumEqAddSumSubtypeNeEq (y : InfinitePlace K → ℝ) : toAffinePoint_6 K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [toAffinePoint_6, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem addIdentity_1271 (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (matrixInfinitePlace K *ᵥ x) v = x w₀ + infinitePlaceMult_6 (fun w ↦ x w.1) v := by
  have torsionPoints : Matrix.diagonal (infinitePlaceInProof_38 K) *ᵥ x = fun u ↦ infinitePlaceInProof_38 K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [matrixInfinitePlace, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, torsionPoints,
    matrixEqAdd_33, matrixEqAdd_33]
  have hb : (fun i ↦ infinitePlaceInProof_38 K i * x i + -toAffinePoint_6 K i * (infinitePlaceInProof_34 K ⬝ᵥ fun u ↦ infinitePlaceInProof_38 K u * x u)) =
      (fun u ↦ infinitePlaceInProof_38 K u * x u) + (-(infinitePlaceInProof_34 K ⬝ᵥ fun u ↦ infinitePlaceInProof_38 K u * x u)) • toAffinePoint_6 K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ toAffinePoint_6 K u + infinitePlaceInProof_34 K u) = toAffinePoint_6 K + infinitePlaceInProof_34 K := rfl
  rw [hb, hd, add_dotProduct, dotProductSumEqAddSumSubtypeNeEq, dotProduct_add, dotProduct_smul, infinitePlaceEqZero_13, infinitePlaceIdentity_28 x]
  by_cases hvImpl : v = w₀
  · subst hvImpl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toAffinePoint_6, infinitePlaceInProof_38, infinitePlaceMult_6, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toAffinePoint_6, infinitePlaceInProof_38, infinitePlaceMult_6, hvImpl, ↓reduceIte,
      ↓reduceDIte]
    ring


private theorem detEqFinrank : (matrixInfinitePlace K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ toAffinePoint_6 K u + infinitePlaceInProof_34 K u) ⬝ᵥ (fun u ↦ 1 - toAffinePoint_6 K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [toAffinePoint_6, infinitePlaceInProof_34, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : infinitePlaceInProof_34 K ⬝ᵥ (fun u ↦ -toAffinePoint_6 K u) = 0 := by
    rw [show (fun u ↦ -toAffinePoint_6 K u) = -toAffinePoint_6 K from rfl, dotProduct_neg, infinitePlaceEqZero_13, neg_zero]
  have h3 : ∏ v, infinitePlaceInProof_38 K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, infinitePlaceInProof_38 K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [infinitePlaceInProof_38, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [infinitePlaceInProof_38, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [matrixInfinitePlace, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem detPos_6 : 0 < (matrixInfinitePlace K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [detEqFinrank]
  positivity

private noncomputable def logSpaceInfinitePlace (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem measurePreservingVolume : MeasurePreserving (logSpaceInfinitePlace K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem logSpaceEq (p : ℝ × logSpace K) : logSpaceInfinitePlace K p w₀ = p.1 := by
  simp [logSpaceInfinitePlace]
  rfl

private theorem infinitePlaceIdentity_19 (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ logSpaceInfinitePlace K p w.1) = p.2 := by
  funext w
  simp [logSpaceInfinitePlace, w.2]
  rfl

private noncomputable def infinitePlaceInProof_40 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (matrixInfinitePlace K)

private theorem linearMapNeZero_3 : LinearMap.det (infinitePlaceInProof_40 K) ≠ 0 := by
  rw [infinitePlaceInProof_40, LinearMap.det_toLin']
  exact detPos_6.ne'

private noncomputable def infinitePlaceInProof_30 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((infinitePlaceInProof_40 K).equivOfDetNeZero linearMapNeZero_3).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem infinitePlaceIdentity_20 (x : InfinitePlace K → ℝ) : infinitePlaceInProof_30 K x = matrixInfinitePlace K *ᵥ x := rfl

private theorem pIdentity_15 (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v) = infinitePlaceInProof_30 K (logSpaceInfinitePlace K p) := by
  funext v
  rw [infinitePlaceIdentity_20, addIdentity_1271, logSpaceEq, infinitePlaceIdentity_19]

private theorem measureEqENNReal_3 : Measure.map (infinitePlaceInProof_30 K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (linearMapNeZero_3 (K := K))
  have hpos := detPos_6 (K := K)
  rw [show ⇑(infinitePlaceInProof_30 K) = ⇑(infinitePlaceInProof_40 K) from rfl, this, infinitePlaceInProof_40, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), detEqFinrank, inv_div]

theorem logSpaceEqNrComplexPlaces (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v)) =
      fun p ↦ h (infinitePlaceInProof_30 K (logSpaceInfinitePlace K p)) := funext fun p ↦ by rw [pIdentity_15]
  rw [hf, measurePreservingVolume.integral_comp' (fun x ↦ h (infinitePlaceInProof_30 K x)),
    ← integral_map_equiv (infinitePlaceInProof_30 K) h, measureEqENNReal_3, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem integrableIff_2 (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v)) =
      (h ∘ infinitePlaceInProof_30 K) ∘ logSpaceInfinitePlace K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, pIdentity_15]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, measurePreservingVolume.integrable_comp_emb (logSpaceInfinitePlace K).measurableEmbedding,
    ← integrable_map_equiv (infinitePlaceInProof_30 K) h, measureEqENNReal_3, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

theorem logSpaceEqENNReal (h : (InfinitePlace K → ℝ) → ENNReal) (hh : Measurable h) :
    ∫⁻ p : ℝ × logSpace K, h (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) * ∫⁻ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v)) =
      fun p ↦ h (infinitePlaceInProof_30 K (logSpaceInfinitePlace K p)) := funext fun p ↦ by rw [pIdentity_15]
  rw [hf, measurePreservingVolume.lintegral_comp_emb (logSpaceInfinitePlace K).measurableEmbedding
      (fun x ↦ h (infinitePlaceInProof_30 K x)),
    ← lintegral_map_equiv h (infinitePlaceInProof_30 K), measureEqENNReal_3, lintegral_smul_measure, smul_eq_mul]

end LSeriesContinuation

end DeductionImpl
