module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives

section Val
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem pointEq {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [Arithmetic.V.PointImpl.val, hf]

theorem valueEqZero_148 {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [Arithmetic.V.PointImpl.val, hf]

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem addNePadicValRat {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [pointEq z (z.A.add_mem hf hg), pointEq z hf, pointEq z hg, ← map_add]; rfl

theorem algebraMapInProof_2 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [pointEq z (z.A.mul_mem hf hg), pointEq z hf, pointEq z hg, ← map_mul]; rfl

theorem mapNegNegMemEq {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [pointEq z (z.A.neg_mem hf), pointEq z hf, ← map_neg]; rfl

theorem valuationBound_11 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [pointEq z (z.A.sub_mem hf hg), pointEq z hf, pointEq z hg, ← map_sub]; rfl

theorem padicValIntIdentity (n : ℤ) : z.val (n : K) = n := by
  rw [pointEq z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem valuationEqUnder {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [pointEq z (z.A.pow_mem hf n), pointEq z hf, ← map_pow]; rfl

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      addNePadicValRat z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem prodIdentity_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuationEqOne]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      algebraMapInProof_2 z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem univMembership {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [pointEq z (univMembership z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, univMembership z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Arithmetic.V.PointImpl.val, dif_pos (hM i j)]; rfl

theorem eqOrNeInvZeroEq (hz : SubmonoidEtaleCoordinatesIsOpenData z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have rEqZero : f ≠ 0 := by rintro rfl; exact h0 (valueEqZero_2 z)
  rw [← algebraMapInProof_2 z hi hf, inv_mul_cancel₀ rEqZero, valuationEqOne]

theorem mvPolynomialIdentity_17 (hz : SubmonoidEtaleCoordinatesIsOpenData z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, hvImpl⟩ := eqOrNeInvZeroEq z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [algebraMapInProof_2 z hf hi, hvImpl]⟩

end Val
end Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
