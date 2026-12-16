import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix

variable {g : ℕ}

private lemma existsNumCastDef (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma castMatrixEqAdd (L : ℕ) (hL : 0 < L) (γ : submoduleAddSubmonoid g) (hγ : CoreCondition (4 * L ^ 2) γ.1 1)
    (y : nonUnitalSubalgebra g → ℤ) : ∃ k : nonUnitalSubalgebra g → ℤ,
      castMatrix ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have hPowIdentity_288 : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : matrixSymplecticGroup g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [castMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, hPowIdentity_288, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma intermediateFieldIdentity_68 (coreInProof_42 : IntermediateFieldInrSubmodule) (τ : Pt g) (L : ℕ) (hL : 0 < L) (γ : submoduleAddSubmonoid g)
    (hγ : CoreCondition (4 * L ^ 2) γ.1 1) (y : nonUnitalSubalgebra g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    intermediateFieldInProof_2 τ (castMatrix ℂ γ *ᵥ y) = intermediateFieldInProof_2 τ y ∧ inrSubmodule τ (castMatrix ℂ γ *ᵥ y) = inrSubmodule τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := castMatrixEqAdd L hL γ hγ z
  rw [hy', hk]
  exact coreInProof_42 g L τ z k hL

private def symplecticGroupMemIff (γ : submoduleAddSubmonoid g) : submoduleAddSubmonoid g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma isUnitDetEq_3 (Y : Pt g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma denIdentity_24 (γ : submoduleAddSubmonoid g) (τ : Pt g) : den (symplecticGroupMemIff γ).1 τ = -den γ.1 τ := by
  simp only [den, symplecticGroupMemIff]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma submoduleIdentity_214 (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) : submoduleInProof_13 (symplecticGroupMemIff γ) v = submoduleInProof_13 γ v := by
  have hnum : ((symplecticGroupMemIff γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((symplecticGroupMemIff γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [symplecticGroupMemIff]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [submoduleInProof_13, arithmeticActionImpl]
  rw [hnum, denIdentity_24, isUnitDetEq_3, neg_mul_neg]

theorem spanUnivDen : SpanBoundArithmeticActionCondition_2 := by
  intro coreInProof_43 coreInProof_12 coreInProof_42 coreInProof_46 coreInProof_62 g y₀ v1 hv1 intermediateFieldAdjoin_53
  obtain ⟨spanUniv_3, hysImpl⟩ := coreInProof_62 g v1 hv1 ⟨y₀, intermediateFieldAdjoin_53⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (spanUniv_3 a i).den with hnGe
  have hMulPosIdentity_14 : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (spanUniv_3 a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    existsNumCastDef _ _ hMulPosIdentity_14
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have hIsLocalizationIdentity_4 : ∀ a i, ∃ z : ℤ, ((spanUniv_3 a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    existsNumCastDef _ _ hMulPosIdentity_14 (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (spanUniv_3 a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (spanUniv_3 a i).den) (Finset.mem_univ a))) _)
  let W : submoduleInProof_9 g → Pt g := fun v => of fun j a => inrSubmodule (sym v) (fun i => (spanUniv_3 a i : ℂ)) j
  have core : ∀ γ : submoduleAddSubmonoid g, CoreCondition (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ submoduleInProof_11 g,
      polynomialMvPolynomial (sym v) y₀ • W (submoduleInProof_13 γ v) = polynomialMvPolynomial (sym (submoduleInProof_13 γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v hvImpl
    have h4 : CoreCondition 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := coreInProof_46 g γ h4 v hvImpl
    have hθ : polynomialMvPolynomial (sym v) y₀ = κ * polynomialMvPolynomial (sym (submoduleInProof_13 γ v)) y₀ := by
      rw [(coreInProof_43 g).1, (coreInProof_43 g).1, (hκ _).1, (intermediateFieldIdentity_68 coreInProof_42 _ L₀ hMulPosIdentity_14 γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (submoduleInProof_13 γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (spanUniv_3 a i : ℂ)).2 j
      rw [(intermediateFieldIdentity_68 coreInProof_42 _ L₀ hMulPosIdentity_14 γ hγ _ (hIsLocalizationIdentity_4 a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (coreInProof_12 g (spanUniv_3 j)).2 i, hysImpl, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v hvImpl => by rw [one_mul]; exact core γ hγ v hvImpl⟩
  · refine ⟨-1, by norm_num, fun v hvImpl => ?_⟩
    have hneg : CoreCondition (4 * L₀ ^ 2) (symplecticGroupMemIff γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [symplecticGroupMemIff, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (symplecticGroupMemIff γ) hneg v hvImpl
    rw [submoduleIdentity_214, denIdentity_24] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end SiegelModularVarieties.SequenceOfBlowupsCondition
