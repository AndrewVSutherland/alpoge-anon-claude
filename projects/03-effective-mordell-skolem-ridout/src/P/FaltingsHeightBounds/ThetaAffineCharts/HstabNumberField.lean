module
public import P.FaltingsHeightBounds.ThetaAffineCharts.AddSubgroupCondition
public import P.PointedCurveHeights.RootDifferenceHeights.HmUnderHspanUnder

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module

private lemma logBound_365 (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : NumberFieldIsGaloisCondition_29 := mapDvdIdeal_2 (algebraMapFinrank
    (hspanUnder subgroupSubgroup differentIdealDifferentIdealNeBot
      algebraMapUnder hmUnder))
  have hWNeMemFilter : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have hWNotMemFilter : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw hNeInProof hnot =>
    hS w hw hNeInProof (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, hNeInProof⟩))
  have key := h F L (S.filter (· ≠ ⊥)) hWNeMemFilter hWNotMemFilter
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have htower :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have hHcoordEachIdentity : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have toConeInProof : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have hNumberFieldIdentity_2 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, htower]
    push_cast
    ring
  have hLogIdentity_11 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [hNumberFieldIdentity_2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogLeAdd_2 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [toConeInProof] at key
  push_cast at key
  rw [hLogIdentity_11, toConeInProof]
  push_cast
  have hDerivativeEqNatDegreeDerivative : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hHcoordEachIdentity
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have hexpImpl : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [hexpImpl]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left hLogLeAdd_2 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem hstabNumberField : ThetaEmbeddingBounds.LogFactorialCondition_4 := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + ThetaEmbeddingBounds.logFactorial_5 D
  rw [ThetaEmbeddingBounds.logFactorial_5]
  obtain ⟨L', hCardinalIdentity_2, _, coeffInProof_54, hstab, hfix⟩ := intermediateFieldAlgebraicClosure_4 K L hKL
  have : NumberField L' := { }
  have hLogEqBy_97 : K ≤ L' := hKL.trans hCardinalIdentity_2
  obtain ⟨T, hT, hFactorialIdentity_2⟩ := castNeZeroToFinset K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion hLogEqBy_97).toRingHom.toAlgebra
  have : IsGalois K L' := intermediateFieldInclusion_2 K L' hLogEqBy_97 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hCoefficientNormEqMulPos : 0 < finrank ℚ K := Module.finrank_pos
  have hFinrankEqBy_24 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ hCoefficientNormEqMulPos
    exact h1.trans (coeffInProof_54.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw hNeInProof hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, hNeInProof⟩
    have hvSImpl : v ∉ S := fun hvImpl => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ hvImpl, rfl⟩)
    have hvT : v ∉ T := fun hvImpl => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ hvImpl, rfl⟩)
    have rationalInProof_3 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => hvT (hT v h)
    exact intermediateFieldInclusion_3 K L' hLogEqBy_97 hstab v (hfix v (hS v hvSImpl rationalInProof_3))
  have key := logBound_365 D.factorial K L' hFinrankEqBy_24 ((S ∪ T).image (·.asIdeal)) hunr
  have hImageBound : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hMaxCard : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion hCardinalIdentity_2).toRingHom.toAlgebra
    exact htowerNumberField L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hCoefficientNormEqMulPos
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hImageBound.trans hMaxCard) (by positivity)
  have hAevalEqPow : logIdeal_6 K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [logIdeal_6]
    field_simp
    ring
  linarith

end Arithmetic.AbelianHeights
