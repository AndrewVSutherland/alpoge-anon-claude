module
public import P.FaltingsHeightBounds.ThetaAffineCharts.NumberFieldLogCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module Height

theorem factorialRange_8 (h₁ : IntermediateFieldAlgebraicClosure_26) (h₂ : IntermediateFieldAlgebraicClosure_27)
    (h₃ : IntermediateFieldAlgebraicClosure_24) (h₄ : NumberFieldHeightOneSpectrum_66) (h₅ : NumberFieldLogCondition_23)
    (h₆ : NumberFieldIsGaloisCondition_9) : IntermediateFieldAlgebraicClosure_19 := by
  intro D d
  choose C₆ hValueNonneg_59 using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', hCardinalIdentity_2, hfin, coeffInProof_54, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have hLogEqBy_97 : K ≤ L' := hKL.trans hCardinalIdentity_2
  obtain ⟨T, hT, hFactorialIdentity_2⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion hLogEqBy_97).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' hLogEqBy_97 hstab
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
    exact h₃ K L' hLogEqBy_97 hstab v (hfix v (hS v hvSImpl rationalInProof_3))
  have key := hValueNonneg_59 (finrank ℚ K) K L' rfl hFinrankEqBy_24 ((S ∪ T).image (·.asIdeal)) hunr
  have hImageBound : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hMaxCard : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion hCardinalIdentity_2).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hCoefficientNormEqMulPos
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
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

theorem dvdMulRightDvdMulLeft (hT : MatrixSiegelCondition_4) (hA : IntermediateFieldAlgebraicClosure_15)
    (hB : IntermediateFieldAlgebraicClosure_19) : IntermediateFieldAlgebraicClosure_12 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, hExpIdentity_3⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have h8Impl : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM h8Impl d
  obtain ⟨CardBoxCondition, hCB⟩ := hB D d
  choose TorsionValuationSubringCondition evalEvalInProof_14 using hExpIdentity_3 M hM h1
  refine ⟨D, (8 * g + ε) * CardBoxCondition + ∑ k ∈ Finset.range (D + 1), |TorsionValuationSubringCondition k|, ?_⟩
  intro K _ X S σ U t u hK hX hgood hexpImpl
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, hderivLift, hfac, hinImpl⟩ := hD K X S σ U t u hK hX hgood hexpImpl
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, hderivLift, hfac, ?_⟩
  have hθ := evalEvalInProof_14 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK hderivLift S hinImpl
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have honeImpl : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankEqBy_2 : TorsionValuationSubringCondition (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |TorsionValuationSubringCondition k| := by
    have a : TorsionValuationSubringCondition (finrank ℚ L) / finrank ℚ L ≤ |TorsionValuationSubringCondition (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |TorsionValuationSubringCondition (finrank ℚ L)| / finrank ℚ L ≤ |TorsionValuationSubringCondition (finrank ℚ L)| := div_le_self (abs_nonneg _) honeImpl
    have c : |TorsionValuationSubringCondition (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |TorsionValuationSubringCondition k| :=
      Finset.single_le_sum (f := fun k => |TorsionValuationSubringCondition k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hderivLift))
    linarith
  have hgeImpl : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have hIcoMembership : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + TorsionValuationSubringCondition (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc hgeImpl
  nlinarith

theorem factorialRange_12 (hT : MatrixSiegelCondition_4) (hA : IntermediateFieldAlgebraicClosure_15)
    (h₁ : IntermediateFieldAlgebraicClosure_26) (h₂ : IntermediateFieldAlgebraicClosure_27) (h₃ : IntermediateFieldAlgebraicClosure_24)
    (h₄ : NumberFieldHeightOneSpectrum_66) (h₅ : NumberFieldLogCondition_23) (h₆ : NumberFieldIsGaloisCondition_9) :
    IntermediateFieldAlgebraicClosure_12 :=
  dvdMulRightDvdMulLeft hT hA (factorialRange_8 h₁ h₂ h₃ h₄ h₅ h₆)

end Arithmetic.AbelianHeights
