module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringPolynomialCondition
public import P.FaltingsHeightBounds.GoodReduction.LogLeNormalizedLogAbs

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8.NumberFieldHeightOneSpectrum_14
open NumberField IsDedekindDomain

theorem hrankHsupp : NumberFieldHeightOneSpectrum_53 := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have hCoeffIdentity_9 : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have hv0Impl : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have hValuationEqBy_10 : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [hCoeffIdentity_9, map_mul, map_inv₀, inv_mul_le_iff₀ hv0Impl, mul_one]
    exact hle d'
  have hCoeffEqInvMulCancel : P'.coeff d = 1 := by rw [hCoeffIdentity_9, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 hValuationEqBy_10
  obtain ⟨l, hl, valuationInProof_86⟩ := MatrixPrimesCondition.primeLtOne_2 w
  have hq0Impl : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have polynomialAeval_26 : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hq0Impl)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra hNeInProof
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) hNeInProof
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) hq0Impl valuationInProof_86 _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have aevalEqEvalEval : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have finsuppSingle_53 : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 aevalEqEvalEval d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ polynomialAeval_26, mul_one] at h
      exact lt_of_le_of_lt h valuationInProof_86
    set A := (w.valuation L).valuationSubring with hA
    have hAevalEqBy : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (hValuationEqBy_10 d')
    let ElimSubmonoidCondition : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', hAevalEqBy d'⟩
    have hIntermediateFieldIdentity : ∀ d', ((ElimSubmonoidCondition.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [ElimSubmonoidCondition, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have hmapImpl : MvPolynomial.map A.subtype ElimSubmonoidCondition = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact hIntermediateFieldIdentity d'
    have hValuationIff_8 : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (ElimSubmonoidCondition ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((ElimSubmonoidCondition ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← hValuationIff_8]
      have h := finsuppSingle_53 d'
      rwa [← hmapImpl, ← map_pow, MvPolynomial.coeff_map] at h
    have hne0 : MvPolynomial.map (IsLocalRing.residue A) ElimSubmonoidCondition ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : ElimSubmonoidCondition.coeff d = 1 := Subtype.ext (by rw [hIntermediateFieldIdentity, hCoeffEqInvMulCancel]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact hne0 (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have hPeq : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [hPeq]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8.NumberFieldHeightOneSpectrum_14
