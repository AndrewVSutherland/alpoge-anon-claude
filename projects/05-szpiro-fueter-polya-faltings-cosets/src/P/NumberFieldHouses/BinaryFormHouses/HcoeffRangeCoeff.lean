import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace ArithmeticConditionCondition_58

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem squarefreeAlgebraMap_4 (hA : MvPolynomialIsHomogeneousCondition_17) (hS : MvPolynomialSquarefreeCondition) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (mvPolynomialDvdAeval j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem numIdentity_5 (hSc : NumberFieldMvPolynomialCondition_19) (depInProof_133 : NumberFieldMvPolynomialCondition_28) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (hptImpl : (num - j * den) * b = den * a) :
    heightOneSpectrumIntValuation q (mvPolynomialDvdAeval (j : 𝓞 F) G) num den = heightOneSpectrumIntValuation q G a b := by
  have h := depInProof_133 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden hptImpl

theorem logNonneg_97 (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end ArithmeticConditionCondition_58

open ArithmeticConditionCondition_58 in
theorem hcoeffRangeCoeff : ArithmeticConditionCondition_58 := by
  intro hEvalGtElim hquotInProof hA hS hSc depInProof_133 hNUImpl hunitInProof_6 hRootInProof_3 hDerivativeIdentity_7 F _ _ q r G B a b hq hr hG hsq hB hcoeff hb hvalImpl
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    exact hvalImpl (by simp [rangeCoeff])
  obtain ⟨num, den, j, hptImpl, hden, hy, hlead, hQExpansionIdentity_2, hOverBound, hnum, hNumDen, hgcd⟩ :=
    hEvalGtElim F q G B a b hG0Impl hG hB hcoeff hb hvalImpl
  have hG' : (mvPolynomialDvdAeval (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have hSqrtEqSqrtNonneg := squarefreeAlgebraMap_4 hA hS (j : 𝓞 F) G hsq
  obtain ⟨wittVectorSubfield_16, du, mulIdentity_9, hΔ, hdisc, hNatDegreeEqBy_2⟩ :=
    hquotInProof F q (mvPolynomialDvdAeval (j : 𝓞 F) G) _ (by omega) hG' hSqrtEqSqrtNonneg hlead (logNonneg_97 _ q B hB) hQExpansionIdentity_2
  obtain ⟨ζ, α, s, hs, hDen_15, hDen_14, polynomialPadicAlgCl_2, hα⟩ := hNUImpl F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, hHsplit_5, hsplit, nonnegativeLeMax, hSphereMembership⟩ := hRootInProof_3 F r hr _ hy
  obtain ⟨mulBoundInProof, tb, M₀, hM, hrootsInProof_8, hMulBoundNum_2, hMulBoundNum⟩ := hDerivativeIdentity_7 F num den hden
  have hradImpl := hunitInProof_6 F q (mvPolynomialDvdAeval (j : 𝓞 F) G) num den hden hy
  rw [numIdentity_5 hSc depInProof_133 q G hG a b num den j hb hden hptImpl] at hradImpl
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, mulBoundInProof, tb, M₀, wittVectorSubfield_16, du, mulIdentity_9⟩, ?_⟩
  exact
    { specIdentity_10 := hptImpl
      isOpenMemTarget := hDen_15
      split := hsplit
      normIdentity_2 := hrootsInProof_8
      metricStrictBound := hdisc
      denNeZero := hden
      iffBasicOpen := hy
      hRangeDistinct := ⟨hs, hn, hM, hΔ⟩
      coeffNeZero_4 := hlead
      evalDistinct_2 := hG'
      coeff := hQExpansionIdentity_2
      hRangeBound := hNatDegreeEqBy_2
      infinitePlaceAbcStatement := hOverBound
      hNumLeAbcStatement := hnum
      hDenLeAbcStatement := hNumDen
      hLogLeFinrank := hgcd
      algebraMapInProof_17 := hDen_14
      hValueLeNormFinrank := polynomialPadicAlgCl_2
      hBetaLeValue := hα
      hLogLeFinrank_2 := hHsplit_5
      finiteIndexInProof_7 := nonnegativeLeMax
      hNormFinrankBound := hSphereMembership
      radical := hradImpl
      hLogBound_24 := hMulBoundNum_2
      hInlInrLeFinrank := hMulBoundNum }

end Arithmetic.BinaryForms
