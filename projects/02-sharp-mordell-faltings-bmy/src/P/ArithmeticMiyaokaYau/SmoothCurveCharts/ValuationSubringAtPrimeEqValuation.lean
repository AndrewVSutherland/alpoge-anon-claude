import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Points

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open NumberField

namespace valuationSubringAtPrimeEqValuation

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem tailGtIffFrame (v : FinitePlace E) (a : E) : a ∈ tailGt v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem tailGtNeTop (v : FinitePlace E) : tailGt v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have hNeInProof : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ tailGt v := by rw [h]; trivial
  rw [tailGtIffFrame, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr hNeInProof)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem isIntegralGtPow (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have hvImpl := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (hvImpl.mem_of_integral hi)

theorem detDistinct (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem ballSubsetMvPolynomial (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, tailGt v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => isIntegralGtPow O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbnImpl : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have hBNotMemRoots : b ∈ P' := hm
      rw [hbot] at hBNotMemRoots
      exact hb0Impl ((Submodule.mem_bot _).mp hBNotMemRoots)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (isIntegralGtPow O a) (detDistinct O (f b) hbnImpl)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : tailGt (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [tailGt, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have hd0Impl : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have hNeInProof : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hd0Impl
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ hNeInProof]
  rw [hy']
  exact O.mul_mem _ _ (isIntegralGtPow O n) (detDistinct O (f d) hd)

end valuationSubringAtPrimeEqValuation

theorem valuationSubringAtPrimeEqValuation : CardCarrierBoundedDegreeCondition := fun _ _ _ =>
  ⟨valuationSubringAtPrimeEqValuation.tailGtIffFrame, fun O => ⟨valuationSubringAtPrimeEqValuation.ballSubsetMvPolynomial O, fun ⟨v, hvImpl⟩ => hvImpl ▸ valuationSubringAtPrimeEqValuation.tailGtNeTop v⟩⟩

end Arithmetic.Parshin.SchemeSetting
