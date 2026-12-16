import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData
import P.ArithmeticMiyaokaYau.SlopeInequalities.WBound

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace ArithmeticCondition_158

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (hValuePos_26 : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w hValuePos_26)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end ArithmeticCondition_158

theorem arithmeticCondition_103 : ArithmeticCondition_158 := by
  intro hPL hSubmoduleLeM hBallMembership hunitInProof_6 hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg hW2Impl hGLeLamIdentity hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.idealNeZero F
  have hdegImpl : asIdealEqP X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (hW2Impl w hw)).2 j, fun v β hA hvImpl => ?_⟩
  have hValuationDistinct_3 : ∀ x, v x = (β x : ℝ) := fun x => congrFun hvImpl x
  have hNMembership : v (N.factorial : AlgebraicClosureCarrier) = 1 := hA.factorizationIdentity hGLeLamIdentity
  have hNBound_10 : β (N.factorial : AlgebraicClosureCarrier) = 1 := by
    have := hNMembership; rw [hValuationDistinct_3] at this; exact_mod_cast this
  have hvp : v (P.p l : AlgebraicClosureCarrier) < 1 := hA.oneStrictBound_8 (P.lt l)
  have integerInProof_18 : β (P.p l : AlgebraicClosureCarrier) < 1 := by
    have := hvp; rw [hValuationDistinct_3] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.finitePlaceLeOne a)
  have metricStrictBound : ∀ c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.RationalPointInProof F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap AlgebraicClosureCarrier K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := hBallMembership K X s b hP.branch v β N hvImpl hdegImpl c ρ hρ μ hD
    obtain ⟨θ, hValuePos_26, hIsIntegralIdentity_4, hPowLePowOfLeOne, expInProof_156⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, hValuePos_26, ?_, fun w hw j => hPowLePowOfLeOne w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 hIsIntegralIdentity_4
      rwa [hNMembership, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := expInProof_156 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [hNMembership, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have hw2Impl := hW2Impl w hw
    rw [← hvImpl]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) hvImpl hdegImpl hNMembership hp0 hvp (by omega)
      (((hSubmoduleLeM K X).1 g w hgen hg hw2Impl).2 _ (h1 w hw2Impl).1) (h1 w hw2Impl).1 (fun j c ρ hρ μ hD => ?_) (hCA w hw2Impl)
    obtain ⟨θ, hValuePos_26, hOneLeExp, hPowLePowOfLeOne, -⟩ := metricStrictBound c ρ hρ μ hD
    exact ArithmeticCondition_158.low hValuePos_26 hρ hOneLeExp (hPowLePowOfLeOne w hw2Impl j)
  · obtain ⟨θ, hValuePos_26, hOneLeExp, hPowLePowOfLeOne, -⟩ := metricStrictBound c ρ hρ μ hD
    exact ArithmeticCondition_158.low hValuePos_26 hρ hOneLeExp (hPowLePowOfLeOne w (hW2Impl w hw) j)
  · have hR := hunitInProof_6 F K n C X s N b β (P.p l) T i hP hp0 integerInProof_18
    refine ⟨hR.toFinset, fun ρ hρ aevalInProof_85 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.RationalPointInProof F φ} ∉ T := fun h => aevalInProof_85 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, hValuePos_26, hOneLeExp, hPowLePowOfLeOne, expInProof_156⟩ := metricStrictBound (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := expInProof_156 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have hw2Impl := hW2Impl w hw
    obtain ⟨a, ha⟩ := h3 w hw2Impl j
    obtain ⟨a', ha'⟩ := h3 w hw2Impl j'
    exact hW K X s b hP.branch β N w hdegImpl hNBound_10 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' hValuePos_26 hOneLeExp
      (hPowLePowOfLeOne w hw2Impl j) (hPowLePowOfLeOne w hw2Impl j') ha ha'

end Arithmetic.Parshin.PluricanonicalDegree
