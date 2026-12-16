module
public import P.ResidueBoxFamilies.ParameterRegimes.ACondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

def ArtinLSeriesCondition_14 (c₁ c₂ : ℝ) (c : ℕ) : Prop :=
  ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → AddMonoidAlgebraCondition η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) lo (U + 30 * Real.log sc.T) zc →
    padicAlgCl c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : MvPolynomialMatrixCarrier_2 w sc h η m f e E ρ o ε,
      ∃ S' : MvPolynomialMatrixCarrier_2 w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m f) S.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

theorem ackBoundLeTrans {c₁ c₂ c₂' : ℝ} {c : ℕ} (hc : c₂ ≤ c₂') (hG : ArtinLSeriesCondition_14 c₁ c₂ c) : ArtinLSeriesCondition_14 c₁ c₂' c := by
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe hMulLeMulOfNonnegLeftIdentity_4 hGcdDvdRightIdentity hPowIdentity_21 hAlgebraicIndepOn
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  exact hG Θ hΘ w sc h η m Λ f e e' G E ρ o ε lo U δ zc a1 a2 a3 a4Impl ackBound_2
    ((Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hc).trans ackBound_3) a7 ackBound_5 valuationBoundContainsSpecialLe hMulLeMulOfNonnegLeftIdentity_4 hGcdDvdRightIdentity hPowIdentity_21
    (hAlgebraicIndepOn.trans (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (neg_le_neg hc)))

theorem valueNonneg_198 (hG : ArtinLSeriesCondition_11) (c₁ : ℝ) : ∃ (c₂ : ℝ) (c : ℕ), 0 ≤ c₂ ∧ ArtinLSeriesCondition_14 c₁ c₂ c := by
  obtain ⟨c₂, c, h⟩ := hG c₁
  exact ⟨max c₂ 0, c, le_max_right _ _, ackBoundLeTrans (le_max_left _ _) h⟩

def LogCondition_9 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (cS : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ sc.n → ∀ lo U : ℝ, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) lo U (m * Real.log 5 + cS * Real.log sc.T)

def artinLSeries_16 (e₀ E : ℕ) : ℕ → ℕ := fun s => if s = 0 then e₀ else E

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
