module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.DistBound2
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.IdealInclusionIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem distLeMul_67 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Z₁ : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hGt_19 : IsUniformLocal fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {FlipCondition : FinSignTypeAttributeData r}
    (flipCondition_12 : MeasurableConditionCondition n FlipCondition) (hFlipConditionBound : ∀ i j μ, μ ∈ artinLSeries_5 L.a → indicatorMatrixZMod r L.a L.b L.c i j μ ≤ FlipCondition i j μ)
    (hMc : ∀ i j μ, μ ∉ artinLSeries_5 L.a → FlipCondition i j μ = FlipCondition 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (polynomialInProof_121 : ∀ j μ, μ ∉ artinLSeries_5 L.a → j < L.polynomialInProof_4 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ FlipCondition 0 j μ) (s : SpecAlgebraicClosureCarrier) :
    dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s ⊞₂ coneRev S n FlipCondition Z₁ s)
        (coneRevIdealInclusion S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ coneRev S n FlipCondition Z₁ s) ≤ 2 * √(leTransPushNeg p r n) := by
  obtain ⟨u, h₁, h₂⟩ := distBound_236 (S := S) hW hn hp hrp L hN ℓ hℓ hGt_19 hB s
  have e := idealInclusionIdentity_22 (S := S) (N := N) hW hn hp hrp L hGt_19 hB flipCondition_12 hFlipConditionBound hMc hc₀ polynomialInProof_121 s u
  have k₁ : dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s)
      (coneRevSpan S L B Z s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ≤ √(leTransPushNeg p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (coneRevSpan S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ≤ √(leTransPushNeg p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have boxLePow : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using distBound x y x' y
  calc _ ≤ dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s ⊞₂ coneRev S n FlipCondition Z₁ s)
          ((coneRevSpan S L B Z s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ⊞₂ coneRev S n FlipCondition Z₁ s) +
        dist ((coneRevSpan S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ⊞₂
            coneRev S n FlipCondition Z₁ s)
          (coneRevIdealInclusion S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ coneRev S n FlipCondition Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(leTransPushNeg p r n) + √(leTransPushNeg p r n) := by
        gcongr
        · exact (boxLePow _ _ _).trans k₁
        · exact (boxLePow _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(leTransPushNeg p r n) := by ring

end ArtinLSeries.IndicatorProfiles
