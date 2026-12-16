module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ConeRevSpan

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem distBound_236 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Z₁ : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hGt_19 : IsUniformLocal fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) (s : SpecAlgebraicClosureCarrier) :
    ∃ u : ℕ → SpecAlgebraicClosureCarrier,
      dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s)
          (coneRevSpan S L B Z s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ^ 2 ≤ leTransPushNeg p r n ∧
      dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (coneRevSpan S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ^ 2 ≤ leTransPushNeg p r n := by
  obtain ⟨u, hu⟩ := zModBound_22 S hW hn hp hrp L hN ℓ hℓ hB s
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E := Z) (E' := Z₁) hGt_19
  have hZs : IsUniformLocal (fun ω => Z ω + Z₁ ω) := IsUniformLocal.computableGt (IsUniformLocal.addGt (E := Z) (E' := Z₁) hGt_19 id)
  exact ⟨u, hu Z hZImpl, hu _ hZs⟩

end ArtinLSeries.IndicatorProfiles
