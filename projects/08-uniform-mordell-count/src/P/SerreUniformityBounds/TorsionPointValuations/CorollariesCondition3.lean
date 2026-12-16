module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition4
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Matrix PowerSeries WeierstrassCurve
open scoped Classical

def weierstrassCurve_2 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) : WeierstrassCurve K :=
  if j₀ = 1728 then { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t }
  else { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 }

def corollariesInProof_9 {K : Type} [Field K] (j₀ : ℤ) (θ : K) (x : K) : K :=
  if j₀ = 1728 then -x else θ * x

def CorollariesCondition_11 (p : ℕ) (j₀ a b l : ℤ) {K : Type} [Field K] (θ : K) : Prop :=
  (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + 1 ∨
    j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + l + 1) ∧
    (p : ℤ) ∣ a + b * l

def NumberFieldWeierstrassCurveCondition_71 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (j₀ : ℤ) (p : ℕ), W.Δ ≠ 0 → p.Prime → j₀ = 0 ∨ j₀ = 1728 → (j₀ = 1728 → W.c₄ ≠ 0) →
    (j₀ = 0 → W.c₆ ≠ 0) →
    w.valuation L 6 = 1 → w.valuation L (jInv W) ≤ 1 → w.valuation L (jInv W - j₀) < 1 →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
        (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L')
        (s : Finset (weierstrassCurve_2 j₀ (0 : L')).toAffine.Point),
        0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
        w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = weierstrassCurve_2 j₀ t₀ ∧
        s.card = p ^ 2 ∧ ∀ P ∈ s, p • P = 0

def WeierstrassCurveVariableChange_3 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K)
    (ε : (C • W).toAffine.Point ≃+ W.toAffine.Point) (p : ℕ) (T : (C • W).toAffine.Point),
    W.Δ ≠ 0 → (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) → p.Prime →
      addOrderOf T = p → icoXRep (C • W) p T = icoXRep W p (ε T)

def NumberFieldWeierstrassCurveCondition_56 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 →
    p.Prime → 5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → ValuationAlgebraMapCondition_3 W p T w →
      ∃ (j₀ a b : ℤ) (l : ℕ) (θ : L), CorollariesCondition_11 p j₀ a b l θ ∧
        w.valuation L (jInv (W.baseChange L) - j₀) < 1 ∧
        ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
          (e : ℕ) (t₀ : L') (C : VariableChange L')
          (ε : (C • (W.baseChange L).baseChange L').toAffine.Point ≃+
            ((W.baseChange L).baseChange L').toAffine.Point)
          (T' : (C • (W.baseChange L).baseChange L').toAffine.Point), 0 < e →
          (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
          w'.valuation L' t₀ < 1 → C • (W.baseChange L).baseChange L' = weierstrassCurve_2 j₀ t₀ →
          (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
          (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
            w'.valuation L' ((l • T').xRep 0 -
              corollariesInProof_9 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1

def WeierstrassCurveToAffineCondition : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (P : W.toAffine.Point) (n : ℕ), W.Δ ≠ 0 →
    Odd n → (n : K) ≠ 0 → P ≠ 0 → (n • P = 0 ↔ (W.preΨ n).eval (P.xRep 0) = 0)

def NumberFieldHeightOneSpectrum_20 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (p : ℕ)
    (s : Finset (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p →
    w.valuation L (6 * p : L) = 1 → s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) →
    ∀ P Q : (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 →
      w.valuation L (P.xRep 0) ≤ 1 ∧
      w.valuation L (((weierstrassCurve_2 j₀ (0 : L)).preΨ p).derivative.eval (P.xRep 0)) = 1 ∧
      (Q ≠ 0 → Q ≠ P → Q ≠ -P → w.valuation L (P.xRep 0 - Q.xRep 0) = 1)

def CorollariesCondition_410 : Prop :=
  NumberFieldWeierstrassCurveCondition_20 → NumberFieldWeierstrassCurveCondition_21 → WeierstrassCurveToAffineCondition → NumberFieldHeightOneSpectrum_20

def NumberFieldHeightOneSpectrum_79 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (p : ℕ)
    (s : Finset (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point) (P : (weierstrassCurve_2 j₀ t₀).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 →
    s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) → addOrderOf P = p →
      ∃ P₀ : (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧ ∀ k : ℕ, 0 < k → k < p →
        w.valuation L ((k • P).xRep 0 - (k • P₀).xRep 0) < 1

def CharZeroWeierstrassCurveCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P₀ : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P₀ = p →
      ∃ (T : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
        (x : ℕ → K⟦X⟧), addOrderOf T = p ∧ ∀ k, 0 < k → k < p →
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) ∧
          constantCoeff (x k) = (k • P₀).xRep 0 ∧
          ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
            (∀ i, 0 < i → i < p → w.valuation K ((i • P₀).xRep 0) ≤ 1) →
              ∀ n, w.valuation K (coeff n (x k)) ≤ 1

def CharZeroWeierstrassCurveCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
    (x₁ toAffinePoint_54 : K⟦X⟧), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K toAffinePoint_54 →
    constantCoeff toAffinePoint_54 = corollariesInProof_9 j₀ θ (constantCoeff x₁) →
      ∃ (u : K) (φ : K⟦X⟧), CorollariesCondition_14 p j₀ u ∧ PowerSeriesCoeffCondition (j₀ : K) u φ ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
        icoXRep (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T - j₀ -
            Polynomial.aeval (jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀)
              (trunc μ φ) =
          (jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀) ^ μ *
            HahnSeries.ofPowerSeries ℤ K g

def NumberFieldHeightOneSpectrum_26 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (j₀ : ℤ) (u : L)
    (φ : L⟦X⟧), p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → CorollariesCondition_14 p j₀ u →
      PowerSeriesCoeffCondition (j₀ : L) u φ → ∀ n, w.valuation L (coeff n φ) ≤ 1

def CorollariesCondition_427 : Prop := FInProof_2 → NumberFieldWeierstrassCurveCondition_71

def CharZeroWeierstrassCurveCondition_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P = p →
      ((weierstrassCurve_2 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 ∧
      ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
        (∀ i, 0 < i → i < p → w.valuation K ((i • P).xRep 0) ≤ 1) →
          w.valuation K (((weierstrassCurve_2 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1

def CorollariesCondition_317 : Prop :=
  FInProof_2 → WeierstrassCurveToAffineCondition → NumberFieldHeightOneSpectrum_20 → CharZeroWeierstrassCurveCondition_6

def CorollariesCondition_450 : Prop := WeierstrassCurveToAffineCondition → CharZeroWeierstrassCurveCondition_6 → CharZeroWeierstrassCurveCondition_2

def CorollariesCondition_413 : Prop := WeierstrassCurveToAffineCondition → NumberFieldHeightOneSpectrum_20 → NumberFieldHeightOneSpectrum_79

def CorollariesCondition_371 : Prop := NumberFieldWeierstrassCurveCondition_20 → NumberFieldWeierstrassCurveCondition_21 → NumberFieldWeierstrassCurveCondition_56

def CorollariesCondition_472 : Prop := WeierstrassCurveToAffineCondition_2 → WeierstrassCurveToAffineCondition

def CorollariesCondition_324 : Prop :=
  WeierstrassCurveVariableChange → PolynomialNatDegreeCondition_3 → NumberFieldWeierstrassCurveCondition_71 → WeierstrassCurveVariableChange_3 → NumberFieldWeierstrassCurveCondition_56 → WeierstrassCurveToAffineCondition →
    NumberFieldHeightOneSpectrum_20 → NumberFieldHeightOneSpectrum_79 → CharZeroWeierstrassCurveCondition_2 → CharZeroWeierstrassCurveCondition → NumberFieldHeightOneSpectrum_26 →
      NumberFieldWeierstrassCurveCondition_34

end Corollaries
