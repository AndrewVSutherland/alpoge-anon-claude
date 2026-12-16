module
public import P.SzpiroConjecture.ModularParametrization.WeierstrassCurveCuspFormCondition

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

section ArithmeticFixedDegreeCarrier_3

variable {A : Type} [CommRing A]

def ConstantCoeffCondition (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : Prop :=
  constantCoeff P.1 = 0 ∧ constantCoeff P.2 = 0 ∧
    P.2 = P.1 ^ 3 + C W.a₁ * P.1 * P.2 + C W.a₂ * P.1 ^ 2 * P.2 + C W.a₃ * P.2 ^ 2 +
      C W.a₄ * P.1 * P.2 ^ 2 + C W.a₆ * P.2 ^ 3

noncomputable def corollariesInProof_45 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ :=
  1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - 2 * C W.a₃ * P.2 - 2 * C W.a₄ * P.1 * P.2 - 3 * C W.a₆ * P.2 ^ 2

def ConstantCoeffPowerSeriesCondition (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) (φ : A⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ PowerSeries.derivative φ * corollariesInProof_45 W P = PowerSeries.derivative P.1

def ConstantCoeffCondition_3 (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) : Prop :=
  ∃ l n : A⟦X⟧, constantCoeff l = 0 ∧ P.2 = l * P.1 + n ∧ Q.2 = l * Q.1 + n ∧ S.2 = l * S.1 + n ∧
    C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n + 3 * C W.a₆ * l ^ 2 * n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 + Q.1 + S.1) ∧
    C W.a₁ * n + 2 * C W.a₃ * l * n + C W.a₄ * n ^ 2 + 3 * C W.a₆ * l * n ^ 2 - l =
      (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) ∧
    C W.a₃ * n ^ 2 + C W.a₆ * n ^ 3 - n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 * S.1)

end ArithmeticFixedDegreeCarrier_3

def WeierstrassCurveConstantCoeff : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (t : A⟦X⟧), constantCoeff t = 0 →
    ∃! w : A⟦X⟧, ConstantCoeffCondition W (t, w)

def WeierstrassCurveCondition_2 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q : A⟦X⟧ × A⟦X⟧), ConstantCoeffCondition W P →
    ConstantCoeffCondition W Q → ∃ S, ConstantCoeffCondition W S ∧ ConstantCoeffCondition_3 W P Q S

def WeierstrassCurveCondition_3 : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) (φ ψ : A⟦X⟧),
    ConstantCoeffCondition W P → ConstantCoeffCondition W Q → ConstantCoeffCondition W S → ConstantCoeffCondition_3 W P Q S →
    ConstantCoeffPowerSeriesCondition W P φ → ConstantCoeffPowerSeriesCondition W Q ψ → ConstantCoeffPowerSeriesCondition W S (-φ - ψ)

def CharZeroWeierstrassCurveCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K),
    (∀ P, ConstantCoeffCondition W P → ∃! φ, ConstantCoeffPowerSeriesCondition W P φ) ∧
    ∀ P Q φ ψ, ConstantCoeffCondition W P → ConstantCoeffCondition W Q → ConstantCoeffPowerSeriesCondition W P φ → ConstantCoeffPowerSeriesCondition W Q ψ →
      ∀ n : ℕ, ((∀ j < n, coeff j P.1 = coeff j Q.1) ↔ ∀ j < n, coeff j φ = coeff j ψ) ∧
        ((∀ j < n, coeff j P.1 = coeff j Q.1) → coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ)

def IdealSpanCondition {k K : Type} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    (ι : k⟦X⟧ →ₐ[k] K) (P : k⟦X⟧ × k⟦X⟧) (Q : (W.baseChange K).toAffine.Point) : Prop :=
  (P.1 = 0 ∧ Q = 0) ∨ ∃ x y h, Q = .some x y h ∧ x * ι P.2 = ι P.1 ∧ y * ι P.2 = -1

def WeierstrassCurveInjectiveCondition_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P, ConstantCoeffCondition W P → (∃! Q, IdealSpanCondition W ι P Q) ∧
      ∀ x y h, IdealSpanCondition W ι P (.some x y h) → Transcendental k x

open scoped Classical in
def WeierstrassCurveInjectiveCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P Q S P' Q' S', ConstantCoeffCondition W P → ConstantCoeffCondition W Q →
      ConstantCoeffCondition W S → ConstantCoeffCondition_3 W P Q S → IdealSpanCondition W ι P P' → IdealSpanCondition W ι Q Q' →
      IdealSpanCondition W ι S S' → P' + Q' + S' = 0

def IsCoprimeXRepCondition {k K : Type} [Field k] [Field K] [Algebra k K] {W : WeierstrassCurve k} (ξ : K)
    (Q : (W.baseChange K).toAffine.Point) (N D : Polynomial k) : Prop :=
  IsCoprime N D ∧ Q.xRep 0 * Polynomial.aeval ξ D = Q.xRep 1 * Polynomial.aeval ξ N

open scoped Classical in
def WeierstrassCurveTranscendental : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k), W.Δ ≠ 0 → ∀ ξ : K,
    Transcendental k ξ → ∀ (Q R : (W.baseChange K).toAffine.Point) (N D : Fin 4 → Polynomial k),
      IsCoprimeXRepCondition ξ Q (N 0) (D 0) → IsCoprimeXRepCondition ξ R (N 1) (D 1) → IsCoprimeXRepCondition ξ (Q + R) (N 2) (D 2) →
      IsCoprimeXRepCondition ξ (Q - R) (N 3) (D 3) →
        max (N 2).natDegree (D 2).natDegree + max (N 3).natDegree (D 3).natDegree =
          2 * max (N 0).natDegree (D 0).natDegree + 2 * max (N 1).natDegree (D 1).natDegree

def PolynomialTranscendentalCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ξ η u v : K) (N D N₁ D₁ N₂ D₂ : Polynomial k),
    Transcendental k ξ → IsCoprime N D → IsCoprime N₁ D₁ → IsCoprime N₂ D₂ → (u ≠ 0 ∨ v ≠ 0) →
    η * Polynomial.aeval ξ D = Polynomial.aeval ξ N →
    u * Polynomial.aeval η D₁ = v * Polynomial.aeval η N₁ →
    u * Polynomial.aeval ξ D₂ = v * Polynomial.aeval ξ N₂ →
      max N₂.natDegree D₂.natDegree = max N₁.natDegree D₁.natDegree * max N.natDegree D.natDegree

open scoped Classical in
noncomputable def baseChangeToAffine_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) : (W.baseChange K).toAffine.Point :=
  i • P + j • Affine.Point.map (W' := W) φ P +
    l • Affine.Point.map (W' := W) φ (Affine.Point.map (W' := W) φ P)

def PrimeWeierstrassCurveCondition_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), W.Δ ≠ 0 → ∀ i j l : ℤ,
    ∃ N D : Polynomial (ZMod p), ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ x y h, Transcendental (ZMod p) x →
        IsCoprimeXRepCondition x (baseChangeToAffine_3 W φ i j l (.some x y h)) N D

def WeierstrassCurvePrimeCondition_9 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ s : ℤˣ,
        (Nat.card {T // baseChangeToAffine_3 (W.map (Int.castRingHom (ZMod p))) φ s 1 0 T = 0} : ℤ) =
          p + 1 + s * cardZMod W p

def WeierstrassCurvePrimeCondition_7 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ → cardZMod W p ^ 2 ≤ 4 * p ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
      ∀ x y h, Transcendental (ZMod p) x → IsAlgebraic (ZMod p)
        ((baseChangeToAffine_3 (W.map (Int.castRingHom (ZMod p))) φ p (-cardZMod W p) 1
          (.some x y h)).xRep 0)

def CorollariesCondition_140 : Prop :=
  WeierstrassCurveTranscendental → PolynomialTranscendentalCondition → PrimeWeierstrassCurveCondition_25 → WeierstrassCurvePrimeCondition_9 → WeierstrassCurvePrimeCondition_7

def WeierstrassCurvePrimeCondition_6 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    (cardZMod W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) → ∀ P,
      baseChangeToAffine_3 (W.map (Int.castRingHom (ZMod p))) φ p (-cardZMod W p) 0 P = 0

def CorollariesCondition_179 : Prop := WeierstrassCurvePrimeCondition_7 → WeierstrassCurvePrimeCondition_6 → WeierstrassCurvePrimeCondition

def CastRingHomCondition_2 (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) : Prop :=
  ConstantCoeffCondition W P ∧ ConstantCoeffPowerSeriesCondition (W.map (Int.castRingHom ℚ))
    (P.1.map (Int.castRingHom ℚ), P.2.map (Int.castRingHom ℚ)) φ

def PrimeCoeffCondition (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ p n : ℕ, p.Prime → ¬ p ∣ ((p * coeff n φ - (if p ∣ n then cardZMod W p * coeff (n / p) φ else 0) +
    (if p ^ 2 ∣ n then corollariesInProof_16 W p * coeff (n / p ^ 2) φ else 0)) / p : ℚ).den

def WeierstrassCurvePrimeCondition_5 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) (p : ℕ), p.Prime → CastRingHomCondition_2 W P φ →
    (∀ n, (p : ℤ) ∣ coeff n P.1) → ∀ n, ¬ p ∣ (coeff n φ / p : ℚ).den

def CorollariesCondition_115 : Prop := WeierstrassCurveConstantCoeff → WeierstrassCurvePrimeCondition_5

def WeierstrassCurveCondition_4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧), CastRingHomCondition_2 W P φ → PrimeCoeffCondition W φ

def CorollariesCondition_200 : Prop :=
  WeierstrassCurveCondition_2 → WeierstrassCurveCondition_3 → WeierstrassCurveInjectiveCondition_2 → WeierstrassCurveInjectiveCondition → WeierstrassCurvePrimeCondition_7 → WeierstrassCurvePrimeCondition_6 →
    WeierstrassCurvePrimeCondition_5 → WeierstrassCurveCondition_4

def WeierstrassCurveConstantCoeff_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧), constantCoeff φ = 0 → PrimeCoeffCondition W φ →
    ∃ P, CastRingHomCondition_2 W P φ

def CorollariesCondition_219 : Prop := WeierstrassCurveConstantCoeff → CharZeroWeierstrassCurveCondition_4 → WeierstrassCurveCondition_4 → WeierstrassCurveConstantCoeff_2

def WeierstrassCurvePowerSeriesCondition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), PrimeCardZModCondition W a →
    PrimeCoeffCondition W (PowerSeries.mk fun n => (a n : ℚ) / n)

def WeierstrassCurvePeriodPairCondition_14 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L → ∀ (φ : ℂ⟦X⟧) (g : ℂ → ℂ),
    constantCoeff φ = 0 → (∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n φ * q ^ n) (g q)) →
      ∃ P, ConstantCoeffCondition W P ∧ ConstantCoeffPowerSeriesCondition W P φ ∧
        ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n P.2 * q ^ n) (latticeDerivWeierstrassP W L (g q))

def CorollariesCondition_268 : Prop :=
  WeierstrassCurveConstantCoeff_2 → WeierstrassCurvePowerSeriesCondition → WeierstrassCurvePeriodPairCondition_14 → CharZeroWeierstrassCurveCondition_4 → WeierstrassCurveConstantCoeff →
    WeierstrassCurveCondition → WeierstrassCurvePeriodPairCondition_6

end Corollaries
