module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.WeierstrassCurveToAffine

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def corollariesInProof_43 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def corollariesInProof_42 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def AbsoluteValueWeierstrassCurve_6 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (corollariesInProof_43 W (P.xRep 0) (Q.xRep 0)) → t = v (corollariesInProof_42 W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def MultisetMinCondition {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({maxMin v W (P + Q), maxMin v W (P - Q)} : Multiset ℝ) =
    {min (maxMin v W P) (maxMin v W Q) / max (maxMin v W P) (maxMin v W Q),
      max (maxMin v W P * maxMin v W Q)
        (v W.b₈ / (maxMin v W P * maxMin v W Q))}

def AbsoluteValueWeierstrassCurve_9 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    CorollariesCondition_8 v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      MultisetMinCondition v W P Q

def AbsoluteValueWeierstrassCurve_8 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    CorollariesCondition_8 v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      MultisetMinCondition v W P Q

def AbsoluteValueWeierstrassCurve_12 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    CorollariesCondition_8 v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → MultisetMinCondition v W P Q

def CorollariesCondition_418 : Prop := AbsoluteValueWeierstrassCurve_6 → AbsoluteValueWeierstrassCurve_9

def CorollariesCondition_315 : Prop := AbsoluteValueWeierstrassCurve_6 → AbsoluteValueWeierstrassCurve_8

def CorollariesCondition_375 : Prop := AbsoluteValueWeierstrassCurve_6 → AbsoluteValueWeierstrassCurve_12

def CorollariesCondition_372 : Prop := AbsoluteValueWeierstrassCurve_9 → AbsoluteValueWeierstrassCurve_8 → AbsoluteValueWeierstrassCurve_12 → AbsoluteValueWeierstrassCurve

def PrimeMultisetCondition : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def PrimeMultisetCondition_2 : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def CorollariesCondition_482 : Prop := PrimeMultisetCondition → PrimeMultisetCondition_2

def CorollariesCondition_477 : Prop := AbsoluteValueWeierstrassCurve → PrimeMultisetCondition_2 → AbsoluteValueWeierstrassCurve_3

def WeierstrassCurveBaseChangeCondition : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      icoTwoCubic (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (icoTwoCubic (W.baseChange K) p T)

def WeierstrassCurveVariableChange_6 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → icoTwoCubic W p (e T) = icoTwoCubic (C • W) p T

def CorollariesCondition_333 : Prop := WeierstrassCurveVariableChange → WeierstrassCurveVariableChange_6

def IsAlgClosedCharZeroCondition_30 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (jInv W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (icoTwoCubic W p T)) ∧
      (1 < v (jInv W) → v (jInv W) ^ (p - 1) ≤ v (icoTwoCubic W p T) ∨
        v (icoTwoCubic W p T) ^ p * v (jInv W) ^ (p - 1) = 1)

def CorollariesCondition_304 : Prop := WeierstrassCurveVariableChange_6 → AbsoluteValueWeierstrassCurve_3 → AbsoluteValueWeierstrassCurve_4 → IsAlgClosedCharZeroCondition_30

def NumberFieldHeightOneSpectrum_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-vAdd w x)

def VAddCondition_3 {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ vAdd w j → vAdd w ρ ≤ 12 * (p - 1) * vAdd w (6 : F)) ∧
  (vAdd w j < 0 → vAdd w ρ ≤ (p - 1) * vAdd w j ∨ p * vAdd w ρ = -(p - 1) * vAdd w j)

def NumberFieldWeierstrassCurveCondition_43 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : AlgebraMapCarrier W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, VAddCondition_3 p (jInv W) ρ w

def CorollariesCondition_389 : Prop := NumberFieldHeightOneSpectrum_81 → AbsoluteValueWeierstrassCurve_4 → IsAlgClosedCharZeroCondition_30 → NumberFieldWeierstrassCurveCondition_43

def CorollariesCondition_362 : Prop := WeierstrassCurveBaseChangeCondition → NumberFieldWeierstrassCurveCondition_43 → NumberFieldWeierstrassCurveCondition_6

end Corollaries
