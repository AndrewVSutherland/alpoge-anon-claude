module
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def NumberFieldWeierstrassCurveCondition_47 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → PeriodPairLatticeCondition_2 W →
    p.Prime → B (finrank ℚ F) < p → ZModMatrixCondition W p

def NumberFieldWeierstrassCurveCondition_2 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : AlgebraMapCarrier W) (m : ℕ),
    W.Δ ≠ 0 → PeriodPairLatticeCondition_2 W → finrank ℚ F ≤ m → (∀ σ, pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def IntermediateFieldAdjoinCondition_12 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ PeriodPairLatticeCondition_2 W ∧ IntermediateField.adjoin ℚ {jInv W} = ⊤ ∧ CorollariesCondition_9 W p

def NumberFieldWeierstrassCurveCondition_133 : Prop :=
  ∀ B, NumberFieldWeierstrassCurveCondition_2 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → PeriodPairLatticeCondition_2 W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ ZModMatrixCondition W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ IntermediateFieldAdjoinCondition_12 V p

def CorollariesCondition_117 : Prop :=
  FInProof_2 → WeierstrassCurveVariableChange → PrimeSubgroupCondition → PrimeSubgroupCondition_3 → NumberFieldWeierstrassCurveCondition_133

def NumberFieldLogCondition_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (naturalRadical (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def NumberFieldWeierstrassCurveCondition_89 : Prop :=
  ∀ B, NumberFieldWeierstrassCurveCondition_2 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    IntermediateFieldAdjoinCondition_12 W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (naturalRadical (discr F).natAbs) ≤ log (6 * p) + d * heightOneSpectrumValuation_3 (jInv W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def NumberFieldWeierstrassCurveCondition_61 : Prop :=
  NumberFieldWeierstrassCurveCondition_133 → NumberFieldLogCondition_16 → NumberFieldWeierstrassCurveCondition_89 → NumberFieldWeierstrassCurveCondition_19 → NumberFieldPrimeCondition_3 →
    NumberFieldWeierstrassCurveCondition_33 (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      CorollariesCondition_9 W p →
        ¬ ZModMatrixCondition W p ∧ heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ RelativeInequalityAt d (1 / 6) (A d)) → NumberFieldWeierstrassCurveCondition_2 B →
      NumberFieldWeierstrassCurveCondition_47 fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def NullConditionSupportedCondition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, NullCondition X τ₁ τ₂ → SupportedCondition ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def DetAnalyticOrderAtCondition (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → NullConditionSupportedCondition ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def PrimeZModCondition_29 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R ∧ DetAnalyticOrderAtCondition t R

def NumberFieldPrimeCondition_20 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = modularFormDiscriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = periodPair_2 k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → NullConditionSupportedCondition ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, vAdd w (6 * p : L) = 0 ∧ 0 ≤ vAdd w (j 0) ∧ 0 < g w ∧ g w ≤ vAdd w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < vAdd w (j 0 - c) → g w ≤ vAdd w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def CorollariesCondition_134 : Prop := PrimeZModCondition_29 → NumberFieldPrimeCondition_20

def ZModCondition_3 (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def PrimeMatrixCondition_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), TraceZModCondition J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ ZModCondition_3 φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ ZModCondition_3 α → 1 ≤ m → m ≤ d → ZModCondition_3 (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  detIdentityLeM : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modularFormDiscriminant (τ a)
  hPeriodPairIdentity : ∀ a k v, ι (ξ a k v) = periodPair_2 k p v (τ a)
  arithmeticInProof_76 : ∀ a, TraceZModCondition (J a)
  repIdentity_3 : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  hMulIdentity_6 : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def FrameCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    IntermediateFieldAdjoinCondition_12 W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def NumberFieldWeierstrassCurveCondition_39 : Prop :=
  ∀ B, NumberFieldWeierstrassCurveCondition_2 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    IntermediateFieldAdjoinCondition_12 W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, NullCondition X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, NullCondition X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), vAdd w (6 * p * M : L) = 0 →
        0 ≤ vAdd w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ ZModCondition_3 (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ ZModCondition_3 ((Y.adjugate * f.S s a) ^ (6 * m))

def NumberFieldIsGaloisCondition_30 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def FrameConditionCondition_4 : Prop :=
  FrameCondition_3 → NumberFieldIsGaloisCondition_30 → NumberFieldWeierstrassCurveCondition_39 → PrimeMatrixCondition_12 → NumberFieldPrimeCondition_20 → NumberFieldWeierstrassCurveCondition_89

end Corollaries.LargeModPImage
