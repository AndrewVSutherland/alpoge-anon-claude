module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open Fintype (card)

def CharZeroGermCondition_18 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.CoeffEvalCondition X L f → 𝒢.CoeffEvalCondition X' L' f) ∧
  (2 ≤ X → 𝒢.LeadInlCarrier X L 𝒢.D ∧ ∀ i, 𝒢.CoeffEvalCondition X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalCondition X L (y l)) → MatrixDerivationCondition X (size L) P →
      𝒢.CoeffEvalCondition X (L + dimInProof a 1) (aeval y P)) ∧
  (∀ f, 𝒢.IntermediateFieldValMaskMaskData a X L 0 → 𝒢.CoeffEvalCondition X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalCondition X (L + dimInProof a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a X L 2 → 𝒢.CoeffEvalCondition X L f →
    (∀ i, 𝒢.CoeffEvalCondition X L (v (𝒢.T i))) → 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (v f)) ∧
  ∀ L' J, 𝒢.DisjointSubgroupEquivCondition a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.DisjointSubgroupEquivCondition a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + dimInProof a₁ k ≤ L' → 𝒢.IntermediateFieldValMaskMaskData a₁ X L₁ k) ∧
      ∀ k, L₁ + dimInProof a₁ k < L' → 𝒢.IntermediateFieldValMaskMaskData a₁ (X ^ 2 ^ size L₁) L₁ k

def GermCondition_10 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.CoeffEvalCondition X L f → 𝒢.CoeffEvalCondition X' L' f

def GermCondition_8 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.LeadInlCarrier X L 𝒢.D ∧ ∀ i, 𝒢.CoeffEvalCondition X L (𝒢.T i)

def GermDerivationCondition_6 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def GermMvPolynomialCondition_3 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalCondition X L (y l)) → MatrixDerivationCondition X (size L) P →
      𝒢.CoeffEvalCondition X (L + dimInProof a 1) (aeval y P)

def GermCondition_5 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.IntermediateFieldValMaskMaskData a X L 0 → 𝒢.CoeffEvalCondition X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def GermCondition_12 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.CoeffEvalCondition X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.CoeffEvalCondition X (L + 1) f⁻¹

def CharZeroAlgebraicIndependent_12 : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → SizedImpl X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, MatrixDerivationCondition X (size (L + 1)) Q ∧
      (∀ o, MatrixDerivationCondition X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def CharZeroMvPolynomialCondition_60 : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def GermDerivationCondition_10 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a X L 2 → 𝒢.CoeffEvalCondition X L f →
    (∀ i, 𝒢.CoeffEvalCondition X L (v (𝒢.T i))) → 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (v f)

def GermSizeCondition_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.DisjointSubgroupEquivCondition a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.DisjointSubgroupEquivCondition a₁ X L₁ L₁' J

def GermDimCondition : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.DisjointSubgroupEquivCondition a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + dimInProof a₁ k ≤ L' → 𝒢.IntermediateFieldValMaskMaskData a₁ X L₁ k) ∧
    (L₁ + dimInProof a₁ k < L' → 𝒢.IntermediateFieldValMaskMaskData a₁ (X ^ 2 ^ size L₁) L₁ k)

def GermConditionCondition_3 : Prop := CharZeroIsTranscendenceBasis → GermMvPolynomialCondition_3
def GermConditionCondition_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → GermDerivationCondition_6
def GermConditionCondition : Prop := GermCondition_10 → GermCondition_8 → GermDerivationCondition_6 →
  GermMvPolynomialCondition_3 → GermCondition_5 → GermCondition_12 → CharZeroAlgebraicIndependent_12 → CharZeroMvPolynomialCondition_60 → GermDerivationCondition_10
def ArithmeticCondition_604 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroIsTranscendenceBasis → CharZeroGermCondition_18

end Arithmetic.V.SharpForm
