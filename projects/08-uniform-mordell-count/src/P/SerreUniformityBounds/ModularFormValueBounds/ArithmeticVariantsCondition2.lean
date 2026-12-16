module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def AlgebraMapZModCondition_2 {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), ModularFormCondition (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * zMod_28 ρ J (dualInProof κ s τ) x

def NumberFieldWeierstrassCurveCondition_100 : Prop :=
  PrimeZModCondition_16 → NumberFieldWeierstrassCurveCondition_57 → PrimeZModCondition_35 → ModularGroupMaxCondition → PrimeZModCondition_6 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → corollariesInProof_4 ≤ p →
    2 * finrank ℚ F + 1 < p → CorollariesCondition_9 W p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
      ht (jInv W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), TraceZModCondition J → zMod_28 ρ J (expInProof_4 κ τ) ≠ 0

def NumberFieldWeierstrassCurveCondition_46 : Prop :=
  NumberFieldWeierstrassCurveCondition_3 → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
    ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → CorollariesCondition_9 W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (complexInProof_27 : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ TraceZModCondition J ∧
        (∀ a : F, complexInProof_27 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, complexInProof_27 (z x) = μ ^ k * zMod_28 ρ J (dualInProof κ s τ) x

def PrimeZModCondition_50 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * zMod_28 ρ J (expInProof_4 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ subringInProof_6 p

def ArithmeticVariantsCondition_33 : Prop := PrimeZModCondition_6 → PrimeZModCondition_15 → PrimeZModCondition_50

def NumberFieldWeierstrassCurveCondition_120 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → IsCyclotomicExtension {p} F L →
    AlgebraMapZModCondition_2 W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (vAdd w (algebraMap F L (jInv W))) - 144 * vAdd w (p : L) ≤
        vAdd w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def ArithmeticConditionCondition_90 : Prop := ArithmeticCondition_13 → PrimeZModCondition_50 → NumberFieldWeierstrassCurveCondition_120

def PrimeZModCondition_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), SubringZModCondition ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def PrimeModularGroupCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖expInProof_4 κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def ModularGroupMaxCondition_2 : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def NumberFieldWeierstrassCurveCondition_141 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → AlgebraMapZModCondition_2 W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv W))‖ ^ 3

def ArithmeticVariantsCondition_46 : Prop :=
  PrimeZModCondition_6 → ModularFormGammaCondition → ModularGroupMaxCondition → PrimeZModCondition_15 → IsAlgebraicCondition_3 → PrimeZModCondition_17 →
    PrimeModularGroupCondition_2 → ModularGroupMaxCondition_2 → NumberFieldWeierstrassCurveCondition_141

def ArithmeticVariantsCondition_73 : Prop :=
  NumberFieldWeierstrassCurveCondition_100 → NumberFieldWeierstrassCurveCondition_46 → ArithmeticConditionCondition_90 → ArithmeticVariantsCondition_46 → ArithmeticVariantsCondition_33 →
    ArithmeticVariantsCondition_10 → IsAlgebraicCondition_3 → PrimeZModCondition_17 → PrimeModularGroupCondition_2 → ModularGroupMaxCondition_2 →
      ArithmeticConditionCondition_18

end Arithmetic.Variants.ModularFormHeights
