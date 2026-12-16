module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.IsAnchorFamily
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition
public import P.DiophantineApplications.RationalDistanceHeights.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

def MetricSphereCondition (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = corollariesInProof_33 a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def CorollariesCondition_704 (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  AnchorDistHeightLE b S p ∨ ∃ Γ, MetricSphereCondition Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    AnchorDistHeightLE b (S \ Γ) p

def corollariesInProof_104 {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def SeparableNatDegreeCondition_5 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, NaiveHeightLE g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → NaiveHeightLE (G g) x

def CorollariesCondition_46 : Prop :=
  ∀ G G', Lift G G' → NumberFieldAevalCondition → NumberFieldCondition_16 → CastRingHomSeparableCondition_25 G → SeparableNatDegreeCondition_5 G'

def InjectiveDistConditionCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), CorollariesCondition_6 S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ RationalDistHeightLE g (w j) 0 ∧
      RationalDistHeightLE g (w j) 1) → ∀ z ∈ S, z.im = 0 → RationalDistHeightLE (G g) z 0 ∧ RationalDistHeightLE (G g) z 1

def LiftCondition_42 : Prop := ∀ G G', Lift G G' → SeparableNatDegreeCondition_5 G → InjectiveDistConditionCondition G'

def DistConditionDistCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → RationalDistHeightLE g u₀ u₁ → RationalDistHeightLE g z u₀ →
    RationalDistHeightLE g z u₁ → RationalDistHeightLE g o u₀ → RationalDistHeightLE g o u₁ → (∃ t : ℚ, dist z o = t) →
      RationalDistHeightLE (G g) z o

def LiftCondition_142 : Prop := ∀ G G', Lift G G' → DistConditionDistCondition G'

def CorollariesCondition_103 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), CorollariesCondition_6 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    InjectiveRangeCondition_6 2 g (G g) S (corollariesInProof_33 a b c)

def LiftCondition_134 : Prop := ∀ G G', Lift G G' → InjectiveDistConditionCondition G → CorollariesCondition_103 G'

def MetricSphereCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), CorollariesCondition_6 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    InjectiveRangeCondition_6 3 g (G g) S (Metric.sphere c r)

def LiftCondition_145 : Prop :=
  ∀ G G', Lift G G' → DistConditionDistCondition G → CorollariesCondition_103 G → MetricSphereCondition_2 G'

def UnivGcdCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def NumberFieldOpensConditionCondition_4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → OpensCondition g A → OpensCondition g B →
      (∀ i, evalInProof_4 A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ univImage_4 τ p →
          evalInProof_4 A B z (τ z) ≠ 0 →
          heightOneSpectrumValuation_12 (univImage_4 τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (evalInProof_4 A B z (τ z))) / 2 +
              ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, ht (z - ρ) + G g

def LiftCondition_157 : Prop := ∀ G G', Lift G G' → NumberFieldHeightOneSpectrum_12 → NumberFieldOpensConditionCondition_4 G'

def NumberFieldNatDegreeCondition_13 (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → OpensCondition g A → OpensCondition g B → ∀ z w : F,
      ht (evalInProof_4 A B z w) ≤ ht z + n * ht w + G g

def LiftCondition_206 : Prop :=
  ∀ G G', Lift G G' → UnivGcdCondition_4 → NumberFieldMvPolynomialCondition_37 → NumberFieldNatDegreeCondition_13 G'

def NumberFieldCardConditionCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], FinrankDiscrCondition_3 g F → CardCondition_55 F G g

def LogFinrankLogCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), FinrankDiscrCondition_3 g F → CorollariesCondition_61 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → OpensCondition g A →
      OpensCondition g B → (∀ i, evalInProof_4 A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, evalInProof_4 A B z (τ z) ≠ 0 → ht z ≤ G g

def LiftCondition_167 : Prop :=
  ∀ G G', Lift G G' → NumberFieldCardConditionCondition G → NumberFieldOpensConditionCondition_4 G → NumberFieldNatDegreeCondition_13 G →
    LogFinrankLogCondition G'

def NumberFieldNatDegreeCondition_12 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      OpensCondition (G g) A ∧ OpensCondition (G g) B ∧ ∀ i, evalInProof_4 A B (x i) (y i) = 0

def LiftCondition_166 : Prop := ∀ G G', Lift G G' → NumberFieldMatrixCondition_27 → NumberFieldNatDegreeCondition_12 G'

def NumberFieldWeierstrassCurveCondition_36 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), OpensCondition g A →
    OpensCondition g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def LiftCondition_80 : Prop :=
  ∀ G G', Lift G G' → NumberFieldMvPolynomialCondition_37 → NumberFieldOpensConditionCondition G → NumberFieldWeierstrassCurveCondition_36 G'

def NumberFieldInjectiveCondition_17 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    FinrankDiscrCondition_3 g F → CorollariesCondition_61 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, corollariesInProof_104 α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, corollariesInProof_104 α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def LiftCondition_182 : Prop :=
  ∀ G G', Lift G G' → NumberFieldAevalCondition → NumberFieldNatDegreeCondition_12 G → LogFinrankLogCondition G →
    NumberFieldWeierstrassCurveCondition_36 G → DivisorsCardCondition_2 G → NumberFieldOpensConditionCondition_2 G → NumberFieldInjectiveCondition_17 G'

def DistConditionNumberFieldCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), CorollariesCondition_6 S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → RationalDistHeightLE g w 0 → RationalDistHeightLE g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        FinrankDiscrCondition_3 (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, RationalDistHeightLE g (φ x) 0 → RationalDistHeightLE g (φ x) 1 → ht x ≤ G g

def LiftCondition_130 : Prop := ∀ G G', Lift G G' → NumberFieldCondition_16 → DistConditionNumberFieldCondition G'

def NumberFieldStarRingEndCondition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → RationalDistHeightLE (3 ^ (2 * b + 1)) (φ x) (φ y)

def CorollariesCondition_198 : Prop := NumberFieldCondition_16 → NumberFieldStarRingEndCondition_6

def StarRingEndCondition_2 : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    corollariesInProof_104 α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → corollariesInProof_104 α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, MetricSphereCondition Γ ∧ ∀ u, corollariesInProof_104 α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def CorollariesCondition_541 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), CorollariesCondition_6 S → IsAnchorFamily g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → CorollariesCondition_704 (G g) S p

def LiftCondition_180 : Prop :=
  ∀ G G', Lift G G' → NumberFieldStarRingEndCondition_6 → StarRingEndCondition_2 → DistConditionNumberFieldCondition G →
    NumberFieldInjectiveCondition_17 G → CorollariesCondition_541 G'

def CollinearCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), CorollariesCondition_6 S → IsAnchorFamily g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → CorollariesCondition_704 (G g) S p

def LiftCollinearConditionCondition_2 : Prop := ∀ G G', Lift G G' → CorollariesCondition_541 G → CollinearCondition G'

def CollinearEncardCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), CorollariesCondition_6 S → IsAnchorFamily g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, MetricSphereCondition Γ ∧ (S \ Γ).encard ≤ 4) ∨ AnchorDistHeightLE (G g) S p

def LiftCollinearConditionCondition : Prop :=
  ∀ G G', Lift G G' → DistConditionDistCondition G → CorollariesCondition_103 G → MetricSphereCondition_2 G →
    CollinearCondition G → CollinearEncardCondition G'

def CollinearEncardCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), CorollariesCondition_6 S → IsAnchorFamily g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, MetricSphereCondition Γ ∧ (S \ Γ).encard ≤ 4 ∧ AnchorDistHeightLE (G g) (S \ Γ) p) ∨
        AnchorDistHeightLE (G g) S p

def LiftCollinearConditionCondition_3 : Prop :=
  ∀ G G', Lift G G' → DistConditionDistCondition G → CorollariesCondition_103 G → MetricSphereCondition_2 G →
    CollinearCondition G → CollinearEncardCondition_2 G'

def CorollariesCondition_434 : Prop := ∀ G, CollinearEncardCondition_2 G → AnchoredLineCircleExceptionHeight G

def CorollariesCondition_459 : Prop :=
  ∀ G, (CorollariesCondition_103 G → EuclideanSpaceDistConditionCondition_2 G) ∧ (MetricSphereCondition_2 G → EuclideanSpaceDistConditionCondition G)

def CollinearConditionCondition : Prop :=
  ∀ G, (CollinearCondition G → EuclideanSpaceCondition G) ∧
    (CollinearEncardCondition G → AnchoredLineCircleOrHeight G)

def LiftCondition_193 : Prop := ∀ G G', Lift G G' → AnchoredLineCircleOrHeight G → AnchoredLineCircleOrCard G'

def LiftCondition_136 : Prop :=
  ∀ G G', Lift G G' → AnchoredLineCircleOrCard G → AnchoredOnAlgebraicCurve G'

def LiftCondition_202 : Prop :=
  ∀ G G', Lift G G' → AnchoredLineCircleOrCard G → AnchoredPorous G'

end Corollaries.EffectiveNumberFieldBounds
