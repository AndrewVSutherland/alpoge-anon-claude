module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open AbcStatement Module Matrix
open scoped Classical

def WeierstrassCurvePeriodPairCondition_33 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def CorollariesCondition_263 : Prop := WeierstrassCurvePeriodPairCondition_2 → WeierstrassCurvePeriodPairCondition_33

def PeriodPairLatticeCondition_20 : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def PeriodPairLatticeCondition_19 : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, SubmoduleInfinitePlaceLamNormLeData Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def CorollariesCondition_187 {W : WeierstrassCurve AlgebraicImpl} (σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def WeierstrassCurveAlgebraicCondition : Prop :=
  ∀ (W : WeierstrassCurve AlgebraicImpl) (σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl), W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W →
    ∀ P Q P' Q' : W.toAffine.Point, CorollariesCondition_187 σ P P' → CorollariesCondition_187 σ Q Q' → CorollariesCondition_187 σ (P + Q) (P' + Q')

def WeierstrassCurveAlgebraicCondition_2 : Prop :=
  ∀ (W : WeierstrassCurve AlgebraicImpl) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap AlgebraicImpl ℂ)).toAffine.Point) = 0 →
      (∃ x' : AlgebraicImpl, (x' : ℂ) = x) ∧ ∃ y' : AlgebraicImpl, (y' : ℂ) = y

def CorollariesCondition_243 : Prop := WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → FInProof_2 → WeierstrassCurveAlgebraicCondition_2

def WeierstrassCurveAlgebraicCondition_3 : Prop :=
  ∀ (W : WeierstrassCurve AlgebraicImpl) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    CorollariesCondition_2 (W.map (algebraMap AlgebraicImpl ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicImpl),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (elimCexp_2 Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (elimCexp_2 Λ h a)) ∧
      ∀ (σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W →
        (∀ (u v : AlgebraicImpl) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, CorollariesCondition_187 σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def CorollariesCondition_226 : Prop :=
  WeierstrassCurvePeriodPairCondition_33 → WeierstrassCurveAlgebraicCondition_2 → WeierstrassCurveAlgebraicCondition → WeierstrassCurveAlgebraicCondition_3

def NumberFieldAlgebraicCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* AlgebraicImpl) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ ZModMatrixCondition W p →
      ∃ (K : IntermediateField ℚ AlgebraicImpl) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ MatrixZModCondition_5 A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, CorollariesCondition_187 σ (e a) (e (a ᵥ* g))

def CorollariesCondition_238 : Prop := NumberFieldWeierstrassCurveCondition_96 → NumberFieldAlgebraicCondition

def IntermediateFieldAlgebraicCondition_5 : Prop :=
  ∀ (K : IntermediateField ℚ AlgebraicImpl) (δ : AlgebraicImpl) (f : Polynomial AlgebraicImpl), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ AlgebraicImpl, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def CorollariesCondition_120 : Prop :=
  WeierstrassCurvePeriodPairCondition → PeriodPairLatticeCondition_20 → PeriodPairLatticeCondition_19 → NumberFieldAlgebraicCondition → IntermediateFieldAlgebraicCondition_5 →
    WeierstrassCurveAlgebraicCondition_3 → NumberFieldWeierstrassCurveCondition_80

end Corollaries.EllipticTranscendence.ToAffinePointTheory
