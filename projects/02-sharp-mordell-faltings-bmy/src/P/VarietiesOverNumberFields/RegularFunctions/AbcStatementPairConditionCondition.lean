module
public import P.DiophantineApplications.AbcStatementSettings.Point

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module

def NumberFieldIdealSheafDataCondition_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.ChartAffineOpensCondition D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.PointImpl F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), SchemeToBaseSpecToBaseData.PresheafStalkCondition P V.coord y →
    SchemeToBaseSpecToBaseData.PresheafStalkCondition P ω z →
    Height.logHeight z / finrank k F ≤ V.heightOneSpectrumLog D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def AbcStatementPairConditionCondition_2 : Prop := AbcStatement.PairCondition_3 → NumberFieldIdealSheafDataCondition_2

end Arithmetic.V.SchemeSetting
