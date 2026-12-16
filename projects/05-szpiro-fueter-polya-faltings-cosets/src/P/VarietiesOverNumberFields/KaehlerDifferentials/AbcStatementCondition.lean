module
public import P.DiophantineApplications.AbcStatementSettings.AbcStatementPair

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial SchemeToBaseSpecToBaseData

def NumberFieldIntermediateField_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def NumberFieldIntermediateField_21 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) = ⊤

def RankDimCondition_2 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k), Module.rank V.K Ω[V.K⁄k] = V.dim

def NumberFieldCharZeroCondition_9 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def NumberFieldCharZeroCondition : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, ExteriorPowerMultiCondition aevalEqPolynomial E ∧ Function.Injective E

def NumberFieldIntermediateField_20 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.isHomogeneousEqEval_2 θ i / V.isHomogeneousEqEval_2 θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def PrimeSpectrumAdjoinCondition : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.chartImpl b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      RegAt x y

def NumberFieldIdealSheafDataCondition_16 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (d : V.ModelMvPolynomialDualIsHomogeneous D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.abcStatementPair.chart j)),
    ∃ x ∈ (V.chartImpl ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.abcStatementPair.ChartAsIdealCondition j q y ↔ RegAt x y

def ArithmeticSchemeSettingCondition_21 : Prop := NumberFieldIntermediateField_20 → PrimeSpectrumAdjoinCondition → NumberFieldIdealSheafDataCondition_16

def OpensIsClosedCondition : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def DimPresheafCondition_2 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def NumberFieldIsClosedCondition_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    IsRegularParameterSystem (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def KaehlerDifferentialAlgebraMap : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def NumberFieldIsClosedCondition_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    IsRegularParameterSystem (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.PresheafStalkCondition_2 x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def ArithmeticSchemeSettingCondition_20 : Prop :=
  DimPresheafCondition_2 → NumberFieldIsClosedCondition_2 → KaehlerDifferentialAlgebraMap → NumberFieldIsClosedCondition_3

def NumberFieldIdealSheafDataCondition_24 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.ChartAffineOpensCondition D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.chartImpl b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, RegAt x (c τ)) ∧ (∀ τ i, V.RegAtSupportCondition D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def ArithmeticSchemeSettingCondition_26 : Prop := NumberFieldIsClosedCondition_3 → NumberFieldIdealSheafDataCondition_24

def NumberFieldIdealSheafDataCondition_7 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (d : V.ModelMvPolynomialDualIsHomogeneous D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), ExteriorPowerMultiCondition d.aevalEqPolynomial E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.ChartAffineOpensCondition D a ω →
    d.abcStatementPair.AevalConditionMatrixDetCondition 1 a (E ω)

def ArithmeticSchemeSettingCondition_16 : Prop :=
  NumberFieldIdealSheafDataCondition_16 → OpensIsClosedCondition → NumberFieldIdealSheafDataCondition_24 → NumberFieldIdealSheafDataCondition_7

def NumberFieldIdealSheafDataCondition_10 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.AevalIdentityMatrixDependent D G ∧
      ∀ b, x ∈ (V.chartImpl b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def NumberFieldIdealSheafDataCondition_14 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.AevalIdentityMatrixDependent D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.SupportChartCondition θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (isLtAlgebraMap V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def NumberFieldIdealSheafDataCondition_17 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.SupportChartCondition θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.SupportChartCondition θ D G → G ∈ Ideal.span (Set.range g)

def NumberFieldIdealSheafDataCondition_12 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → Nonempty (V.ModelMvPolynomialDualIsHomogeneous D)

def ArithmeticSchemeSettingCondition_30 : Prop :=
  NumberFieldIntermediateField_5 → NumberFieldIntermediateField_21 → RankDimCondition_2 → NumberFieldCharZeroCondition_9 →
    NumberFieldIdealSheafDataCondition_10 → NumberFieldIdealSheafDataCondition_14 → NumberFieldIdealSheafDataCondition_17 → NumberFieldIdealSheafDataCondition_12

def NumberFieldIdealSheafDataCondition_22 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (d : V.ModelMvPolynomialDualIsHomogeneous D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.AevalIdentityMatrixDependent D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.abcStatementPair.heightOneSpectrumValuation (isLtAlgebraMap V.M d.θ y) ≤
        V.heightOneSpectrumLog D y + C

def ArithmeticSchemeSettingCondition_31 : Prop := NumberFieldIdealSheafDataCondition_14 → NumberFieldIdealSheafDataCondition_22

def NumberFieldIdealSheafDataCondition_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PointImpl F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → PresheafStalkCondition P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.AevalIdentityMatrixDependent D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def ArithmeticSchemeSettingCondition_29 : Prop := NumberFieldIdealSheafDataCondition_10 → NumberFieldIdealSheafDataCondition_4

def DimPointCondition : Prop :=
  ∃ V : SchemeToBaseSpecToBaseData ℚ, V.dim = 1 ∧ Nonempty (V.PointImpl ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.ChartAffineOpensCondition ⊤ 2 ω

def NumberFieldHeightCondition_9 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (isLtAlgebraMap M θ y) ≤ Height.logHeight y + C * finrank k F

def NumberFieldSubalgebraCondition_21 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, RegAt x a

def NumberFieldSubalgebraCondition_14 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PointImpl F),
    (∀ a ∈ A, RegAt P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def NumberFieldIdealSheafDataCondition_19 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (d : V.ModelMvPolynomialDualIsHomogeneous D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.ChartAffineOpensCondition D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.PointImpl F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), PresheafStalkCondition P V.coord y → PresheafStalkCondition P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.abcStatementPair.heightOneSpectrumValuation (isLtAlgebraMap V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (isLtAlgebraMap V.M d.θ y) / finrank k F) + C

def AbcStatementCondition_4 : Prop :=
  RankDimCondition_2 → NumberFieldCharZeroCondition → NumberFieldIdealSheafDataCondition_7 → NumberFieldSubalgebraCondition_21 →
    NumberFieldSubalgebraCondition_14 → AbcStatement.PairCondition_3 → NumberFieldIdealSheafDataCondition_19

end Arithmetic.V.SchemeSetting
