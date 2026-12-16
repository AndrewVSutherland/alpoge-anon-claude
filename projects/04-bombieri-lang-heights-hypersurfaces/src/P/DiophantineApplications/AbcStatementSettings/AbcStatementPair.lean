module
public import P.DiophantineApplications.AbcStatementSettings.Point

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial

def isLtAlgebraMap {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def ExteriorPowerMultiCondition {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => aevalEqPolynomial j (v i)).det

namespace SchemeToBaseSpecToBaseData

variable {k : Type} [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)

instance instCharZeroAdjoinRoot : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def isHomogeneousEqEval_2 (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  isLtAlgebraMap V.M θ fun i => V.coord i / V.coord 0

theorem oneIdentity_339 (θ : 𝓞 k) : V.isHomogeneousEqEval_2 θ 0 = 1 := by
  simp [isHomogeneousEqEval_2, isLtAlgebraMap, div_self (V.coordNeZero 0)]

theorem valueNeZero_170 (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.isHomogeneousEqEval_2 θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.coordNeZero _) (V.coordNeZero 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def SupportChartCondition (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.chartImpl ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.isHomogeneousEqEval_2 θ i / V.isHomogeneousEqEval_2 θ j) g

def RegAtSupportCondition (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ RegAt x u ∧ ∀ f : V.K, RegAt x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    RegAt x (f * u⁻¹)

structure ModelMvPolynomialDualIsHomogeneous (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  hValueNeZero_7 : θ ≠ 0
  hIntermediateFieldEqTop_2 : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  hIntermediateFieldEqTop_3 : IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) = ⊤
  aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  valuationIff_16 : ∀ j, V.SupportChartCondition θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.SupportChartCondition θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.isHomogeneousEqEval_2 θ) (g j) ≠ 0

variable {V}

noncomputable def ModelMvPolynomialDualIsHomogeneous.abcStatementPair {D : V.X.IdealSheafData} (d : V.ModelMvPolynomialDualIsHomogeneous D) : AbcStatement.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.isHomogeneousEqEval_2 d.θ
  x_zero := V.oneIdentity_339 d.θ
  x_ne := V.valueNeZero_170 d.θ d.hValueNeZero_7
  hIntermediateFieldEqTop := d.hIntermediateFieldEqTop_3
  n := V.dim
  aevalEqPolynomial := d.aevalEqPolynomial
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end SchemeToBaseSpecToBaseData

end Arithmetic.V.SchemeSetting
