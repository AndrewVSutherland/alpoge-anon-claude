module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl

open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm

def arithmeticBoundedDegree_2 (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def eNNReal_5 (G : ℕ → ℕ) : ℕ → ℕ := jump (jump^[3] G)

def eNNReal_15 (G : ℕ → ℕ) : ℕ → ℕ := (eNNReal_5 G)^[99]

def arithmeticBoundedDegree_3 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def arithmeticBoundedDegree (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (arithmeticBoundedDegree_2 d (arithmeticBoundedDegree_3 E g d Δ B) + 1) ^ (g + 1)

def eNNReal_13 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := arithmeticBoundedDegree (eNNReal_15 G) g d Δ B

def PairAlgebraicIndependentCondition_8 (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m 0 f),
    AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.heightOneSpectrumValuation y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.heightOneSpectrumValuation y ≤ B}.ncard ≤
        K g d Δ B

end Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl
