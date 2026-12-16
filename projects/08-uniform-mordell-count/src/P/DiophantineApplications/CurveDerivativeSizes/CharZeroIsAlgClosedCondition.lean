module
public import P.DiophantineApplications.FunctionSizeBounds.MvPolynomialAevalCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial

def PowerSeriesCoeffCondition_8 : Prop := ∀ (R : Type) [CommRing R] (D : ℕ) (f : PowerSeries R) (P Q : R[X]), Q.coeff 0 = 1 →
  (∀ n < 2 * D, PowerSeries.coeff n ((Q : PowerSeries R) * f) = P.coeff n) →
    let M : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) R := Matrix.of fun r c =>
      (Sum.elim (fun i : Fin D => X ^ (i : ℕ) * Q) (fun i : Fin D => X ^ (i : ℕ) * P) r).coeff
        (Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) c)
    (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = M.det ∨
      (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = -M.det

def CharZeroDerivationCondition_40 : Prop := ∀ (k k₀ : Type) [Field k] [CharZero k] [Field k₀] [Algebra k k₀] (g : ℕ)
  (D : Fin g → Derivation k k₀ k₀),
    (∀ f h : k₀, aevalIff_8 (fun a => D a) (f * h) = aevalIff_8 (fun a => D a) f * aevalIff_8 (fun a => D a) h) ∧
    (∀ f h : k₀, aevalIff_8 (fun a => D a) (f + h) = aevalIff_8 (fun a => D a) f + aevalIff_8 (fun a => D a) h) ∧
    ∀ c : k, aevalIff_8 (fun a => D a) (algebraMap k k₀ c) = PowerSeries.C (MvPolynomial.C (algebraMap k k₀ c))

def CharZeroMvPolynomialCondition_83 : Prop := ∀ (A : Type) [Field A] [CharZero A] (g : ℕ) (D : Fin g → A → A) (f : A) (m : ℕ),
  MvPolynomial.C ((m : A) + 1) * mvPolynomialInProof_576 D f (m + 1) = ∑ a, MvPolynomial.X a * mvPolynomialInProof_576 D (D a f) m

def CharZeroIsAlgebraicCondition_9 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (g : ℕ) (t : Fin g → L),
  (∀ j, t j ≠ 0) → ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range (arithmeticInProof_207 t))) (t j)

def DerivationValuationSubringCondition_6 : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (ψ : K →ₐ[k] L) (δ : Derivation k L L) (O : ValuationSubring L), (∀ f ∈ O, O.valuation (δ f) < 1) →
    ∀ s t : K, ChartAsIdealCondition k K (O.comap (ψ : K →+* L)) (s • KaehlerDifferential.D k K t) →
      O.valuation (ψ s * δ (ψ t)) < 1

def CharZeroRatFuncCondition_4 : Prop := ∀ (Ω L : Type) [Field Ω] [CharZero Ω] [Field L] [Algebra Ω L]
  [Algebra (RatFunc Ω) L] [IsScalarTower Ω (RatFunc Ω) L] [FiniteDimensional (RatFunc Ω) L] (δ : Derivation Ω L L),
    δ (algebraMap (RatFunc Ω) L RatFunc.X) = 1 → ∀ O : ValuationSubring L, (∀ c : Ω, algebraMap Ω L c ∈ O) →
      O.valuation (algebraMap (RatFunc Ω) L RatFunc.X)⁻¹ < 1 → ∀ f ∈ O, O.valuation (δ f) < 1

def ArithmeticCondition_277 : Prop :=
  Arithmetic.V.SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13 → Arithmetic.V.SpaceAnalyticAtCondition.CharZeroDerivationCondition_2 → CharZeroRatFuncCondition_4

def MvPolynomialIsHomogeneousCondition_47 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n → (mvPolynomialInProof_177 n v H₁ H₂).IsHomogeneous (n * n)

def MvPolynomialMvPolynomialCondition_12 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  (∀ c : k, MvPolynomialAevalCondition_16 (mvPolynomialInProof_177 n v H₁ H₂) (c • v)) ∧
    ∀ w : Fin g → k, MvPolynomialAevalCondition_16 H₁ w → MvPolynomialAevalCondition_16 H₂ w →
      MvPolynomialAevalCondition_16 (mvPolynomialInProof_177 n v H₁ H₂) w

def CharZeroIsAlgClosedCondition_70 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  (g n l : ℕ) (H : Fin l → MvPolynomial (Fin g) k) (W : Submodule k (Fin g → k)) (v : Fin g → k) (i₁ : Fin l),
    (∀ j, (H j).IsHomogeneous n) →
    (∀ y : Fin g → Ω, (∀ j, MvPolynomial.aeval y (H j) = 0) ↔ y ∈ submoduleInProof_222 Ω W) →
    MvPolynomial.eval v (H i₁) ≠ 0 →
    ∀ y : Fin g → Ω, (∀ κ, MvPolynomial.aeval y (mvPolynomialInProof_263 n v (H i₁) H κ) = 0) ↔
      y ∈ submoduleInProof_222 Ω (W ⊔ Submodule.span k {v})

def CharZeroIsAlgClosedCondition_102 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  (g N : ℕ) (R : MvPolynomial (Fin g) k) (l : Fin g → k), l ≠ 0 → R.IsHomogeneous N →
    (∀ w : Fin g → k, ∑ i, l i * w i = 0 → MvPolynomialAevalCondition_16 R w) →
    (∀ y : Fin g → Ω, MvPolynomial.aeval y R = 0 ↔
      y ∈ submoduleInProof_222 Ω (Submodule.span k {w : Fin g → k | ∑ i, l i * w i = 0})) →
    ∃ c : k, c ≠ 0 ∧ R = MvPolynomial.C c * (∑ i, MvPolynomial.C (l i) * MvPolynomial.X i) ^ N

end Arithmetic.CurveFunctionFields
