import P.CurvesOverFunctionFields.PlacesAndReductionData.Size
import P.CurvesOverFunctionFields.PlacesAndReductionData.NodeCondition
import P.CurvesOverFunctionFields.PlacesAndReductionData.DegreeBoundCondition

noncomputable section

namespace Arithmetic.ModuliHeights

open FunctionFieldCurves FieldOfModuli IntermediateField
open scoped NNReal

def FrameTopSideSideData : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ genusImpl Ω F → DerivationCondition_5 X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ (b : FieldPointAbsoluteValueStrictData L t) (p : ℝ), EtaleCoordinatesTopIdentityCondition L X b.1 p →
      detNeSingle b.1 P N c ≤ w * (logLeNatAbs (integralIdentity Ω (sSupInProof X 2 b.1) e) - p)) ∧
    GenusExtCondition X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : MvPolynomialDenCondition L F' t, C.X = X' → ε * C.isNonarchimedeanFactorial ≤ ht L t i P - ht L t i N

def ContainsSpecialLinearImpl : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F), 2 ≤ genusImpl Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    GenusExtCondition X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : MvPolynomialDenCondition L F' t, C.X = X' → ht L t i χ ≤ c * C.isNonarchimedeanFactorial

def PrimeCharPCondition : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F],
  2 ≤ genusImpl Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (intermediateFieldInProof_59 k Ω F) Ω) F₀)
    (_ : IrreducibleSubmoduleCondition (algebraicClosure (intermediateFieldInProof_59 k Ω F) Ω) F₀) (j : F₀ →+* F),
      AlgebraMapSubmoduleCondition (algebraMap (algebraicClosure (intermediateFieldInProof_59 k Ω F) Ω) Ω) j

structure UltrafilterTendstoTendstoCharZero (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * genusImpl Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, AbsoluteValueCastCondition F σ
  normLePadicAlgCl : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def DerivationGenusCondition (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), UltrafilterTendstoTendstoCharZero k Ω F x δ → 10 ^ 20 ≤ genusImpl Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure ValuationSubringConstAlgebraMapData (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def padicAlgCl_2 (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def FrameLinearIndependentCondition : Prop := DerivationGenusCondition fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), DerivationCondition_5 X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), ValuationSubringConstAlgebraMapData k O z →
      ∃ (t : K) (L : Subfield Ω) (b : FieldPointAbsoluteValueStrictData L (algebraMap K Ω t)), t ∈ O ∧ ElimInrCondition L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ padicAlgCl_2 δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : FieldPointAbsoluteValueStrictData L (algebraMap K Ω t), b.MatrixAlgCondition σ b' ∧ EtaleCoordinatesTopIdentityCondition L X b'.1
          (logLeNatAbs (integralIdentity Ω (sSupInProof X 2 b'.1) e) - logLeNatAbs (b'.1 (J / algebraMap K Ω (padicAlgCl_2 δ t z))))

def UnivFilterCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F),
  3 ≤ genusImpl Ω F → DerivationCondition_5 X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), ElimInrCondition L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : IrreducibleSubmoduleCondition Ω' F') (C : MvPolynomialDenCondition L F' t)
      (j : F →+* F'), AlgebraMapSubmoduleCondition i j ∧ C.X.x = j X.x

def RegularImpl : Prop := DerivationGenusCondition fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), ValuationSubringConstAlgebraMapData k O z →
    ∃ t ∈ O, padicAlgCl_2 δ t z ≠ 0 ∧ f / padicAlgCl_2 δ t z ^ n ∈ O ∧ ∀ i, x i * (f / padicAlgCl_2 δ t z ^ n) ∈ O

def GenusTrdegCondition_2 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (r : ℕ),
  r + 4 = 3 * genusImpl Ω F → Algebra.trdeg k (intermediateFieldInProof_59 k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (intermediateFieldInProof_59 k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : IrreducibleSubmoduleCondition Ω₀ F₀) (x : Fin (r + 1) → intermediateFieldInProof_59 k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        UltrafilterTendstoTendstoCharZero k Ω₀ F₀ x δ

end Arithmetic.ModuliHeights
