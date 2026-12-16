import P.ShafarevichVarieties.GeneralTypeCase.Smooth
import P.ShafarevichVarieties.GeneralTypeCase.Torsion

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase

namespace ProjectiveVarieties.GeneralTypeCase

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def Local (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def SameModel (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → Local K x O = Local K x' O

def Generate (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, GT.Regular D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ Local K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def Isomorphic (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), IsFunctionField I x ∧ IsFunctionField J x' ∧ SameModel K x x'

def IsCanonicallyPolarised (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate K n x ψ ∧ SameModel K x ψ

def IsMinimalSurface (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := IsGeneral 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → ∃ (r : ℕ) (ψ : Fin r → R), Generate K 2 x ψ

def IsRigid (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsCanonicallyPolarised n d I ∨ n = 2 ∧ IsMinimalSurface d I

def CountImpl : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (G (N + d + finrank ℚ K) * SmoothHypersurfaces.EffectiveCase.cond S) ∧
      ∀ I, IsRigid n d I → GoodOutside n S I → ∃ J ∈ T, Isomorphic I J

def MvPolynomialTermMonomialIhaCases : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsRigid n d I →
    (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → SmoothCase.IsSmoothMoveCondition n O I) → ∃ J ∈ s, Isomorphic I J

def CharZeroIdealCondition_2 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K)),
  0 < a → 0 < b → IdealMvPolynomialCutMoveData n d a b I → IsCanonicallyPolarised n d I

end ProjectiveVarieties.GeneralTypeCase
