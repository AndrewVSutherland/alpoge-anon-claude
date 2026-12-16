import P.ShafarevichVarieties.GeneralTypeCase.IsSmooth
import P.ShafarevichVarieties.GeneralTypeCase.Regular

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.BirationalCase

variable {N : ℕ} {K : Type} [Field K]

def IsFunctionField (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def IsSmoothIsSaturatedCondition (n d : ℕ) [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → GT.GeneralType K R) ∧
      ∀ v ∉ S, IsSmoothMoveCondition n (v.valuation K).valuationSubring I

def Birational (L : Type) [Field L] [Algebra K L] (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra L R) (x x' : Fin N → R), IsFunctionField (I.map (map (algebraMap K L))) x ∧
    IsFunctionField (J.map (map (algebraMap K L))) x'

def SzpiroImpl : Prop := ∀ N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), IsSmoothIsSaturatedCondition n d S I →
    ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
      (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) L), finrank ℚ L ≤ c ∧
      IsFunctionField (I.map (map (algebraMap K L))) x ∧ IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧
      aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Height.logHeight₁ (χ.coeff α) ≤ c * SmoothHypersurfaces.EffectiveCase.cond S

def NumberFieldHeightOneSpectrum : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsSmoothIsSaturatedCondition n d S I → ∃ J ∈ T, Birational (AlgebraicClosure K) I J

def NumberFieldHeightOneSpectrum_2 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsSmoothIsSaturatedCondition n d S I → ∃ J ∈ T, Birational K I J

end ProjectiveVarieties.BirationalCase
