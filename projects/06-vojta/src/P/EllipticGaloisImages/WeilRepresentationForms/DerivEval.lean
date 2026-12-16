module
public import P.EllipticGaloisImages.JInvariantRadicals.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

noncomputable def zModStdAddChar_3 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (zMod_12 X Y) * f Y

def ZModDetCondition_2 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (A : ℕ)
    (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  ∀ X, SummableExpCondition p A (F X) (fun k => c ((k : ℤ) - A) X) ∧
    (∀ m : ℤ, m < -(A : ℤ) → c m X = 0) ∧ ∀ m : ℤ, (m : ZMod p) ≠ -X.det → c m X = 0

def ModularGroupCondition (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  (∃ A c, ZModDetCondition_2 F A c) ∧
    ∀ X τ, F X (ModularGroup.S • τ) = zModStdAddChar_3 (fun Y => F Y τ) X

def MatrixZModCondition_2 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  ModularGroupCondition F ∧ ∃ (A d : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 < d ∧
    ZModDetCondition_2 F A c ∧ ∀ m X, ∃ z : ℤ, c m X = z / d

def CorollariesCondition_17 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) : Prop :=
  ∃ A c, ZModDetCondition_2 F A c ∧ ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ)

variable (p) in
noncomputable def submoduleMatrix_26 : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ {P | ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P}

variable (p) in
noncomputable def submoduleMatrix_27 : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ
    ({P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∧ P = Finsupp.single (m, X) 1} ∪
      {P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), P = Finsupp.single (m, X) 1 - Finsupp.single (m, -X) 1})

variable (p) in
abbrev MatrixZModCarrier : Type :=
  (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) ⧸ (submoduleMatrix_26 p ⊔ submoduleMatrix_27 p)

def ZModDetCondition_3 (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  (∀ X, SummableExpCondition p 0 (G X) (fun m => g m X)) ∧
    (∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) ∧
    ∀ X τ, G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zMod_12 X Y) * G Y τ)

def MvPolynomialAevalCondition_4 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ) : Prop :=
  ∀ G g, ZModDetCondition_3 G g → HasSum (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
    (elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ gMemIdeal.2 gMemIdeal.1 : ℂ) * g gMemIdeal.1 gMemIdeal.2) 0

noncomputable def matrixInlIdentity (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (lam (Finsupp.single (m, X) 1) : ℂ)

def rangeToNat (A : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (n : ℤ) : ℂ :=
  ∑ X, ∑ m ∈ Finset.range ((n * p + A).toNat + 1), c (n * p - m) X * g m X

noncomputable def zModStdAddChar_5 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    φ !![Y 0 0, v 0; Y 1 0, v 1] * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

noncomputable def zModMatrix_2
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    ZMod.stdAddChar (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det) *
      MvPolynomial.aeval (fun lieLeNorm : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
        periodPair_2 lieLeNorm.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec lieLeNorm.2.1) τ) f
  else 0

noncomputable def corollariesInProof_23
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  zModStdAddChar_5 (fun Y => zModMatrix_2 f Y₀ k Y τ) X

noncomputable def derivEval (P : Polynomial ℂ) (τ : ℍ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * deriv (fun z : ℂ => P.eval (modularFormDiscriminant (ofComplex z))) (τ : ℂ)

end Corollaries
