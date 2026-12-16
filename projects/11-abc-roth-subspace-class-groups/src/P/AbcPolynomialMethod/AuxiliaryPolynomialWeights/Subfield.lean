import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExplicitBoundsCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def inrInl_36 (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier_3 N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def wittVectorSubfield_11 (M : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p) :=
  Ring.inverse ((M : WittVector p (ResidueGeometry.PrimeFieldClosure p)) ^ matrixZModEqProd N q t)

def subfieldInProof_67 (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
        explicitBounds_10 N q t + 1)
      (wittVectorSubfield_11 p N q t M * a b) * aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i)

def subfieldInProof_77 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) :=
  Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) fun k =>
      aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.u g k, i) ^ matrixZModEqProd N q t *
        subfieldInProof_67 p N q d t M i g a k).toRingHom
    (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N (matrixWittVector_2 p N q d σ B i g))

def subfieldInProof_66 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
      InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1)
      (matrixWittVector_2 p N q d σ B i g j k * wittVectorSubfield_11 p N q t M) *
    ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_3 N q d × Fin d =>
        explicitBounds_10 N q t + 1)
      (a b) * aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (inrInl_36 N q d g k b, i)

def subfieldInProof_76 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) :=
  Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1)
      (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))).toRingHom
    (subfieldInProof_66 p N q d t σ B M i g a)
end

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
