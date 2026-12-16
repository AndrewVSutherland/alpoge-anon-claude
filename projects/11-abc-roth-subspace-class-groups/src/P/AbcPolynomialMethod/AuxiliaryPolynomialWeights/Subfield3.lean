import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ArithmeticRothCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def inrInl_24 (g : InrCarrier_2 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier_2 N q d (kappa5 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def wittVectorSubfield_6 (M : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p) := Ring.inverse ((M : WittVector p
    (ResidueGeometry.PrimeFieldClosure p)) ^ kappa5 N t)

def subfieldInProof_43 (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p
    (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin (N + 1)) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) ×
      Fin d => kappa10 N q t + 1))
    (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrierCarrier.u g, i)) fun k =>
    ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) ×
        Fin d => kappa10 N q t + 1)
      (wittVectorSubfield_6 p N t M * a b) * aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrierCarrier.y' g k b, i)

def subfieldInProof_38 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (subfieldInProof_43 p N q d t M i g
      a)).toRingHom
    (Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => kappa10 N q t + 1)
        (aevalIdentitySucc p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1)))

def subfieldInProof_44 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_2 N q d
      (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (matrixWittVector p N q d σ B i g.1 j k * wittVectorSubfield_6 p N t M) *
    ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t)
        × Fin d => kappa10 N q t + 1)
      (a b) * aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (inrInl_24 N q d t g k b, i)

def subfieldInProof_45 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))).toRingHom
    (subfieldInProof_44 p N q d t σ B M i g a)
end

end ExplicitBounds.SubspaceTheorem
