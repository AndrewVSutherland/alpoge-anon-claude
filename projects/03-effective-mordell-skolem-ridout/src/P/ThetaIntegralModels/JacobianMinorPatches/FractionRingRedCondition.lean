module
public import P.ThetaNullHeights.PDerivationLifts.ConeCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.Split

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition

open MvPolynomial PDerivationLifts Matrix Arithmetic.CharZeroOpensCondition MinorPatches

def algebraMapMinor {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : GenData F B) (ι : E → F.carrierInProof_4) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.expBound a)

def MatrixDetCondition_20 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : GenData F B), 0 < g → ∀ I : Fin g → F.carrierInProof_4,
      (Matrix.of fun i a => algebraMapMinor π id (I i) a).det = algebraMap R B (F.minor I)

def FrameMemberCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : GenData F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.partDerivative f).part i b)

def RedDenCondition : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : OpenFrameMemberRedData R K g) (ι : E → F.carrierInProof_4) (Λ : RedData R E Θ g) (k : Type) [Field k]
    (ρ : F.NumberFieldFinrankCondition k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : RedAlgebraAlgebraMapEqData ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → MinorMatrixCondition F ι Λ →
      ∃ c : ModelBaseDimRedData P.cardIdentity Λ, c.η = algebraMapMinor P.patch ι

def RedCondition : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (ι : E → F.carrierInProof_4) (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : RedAlgebraAlgebraMapEqData ρ h T)
    (P' : RedAlgebraAlgebraMapEqData ρ h' T') (φ : P.cardIdentity.ModelOnBaseAlgebraMapRedData P'.cardIdentity) (e : E),
      φ.matrix *ᵥ (fun i => φ.mvPolynomialInProof_36 (P.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e i))) =
        fun i => P'.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P'.patch ι e i)

def FractionRingRedCondition : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (ι : E → F.carrierInProof_4) (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k) (h : R)
    (P : RedAlgebraAlgebraMapEqData ρ h (FractionRing ρ.Red)) (Γ : P.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun),
    (letI := P.algebra; ScaleAlgebraMapCondition_2 (𝒟 := P.subgroupGtArithmeticAction) Γ) → F.naturalInProof_5 = 1 →
    ∀ (t : kˣ) (φ : P.cardIdentity.ModelRedGradeData Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.mvPolynomialInProof_36 (P.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e i))) =
        fun i => (t : k) • P.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e i)

end Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition
