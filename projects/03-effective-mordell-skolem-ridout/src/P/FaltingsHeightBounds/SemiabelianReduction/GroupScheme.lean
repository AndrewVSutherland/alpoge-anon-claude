import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.SmoothModelIsProperCondition
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Arithmetic.AbelianHeights.Dual Module

abbrev GroupScheme (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev baseChangeImpl {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : GroupScheme R) : GroupScheme S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def splitTorus (R : Type) [CommRing R] (r : ℕ) : GroupScheme R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def IsTorus (T : GroupScheme k) : Prop :=
  ∃ r, Nonempty (baseChangeImpl (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus _ r)

def IsSemiabelian (G : GroupScheme k) : Prop := ∃ (T : GroupScheme k) (B : AbelianVariety k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def HasSemiabelianComponent (G : GroupScheme k) : Prop :=
  ∃ (G₀ : GroupScheme k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ IsSemiabelian G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def MeasureMassUnivIntegrableData (𝒩 : SmoothModel A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ baseChangeImpl (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.generic

def HasSemiabelianReduction (𝒩 : SmoothModel A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), MeasureMassUnivIntegrableData 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    HasSemiabelianComponent (baseChangeImpl e (.mk (Over.mk 𝒩.hom)))

def normLeEval [NumberField k] (m : TopFormModel k A.functionField A.dim) : Set ℝ := {H |
  Eventually k A.functionField fun L' K' _ _ _ _ _ => DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H}

def sInfInProof_2 [NumberField k] (m : TopFormModel k A.functionField A.dim) : ℝ := sInf (normLeEval m)

def AbelianVarietySmoothModelCondition : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety k)
  (𝒩 : SmoothModel A R), 𝒩.IsNeronInProof → ∃! law, MeasureMassUnivIntegrableData 𝒩 law

def NumberFieldAbelianVarietyCondition_6 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (𝒩 : SmoothModel A (𝓞 K)),
  HasSemiabelianReduction 𝒩 → SmoothPlaces.SurjectiveLocallyQuasiFinite 𝒩

def DegreeIsStable : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim) (b : K →+* L) (A' : AbelianVariety L)
  [Algebra A.functionField A'.functionField], m.Regular →
  IsCompositum b (algebraMap K _) (algebraMap L _) (algebraMap A.functionField A'.functionField) →
    ∀ 𝒢 𝒩 : SmoothModel A' (𝓞 L), HasSemiabelianReduction 𝒢 → 𝒩.IsNeronInProof ∨ 𝒩 = 𝒢 →
      ∀ H, DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L A'.functionField)) H ↔ sInfInProof_2 m ≤ H

def StableHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IntermediateFieldAlgebraicClosure_21 C fun _ _ _ _ m H => IsGLB (normLeEval m) (sInfInProof_2 m) ∧ sInfInProof_2 m ≤ H

def SlopeSharp : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : TopFormModel K A.functionField A.dim), A.dim = g ∧ (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) ∧ m.Regular ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < sInfInProof_2 m

def SplitToriAbelianSemiabelian : Prop := ∀ (k : Type) [Field k], (∀ r, IsSemiabelian (splitTorus k r)) ∧
  ∀ B : AbelianVariety k, IsSemiabelian (.mk B.toOver)

def IntermediateFieldAlgebraicClosure : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety K)
  (𝒩 : SmoothModel A (𝓞 K)), A.dim = g ∧ 𝒩.IsNeronInProof ∧ HasSemiabelianReduction 𝒩

end Arithmetic.AbelianHeights.Semiabelian
