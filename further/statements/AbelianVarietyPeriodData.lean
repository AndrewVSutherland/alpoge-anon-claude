import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Uniform period data: for every dimension `g` and degree bound `d`, finitely many (at most `bound g d = (a d)^a`,
`a = ack 6 (g + 9)`) bounded pairs (Lie hull of the complex structure, Riemann form) occur in period coordinates of
`g`-dimensional abelian varieties over number fields `K` of degree at most `d`: for every embedding `K → ℂ` a period
lattice exists, and every period lattice has a period basis whose pair lies in the set.
Proved in the source as `TorsionPoints.uniformPeriodData` (project 01). -/

namespace AbelianVarietyPeriodData

section

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S]

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type := Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def IsPeriodLattice (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.dimension → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.Point σ)) (U : _) (t : Fin A.dimension → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety

end

noncomputable section

section

open Module Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Small {κ ι : Type} (X : ℕ) (S : Set (Matrix κ ι ℤ)) : Prop := S ⊆ AddSubgroup.closure {a ∈ S | ∀ i j, |a i j| ≤ X}

def lieHull (j : Matrix ι ι ℝ) : LieSubalgebra ℚ (Matrix ι ι ℚ) :=
  sInf {𝔥 | j ∈ Submodule.span ℝ ((fun a : Matrix ι ι ℚ => a.map (Rat.cast : ℚ → ℝ)) '' 𝔥)}

def IsRiemannForm (j : Matrix ι ι ℝ) (E : Matrix ι ι ℤ) : Prop := Eᵀ = -E ∧ (jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef

def Datum (X : ℕ) (x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ) : Prop :=
  Small X {a | a.map (Int.cast : ℤ → ℚ) ∈ x.1} ∧ (∀ i j, |x.2 i j| ≤ X) ∧ x.2.det ≤ X

def IsPeriodBasis {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (P : Matrix (Fin g) ι ℂ) (j : Matrix ι ι ℝ) : Prop :=
  (Function.Bijective fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∧
    (∀ z, z ∈ Λ ↔ ∃ m : ι → ℤ, z = P *ᵥ fun i => (m i : ℂ)) ∧ P * j.map Complex.ofReal = Complex.I • P

end

section

open CategoryTheory AlgebraicGeometry MonObj NumberField Module

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev Matrix2g (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

def UniformPeriodData : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (Matrix2g g ℚ) × Matrix2g g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, Datum (bound g d) x) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g → ∀ σ,
    (∃ Λ, A.IsPeriodLattice σ Λ) ∧ ∀ Λ, A.IsPeriodLattice σ Λ → ∃ P j E, IsPeriodBasis Λ P j ∧ IsRiemannForm j E ∧ (lieHull j, E) ∈ S

end

def Statement : Prop := UniformPeriodData

end

end AbelianVarietyPeriodData
