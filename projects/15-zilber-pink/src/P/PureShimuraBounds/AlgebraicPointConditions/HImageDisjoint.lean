import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.Dt Matrix MvPolynomial
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open MixedSiegelBounds (MvPolynomialUnivCondition)
open SiegelModularVarieties.F (isHomogeneousIdentity)

section
variable {D E : Dt} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def fromBlocksIdentity {R : Type} (p : Fin j → MatrixMvPolynomialCondition D.n R) : MatrixMvPolynomialCondition E.n R := fun k => p (e.symm k).1 (e.symm k).2
def submoduleInProof_12 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (fromBlocksIdentity e x) *ᵥ fromBlocksIdentity e y = fromBlocksIdentity e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, fromBlocksIdentity e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = fromBlocksIdentity e fun _ => D.y₀
def mvPolynomialPolynomial_3 (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (z : MatrixMvPolynomialCondition E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ)
abbrev submoduleInProof_32 (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) W
abbrev zilberPinkConjectureEqToL (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : ℕ := SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W
abbrev differentiableOnGtEval (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : ℤ := SiegelModularVarieties.F.defect D.X (isHomogeneousIdentity θ) D.subMembershipSubalgebra W
def MvPolynomialUnivCondition_2 (d : ℕ) (V : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, SubfieldWittVectorCondition Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, submoduleInProof_32 D θ W → W ⊆ V → differentiableOnGtEval D θ W < differentiableOnGtEval D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def ClosedConditionDimCondition_3 (f : ℕ → ℕ) : Prop := ∀ d V, submoduleInProof_32 D θ V → MvPolynomialUnivCondition θ (zilberPinkConjectureEqToL D θ V) d V → MvPolynomialUnivCondition_2 D θ (f d) V
end
def rangeCast : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def evalGtIdentity (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def SubringSubmoduleCondition_2 (P : ∀ (D E : Dt) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.BaseBaseIsAlgebraicYData), Prop) : Prop :=
  ∀ D E j e C, submoduleInProof_12 e → P D E j e C

def submoduleBinaryPolynomial : Prop := ∀ (D : Dt) j, ∃ (E : Dt) (e : Fin j × Fin D.n ≃ Fin E.n), submoduleInProof_12 e ∧ ∀ R, mvPowerSeries_3 D R → j ≤ R → mvPowerSeries_3 E (R * R)
def ModelAlgebraicNumbersCondition : Prop := SubringSubmoduleCondition_2 fun D E _ e C => (∃ 𝒯, SiegelModularVarieties.F.ModelInProof E.X (mvPolynomialPolynomial_3 e (C.θ 3)) 𝒯) ∧ SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 (mvPolynomialPolynomial_3 e (C.θ 3)) SiegelModularVarieties.F.AlgebraicNumbersImpl E.X ∧
  (∀ W, AdelicGaloisAction.submoduleResidueField E 3 W ↔ SiegelModularVarieties.F.ClosedImpl E.X (isHomogeneousIdentity (mvPolynomialPolynomial_3 e (C.θ 3))) W) ∧
  ∀ p q, fromBlocksIdentity e q ∈ fixedFieldMemIcc (E.subMembership 3) {fromBlocksIdentity e p} ↔ ∀ i, q i ∈ fixedFieldMemIcc (D.subMembership 3) {p i}
def LieFinrankCondition : Prop := SubringSubmoduleCondition_2 fun D E j e _ => ∀ U y₀ (p : Fin j → MatrixMvPolynomialCondition D.n ℝ), D.SubSubmoduleCondition U y₀ → (∀ i, p i ∈ D.submoduleSubmodule U y₀) →
  E.sd (fromBlocksIdentity e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.subDep (p i)) (p i))
def SubringSubCondition_3 : Prop := SubringSubmoduleCondition_2 fun D E j e C => ∀ V (p : Fin j → MatrixMvPolynomialCondition D.n ℝ) (k : ℕ), submoduleInProof_32 D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.SubSubmoduleCondition U y → V ⊆ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) → k ≤ D.minpolyIdentity U y) →
  (∀ q : Fin j → MatrixMvPolynomialCondition D.n ℝ, (∀ i, q i ∈ V) → fromBlocksIdentity e q ∈ E.lieMvPolynomial (fromBlocksIdentity e p)) → j * k ≤ E.sd (fromBlocksIdentity e p)
def SubfieldSubringCondition : Prop := SubringSubmoduleCondition_2 fun D E j e C => ∀ (W : Fin j → Set (MatrixMvPolynomialCondition D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, submoduleInProof_32 D (C.θ 3) (W i)) → ∃ p : Fin j → MatrixMvPolynomialCondition D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ SiegelModularVarieties.F.detLog D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → MatrixMvPolynomialCondition D.n ℝ, (∀ i, q i ∈ W i) → fromBlocksIdentity e q ∈ SiegelModularVarieties.F.detLog E.X (mvPolynomialPolynomial_3 e (C.θ 3)) K (fromBlocksIdentity e p)) ∧
    ∑ i, zilberPinkConjectureEqToL D (C.θ 3) (W i) ≤ zilberPinkConjectureEqToL E (mvPolynomialPolynomial_3 e (C.θ 3)) (SiegelModularVarieties.F.detLog E.X (mvPolynomialPolynomial_3 e (C.θ 3)) K (fromBlocksIdentity e p))
def SubringContainsSpecialLinear_3 : Prop := ∀ (κ : Type) [Fintype κ] v d j R, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (evalGtIdentity (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ SubfieldWittVectorCondition rangeCast (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, SiegelModularVarieties.F.ModelInProof X θ 𝒯 → SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) V → SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) V = v →
      MvPolynomialUnivCondition θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def hImageDisjoint : Prop := SubringSubmoduleCondition_2 fun D E j e C => ∀ μ R V Z, ContainsSpecialLinearImpl R → C.r 3 ^ j ≤ R → μ + D.n < j → submoduleInProof_32 D (C.θ 3) V →
  SiegelModularVarieties.F.ClosedImpl E.X (isHomogeneousIdentity (mvPolynomialPolynomial_3 e (C.θ 3))) Z → (∀ q : Fin j → MatrixMvPolynomialCondition D.n ℝ, (∀ i, q i ∈ V) → fromBlocksIdentity e q ∈ Z) →
  (∀ W ⊆ Z, submoduleInProof_32 E (mvPolynomialPolynomial_3 e (C.θ 3)) W → zilberPinkConjectureEqToL E (mvPolynomialPolynomial_3 e (C.θ 3)) W ≤ μ + j * zilberPinkConjectureEqToL D (C.θ 3) V) →
  NcardDimCondition E (mvPolynomialPolynomial_3 e (C.θ 3)) Set.univ R Z → MvPolynomialUnivCondition_2 D (C.θ 3) (A 1 R) V
def SubringContainsSpecialLinear_4 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b f, ContainsSpecialLinearImpl b → C.r 3 ≤ b → MvPolynomialUnivCondition (C.θ 3) (zilberPinkConjectureEqToL D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → ClosedConditionDimCondition_3 D (C.θ 3) f → ∀ δ V, MvPolynomialEvalCondition_5 D.X (C.θ 3) Set.univ δ V →
    NcardDimCondition D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def OneCardCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b (c : ℕ → ℕ), ContainsSpecialLinearImpl b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, GaloisActionOnPoints.BsImpl 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, MvPolynomialEvalCondition_5 D.X (C.θ 3) Set.univ δ V → NcardDimCondition D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ pts D.L, D.y₀ ∈ hermitianDomain D.L J →
  ∀ Γ, Index D.L J Γ b → OptimalBound D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def PolynomialMonotoneConditionCondition : Prop := ZilberPink → ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ ClosedConditionDimCondition_3 D (C.θ 3) f
def HImageDisjointCondition_4 : Prop := submoduleBinaryPolynomial → ModelAlgebraicNumbersCondition → SubringContainsSpecialLinear_3 → hImageDisjoint → PolynomialMonotoneConditionCondition
def ModelSpecCondition_4 : Prop := PolynomialMonotoneConditionCondition → SubringContainsSpecialLinear_4 → OneCardCondition → ZilberPink → SubgroupPtsCondition_2
def HImageDisjointAckConditionCondition_2 : Prop := ∀ F S, SubringLamCondition F S → ∀ D R, mvPowerSeries_3 D R → ClosedConditionDimCondition_3 D ((S.C D).θ 3) fun d => casesZero F (d + R)
def HImageDisjointAckConditionCondition_3 : Prop := submoduleBinaryPolynomial → ModelAlgebraicNumbersCondition → SubringContainsSpecialLinear_3 → hImageDisjoint → ToRCondition → ContainsSpecialLinearCondition_15 → HImageDisjointAckConditionCondition_2
def HImageDisjointAckConditionCondition : Prop := HImageDisjointAckConditionCondition_2 → SubringContainsSpecialLinear_4 → OneCardCondition → ∀ F S, SubringLamCondition F S → EffectiveBound

end PureShimuraBounds.U
