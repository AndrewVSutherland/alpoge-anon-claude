module
public import P.SmallPlaneModels.BranchClasses.BranchDenom

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

def ValuationSubringNeZeroUnitGermData.castAddEqV (g : ℕ) (hg : 2 ≤ g) : ValuationSubringNeZeroUnitGermData g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev BasisBranchData.inlTwoLe (s : BasisBranchData) (c : Fin (branchInProof s.σ.g 4)) : BranchCarrierCarrier s.σ.g :=
  .inl ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, c⟩

structure PivotLineConeClassesData (s : BasisBranchData) (φ : Type) extends LinesBranchData s φ where
  pivot : Fin (branchInProof s.σ.g 4)
  line : φ → Fin (branchInProof s.σ.g 4) → s.ArithmeticCarrierCarrier
  coneInProof_12 : ∀ f l, line f l ∈ lines f
  eeInProof : φ → Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2
  contDiffEqFderiv : φ → Fin (branchInProof s.σ.g 4) → Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2
  hAddIdentity_4 : ∀ f l c i, (contDiffEqFderiv f l c i : ℕ) = eeInProof f l i + if i = s.inlTwoLe c then 1 else 0
  index : φ → Fin (branchInProof s.σ.g 4) → ℕ

structure BaseClassesClassesData (s : BasisBranchData) (φ : Type) (R : Type) [CommRing R] where
  base : CoreBranchComputableGtBranchData s R
  classes : PadicValNatData s φ R
  θ : φ → Fin (branchInProof s.σ.g 4) → R
  M : φ → Fin (branchInProof s.σ.g 4) → R

namespace BaseClassesClassesData

variable {s : BasisBranchData} {φ R S : Type} [CommRing R] [CommRing S] (t : BaseClassesClassesData s φ R)

def toFunAdditive (f : R →+* S) : BaseClassesClassesData s φ S where
  base := t.base.toFunAdditive f
  classes := t.classes.toFunAdditive f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure LeadingDenominatorCondition (c : PivotLineConeClassesData s φ) : Prop where
  base : t.base.LeadingDenominatorCondition
  classes : t.classes.LeadingDenominatorCondition c.toLinesBranchData t.base
  hClassesEqOne : ∀ f, t.classes.scale f (.inr true) = 1
  hClassesEqBase : ∀ f a, t.θ f a * t.classes.scale f (s.inlTwoLe a) = t.base.computableGt_4 ^ (8 * c.ε f)
  hLe_32 : ∀ f (i : BranchCarrier s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.computableGt_4 ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.contDiffEqFderiv f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.inlTwoLe a) else 0

def cardLeN (c : PivotLineConeClassesData s φ) (f : φ) : Set R :=
  t.classes.cardLeN c.toLinesBranchData t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def finInf (c : PivotLineConeClassesData s φ) (f : φ) : R := t.base.hSizeLeN * t.base.computableGt_4 ^ c.ε f

end BaseClassesClassesData

end Arithmetic.CurveReduction
