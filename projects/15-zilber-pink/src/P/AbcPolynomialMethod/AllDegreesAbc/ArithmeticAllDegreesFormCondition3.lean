import P.AbcPolynomialMethod.AllDegreesAbc.PrimeCoprimeCondition
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity inlInr_3 inlInr_14 supportMonomial_2 aevalIdentityInl_3 submoduleInProof_111 PrimeSubmoduleCondition PrimeRestrictSupportCondition)

def PrimeSubfieldCondition_25 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)), F ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ N →
  ∀ (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (c : ResidueGeometry.PrimeFieldClosure p),
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) F = c ^ N * ev (ResidueGeometry.PrimeFieldClosure p) _ x F

def PrimeSubfieldCondition_21 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p), (x aevalIff_5).coeff 0 = 1 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ x (supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ E F) = ev (ResidueGeometry.PrimeFieldClosure p) _ x F

def PrimeSubfieldCondition_26 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (v : WittVectorSubfieldCarrier p), 0 < n →
    (x aevalIff_5).coeff 0 = 1 → v * x aevalIff_5 = 1 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => v ^ zilberPinkHeightsIdentity n k τ l * x (Sum.inl l)) P

def PrimeSubfieldCondition_27 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
  aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) E →
  ∀ (m : WittVectorSubfieldCarrier p) (z' : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p), m * z' aevalIff_5 = 1 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ z' (supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ E (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) P = 0

def ArithmeticAllDegreesFormCondition_14 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeSubfieldCondition_25 → PrimeSubfieldCondition_21 → PrimeSubfieldCondition_26 → PrimeSubfieldCondition_27

end Arithmetic.AllDegreesForm.WeightedHomogenization
