import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition3
import P.AbcPolynomialMethod.NullSpaceVanishing.DepSubmoduleDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace PrimeDepCondition_12
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittVectorSubfieldCarrier p}

omit [Fintype ι] in
theorem evalLeSubmoduleDep (x : submoduleInProof_6 (IhCases ι V)) :
    x.eval (submoduleSubfield_13 p dep N y) ≤ (submoduleDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊔ x'.eval (submoduleSubfield_13 p dep N y) ≤
      (submoduleDep_8 p dep N y x ⊓ submoduleDep_8 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊓ x'.eval (submoduleSubfield_13 p dep N y) ≤
      (submoduleDep_8 p dep N y x ⊔ submoduleDep_8 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem submoduleDepLeDep (x : submoduleInProof_6 (IhCases ι V)) :
    (submoduleDep_8 p dep N y x).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype ≤
      mvPolynomialIffAeval p dep (ResidueGeometry.PrimeFieldClosure p) N (x.eval (submoduleSubfield_13 p dep N y)) := by
  have h := depIff.1 (evalLeSubmoduleDep (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleDep_8 p dep N y x).dualAnnihilator =
      natDegreeEqPolynomial p dep (ResidueGeometry.PrimeFieldClosure p) N ((submoduleDep_8 p dep N y x).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype) := by
    rw [natDegreeEqPolynomial, Submodule.comap_map_eq_of_injective (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).injective_subtype]
  rw [e, depIdentity_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem submoduleEqDep_2 (v : V) (θ : ℝ) :
    (submoduleInProof_6.atom (IhCases.t v Finset.univ θ) : submoduleInProof_6 (IhCases ι V)).eval (submoduleSubfield_13 p dep N y) =
      natDegreeEqPolynomial p dep (ResidueGeometry.PrimeFieldClosure p) N (submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (y v) (valuationLtOne_2 Finset.univ) (θ * N)) :=
  rfl

end PrimeDepCondition_12

open PrimeDepCondition_12 in
theorem depSubfield_2 : PrimeDepCondition_12 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N),
      F * Q ∈ mvPolynomialIffAeval p dep (ResidueGeometry.PrimeFieldClosure p) N (x'.eval (submoduleSubfield_13 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype) hA
    exact submoduleDepLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submoduleSubfield_13 p dep N y)) (θ := θ * N) hF hb
  rw [← submoduleEqDep_2 (N := N) (y := y) v θ] at key
  rw [evalSubmoduleSubfield]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
