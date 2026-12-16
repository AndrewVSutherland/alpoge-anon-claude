import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace PrimeDepCondition_7

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrankIdentity_37 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrankBound_78 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem valueNonneg_219 (A B : Submodule K W) : 0 ≤ finrankInProof A B := by
  have := finrankBound_78 (le_sup_right : B ≤ A ⊔ B)
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem finrankBound_84 (A B : Submodule K W) : finrankInProof A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

omit [FiniteDimensional K W] in
theorem valueEqZero_276 {A B : Submodule K W} (h : A ≤ B) : finrankInProof A B = 0 := by
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; rw [sup_eq_right.2 h, sub_self]

theorem addBound_333 (A B C : Submodule K W) : finrankInProof A C ≤ finrankInProof A B + finrankInProof B C := by
  have h1 := finrankIdentity_37 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_left)
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem addBound_271 (A B C : Submodule K W) : finrankInProof A (B ⊓ C) ≤ finrankInProof A B + finrankInProof A C := by
  have h1 := finrankIdentity_37 (A ⊔ B) (A ⊔ C)
  have h2 := finrankIdentity_37 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem addBound_399 (A A' C : Submodule K W) : finrankInProof (A ⊔ A') C ≤ finrankInProof A C + finrankInProof A' C := by
  have h1 := finrankIdentity_37 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrankBound_78 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_right)
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem dualAnnihilatorEqFinrank (A A' : Submodule K W) :
    finrankInProof A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem addBound_434 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem oneBound_174 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem evalEqSubmoduleDep {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x : submoduleInProof_6 (IhCases ι V)) :
    x.eval (submoduleSubfield_13 p dep N y) = (submoduleDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊔ x'.eval (submoduleSubfield_13 p dep N y) =
      (submoduleDep_8 p dep N y x ⊓ submoduleDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊓ x'.eval (submoduleSubfield_13 p dep N y) =
      (submoduleDep_8 p dep N y x ⊔ submoduleDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end PrimeDepCondition_7

open PrimeDepCondition_7 in
theorem depX : PrimeDepCondition_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N) := Nat.cast_nonneg _
  have he : ∀ w : submoduleInProof_6 (IhCases ι V), w.eval (submoduleSubfield_13 p dep N y) = (submoduleDep_8 p dep N y w).dualAnnihilator :=
    evalEqSubmoduleDep p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalSubmoduleSubfield finrankSubmoduleDep; rw [he, he, dualAnnihilatorEqFinrank]
  · exact div_nonneg (valueNonneg_219 _ _) hd
  · exact oneBound_174 (finrankBound_84 _ _) hd
  · intro h
    unfold evalSubmoduleSubfield
    rw [he, he, valueEqZero_276 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold evalSubmoduleSubfield; exact addBound_434 (addBound_333 _ _ _) hd
  · unfold evalSubmoduleSubfield
    exact addBound_434 (by
      show finrankInProof _ (x'.eval (submoduleSubfield_13 p dep N y) ⊓ x''.eval (submoduleSubfield_13 p dep N y)) ≤ _
      exact addBound_271 _ _ _) hd
  · unfold evalSubmoduleSubfield
    exact addBound_434 (by
      show finrankInProof (x.eval (submoduleSubfield_13 p dep N y) ⊔ x'.eval (submoduleSubfield_13 p dep N y)) _ ≤ _
      exact addBound_399 _ _ _) hd

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
