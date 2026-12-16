module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.Clear

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeCharPCondition_14

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def depInProof_80 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F γ := (submoduleDep p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := powMemDep (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (submoduleDep p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mulMemDep (p := p) ha hb
    show a * b ∈ submoduleDep p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def depInProof_14 (u : elimInr dep) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end PrimeCharPCondition_14

theorem depArithmetic : PrimeCharPCondition_14 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic.WittVectorMethod.CharPElimination.wittVector_15 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic.WittVectorMethod.CharPElimination.wittVectorIdentity_33]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittVectorDegrees.AnalyticAtCondition (PrimeCharPCondition_14.depInProof_80 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ submoduleDep p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic.WittVectorMethod.CharPElimination.wittVector_55 (m + 1) hI j hj
    change _ ∈ submoduleDep p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic.WittVectorMethod.CharPElimination.wittVector_55 (Φ := PrimeCharPCondition_14.depInProof_14 K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end Arithmetic.BinaryForms.WittVectorWeights
