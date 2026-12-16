import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem evalLeSubmoduleSubmodule (x : submoduleInProof_6 (IhCases ι V)) :
    x.eval (submoduleSubfield_11 p dep N y) ≤ (submoduleSubmodule_3 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleSubfield_11 p dep N y) ⊔ x'.eval (submoduleSubfield_11 p dep N y) ≤ (submoduleSubmodule_3 p dep N y x ⊓ submoduleSubmodule_3 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleSubfield_11 p dep N y) ⊓ x'.eval (submoduleSubfield_11 p dep N y) ≤ (submoduleSubmodule_3 p dep N y x ⊔ submoduleSubmodule_3 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem submoduleSubmoduleLeDep (x : submoduleInProof_6 (IhCases ι V)) :
    (submoduleSubmodule_3 p dep N y x).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype ≤
      mvPolynomialIffAeval p dep (ResidueGeometry.PrimeFieldClosure p) N (x.eval (submoduleSubfield_11 p dep N y)) := by
  have h := depIff.1 (evalLeSubmoduleSubmodule (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleSubmodule_3 p dep N y x).dualAnnihilator =
      natDegreeEqPolynomial p dep (ResidueGeometry.PrimeFieldClosure p) N ((submoduleSubmodule_3 p dep N y x).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype) := by
    rw [natDegreeEqPolynomial, Submodule.comap_map_eq_of_injective (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).injective_subtype]
  rw [e, depIdentity_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrankLeDep {b : Submodule K (DualSubmoduleDepCarrier p dep K N)} {F : idealMvPowerSeries K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ submoduleDep_6 p dep K 1 θ, F * Q ∈ mvPolynomialIffAeval p dep K N b) :
    (Module.finrank K (submoduleDep_6 p dep K 1 θ) : ℝ) ≤ finrankInProof (natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K z (valuationLtOne_2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valuationLtOne_2]
  have := finrankBound_25 (a := natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K z (valuationLtOne_2 Finset.univ) θ)) (b := b)
    (M := (submoduleDep_6 p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depIdentity_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algebraicIndependentEqZero dep K z Q ∈ submoduleDep_7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMembership_16 (fun _ => zero_le_one) z hQ
      have h5 : algebraicIndependentEqZero dep K z Q = 0 := by
        by_contra h6Impl
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Impl
        exact lt_asymm (depIffSupport_5.1 h3 a ha) (depIffSupport_4.1 h4 a ha)
      have h7 := trdegIdentity_2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqAlgHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankInProof, le_sub_iff_add_le]
  exact_mod_cast this
end

theorem submoduleEqDep_3 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (submoduleInProof_6.atom (IhCases.t v Finset.univ θ) : submoduleInProof_6 (IhCases ι V)).eval (submoduleSubfield_11 p dep N y) =
      natDegreeEqPolynomial p dep (ResidueGeometry.PrimeFieldClosure p) N (submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y v)) (valuationLtOne_2 Finset.univ) (θ * N)) :=
  rfl

theorem depSubmoduleDep : PrimeDepCondition_11 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N),
      F * Q ∈ mvPolynomialIffAeval p dep (ResidueGeometry.PrimeFieldClosure p) N (x'.eval (submoduleSubfield_11 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype) hA
    exact submoduleSubmoduleLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submoduleSubfield_11 p dep N y)) (θ := θ * N) hF hb
  rw [← submoduleEqDep_3 (N := N) (y := y) v θ] at key
  rw [comapInProof]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic.ConstantTuple
