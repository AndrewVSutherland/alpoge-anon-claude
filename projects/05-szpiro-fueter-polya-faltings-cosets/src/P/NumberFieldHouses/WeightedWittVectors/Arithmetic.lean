module
public import P.NumberFieldHouses.WeightedWittVectors.MvPolynomialMvPolynomialCondition
public import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 aevalIdentityEqRename wittVectorEqAevalIdentity renameMemSubmoduleDep finsuppIdentity_5)

namespace PrimeSubmoduleCondition_2

section general
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem depIdentity_25 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (z : Pt p ι S) :
    ev K naturalInProof_37 (fun k => z (φ k)) = (ev K dep z).comp (rename (elimInrDep_2 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, depEqCoeff, depEqCoeff]
  rfl

theorem renameMemDep_2 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K naturalInProof_37}
    (hQ : Q ∈ submoduleDep_3 p naturalInProof_37 K (fun k => ω (φ k)) γ) : rename (elimInrDep_2 φ h) Q ∈ submoduleDep_3 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ asIdealEqP p ω _
  rw [finsuppIdentity_5]
  exact hQ (mem_support_iff.2 hb)

end general

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem boxEqRename :
    boxInProof_3 p K d r m i =
      rename (elimInrDep_2 (fun y : IhCases r => (y, i)) (naturalInProof_37 := arithmeticInProof_2 r m) (dep := arithmeticInProof_34 d r m) fun _ => rfl) :=
  aevalIdentityEqRename (p := p) _

theorem wittVectorEqAevalIdentity_4 (y : IhCases r) :
    WittVector.map (boxInProof_3 p K d r m i).toRingHom (aevalIdentity p (arithmeticInProof_2 r m) K y) = aevalIdentity p (arithmeticInProof_34 d r m) K (y, i) := by
  rw [boxEqRename]
  exact wittVectorEqAevalIdentity _ y

theorem wittVector_109 :
    (WittVector.map (p := p) (boxInProof_3 p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) =
      WittVector.map (p := p) (C : K →+* idealMvPowerSeries K (arithmeticInProof_34 d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (boxInProof_3 p K d r m i).commutes (x.coeff n)

theorem boxIdentity_19 (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt.map (boxInProof_3 p K d r m i : idealMvPowerSeries K (arithmeticInProof_2 r m) →+* idealMvPowerSeries K (arithmeticInProof_34 d r m)) (aevalAevalIdentity p K r m (ρ i)) =
      fun j => evalWittVector_4 p K d r m ρ (j, i) := by
  funext j
  simp only [Pt.map, aevalAevalIdentity, evalWittVector_4]
  rw [eval₂_comp_left]
  have h := wittVector_109 p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact wittVectorEqAevalIdentity_4 p K d r m i y

theorem submoduleBound_111 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    (submoduleInProof_76 p K r m k (ρ i)).map (boxInProof_3 p K d r m i).toLinearMap ≤ submoduleInProof_128 p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (elimInrDep_2 (fun j : Fin 5 => (j, i))
    (naturalInProof_37 := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨renameMemDep_2 (ω := 1) _ _ hA'.1, renameMemSubmoduleDep (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [subfieldIdentity, boxIdentity_19, depIdentity_25 (naturalInProof_37 := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (evalWittVector_4 p K d r m ρ),
    AlgHom.comp_apply]

theorem boxEqGrpOver (f : MvPolynomial (IhCases r) K) :
    boxInProof_3 p K d r m i (grpOver p (arithmeticInProof_2 r m) K f) = grpOver p (arithmeticInProof_34 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (boxInProof_3 p K d r m i).comp (grpOver p (arithmeticInProof_2 r m) K) =
      (grpOver p (arithmeticInProof_34 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← wittVectorEqAevalIdentity_4 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem boxMemSubmoduleDep_2 (τ : IhCases r → ℝ) (x : ℝ) (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)) (hQ : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K τ x) :
    boxInProof_3 p K d r m i Q ∈ submoduleDep p (arithmeticInProof_34 d r m) K (fun y => τ y.1) x := by
  rw [boxEqRename]
  exact renameMemSubmoduleDep (ω := fun y : IhCases r × Fin d => τ y.1) _ hQ

end PrimeSubmoduleCondition_2

open PrimeSubmoduleCondition_2 in
theorem arithmeticInProof_125 : PrimeSubmoduleCondition_2 := fun p _ K _ d r m k ρ i =>
  ⟨submoduleBound_111 p K d r m i k ρ, boxEqGrpOver p K d r m i,
    fun τ x Q hQ => boxMemSubmoduleDep_2 p K d r m i τ x Q hQ⟩

end Arithmetic.BinaryForms.WittVectorWeights
