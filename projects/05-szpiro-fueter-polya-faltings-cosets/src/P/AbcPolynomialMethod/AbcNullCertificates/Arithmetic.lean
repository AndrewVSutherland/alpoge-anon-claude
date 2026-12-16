import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 aevalIdentityEqRename wittVectorEqAevalIdentity renameMemSubmoduleDep finsuppIdentity_5)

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

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem renameIdentity_35 :
    boxInProof_3 p K d r m i = rename (elimInrDep_2 (fun y : LtImpl r => (y, i)) (naturalInProof_37 := arithmeticInProof_2 r m) (dep := arithmeticInProof_59 d r m) fun _ => rfl) :=
  aevalIdentityEqRename (p := p) _

theorem wittVectorEqAevalIdentity_10 (y : LtImpl r) :
    WittVector.map (boxInProof_3 p K d r m i).toRingHom (aevalIdentity p (arithmeticInProof_2 r m) K y) = aevalIdentity p (arithmeticInProof_59 d r m) K (y, i) := by
  rw [renameIdentity_35]
  exact wittVectorEqAevalIdentity _ y

theorem aevalDefEvalGt :
    Pt.map (boxInProof_3 p K d r m i : idealMvPowerSeries K (arithmeticInProof_2 r m) →+* idealMvPowerSeries K (arithmeticInProof_59 d r m)) (aevalAevalIdentity p K r m) = fun j => aevalAevalIdentity_8 p K d r m (j, i) := by
  funext j
  simp only [Pt.map, aevalAevalIdentity, aevalAevalIdentity_8]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact wittVectorEqAevalIdentity_10 p K d r m i y

theorem toLinearMapBound_2 (k : ℕ) : (submoduleInProof_76 p K r m k).map (boxInProof_3 p K d r m i).toLinearMap ≤ submoduleInProof_128 p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (elimInrDep_2 (fun j : Fin 7 => (j, i))
    (naturalInProof_37 := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨renameMemDep_2 (ω := 1) _ _ hA'.1, renameMemSubmoduleDep (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [subfieldIdentity, aevalDefEvalGt, depIdentity_25 (naturalInProof_37 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (aevalAevalIdentity_8 p K d r m),
    AlgHom.comp_apply]

theorem grpOverIdentity_40 (f : MvPolynomial (LtImpl r) K) :
    boxInProof_3 p K d r m i (grpOver p (arithmeticInProof_2 r m) K f) = grpOver p (arithmeticInProof_59 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (boxInProof_3 p K d r m i).comp (grpOver p (arithmeticInProof_2 r m) K) = (grpOver p (arithmeticInProof_59 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← wittVectorEqAevalIdentity_10 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem renameIdentityMem (τ : LtImpl r → ℝ) (x : ℝ) (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)) (hQ : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K τ x) :
    boxInProof_3 p K d r m i Q ∈ submoduleDep p (arithmeticInProof_59 d r m) K (fun y => τ y.1) x := by
  rw [renameIdentity_35]
  exact renameMemSubmoduleDep (ω := fun y : LtImpl r × Fin d => τ y.1) _ hQ

end copy

theorem arithmeticInProof_125 : PrimeSubmoduleCondition_2 := fun p _ d r m k i =>
  ⟨toLinearMapBound_2 p _ d r m i k, grpOverIdentity_40 p _ d r m i, fun τ x Q hQ => renameIdentityMem p _ d r m i τ x Q hQ⟩

end Arithmetic.A
