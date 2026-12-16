import P.NumberFieldHouses.SlopeTwoReduction.Omega
import P.AbcPolynomialMethod.AbcNullCertificates.Arithmetic

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 aevalIdentityEqRename wittVectorEqAevalIdentity renameMemSubmoduleDep)

namespace PrimeMvPolynomialCondition_47

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev mvPolynomialInProof_41 (n : ℕ) (f : ι → ι') : elimInr (fun _ : ι => n) → elimInr (fun _ : ι' => n) :=
  elimInrDep_2 (naturalInProof_37 := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem wittVectorEqSymbol (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (mvPolynomialInProof_41 n f) : ExpSymSubmoduleValuationSubringData p n ι →ₐ[ResidueGeometry.PrimeFieldClosure p] ExpSymSubmoduleValuationSubringData p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact wittVectorEqAevalIdentity (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (naturalInProof_37 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem renameEqGrpOver (f : ι → ι') (x : MvPolynomial ι K) :
    rename (mvPolynomialInProof_41 n f) (grpOver p (fun _ : ι => n) K x) = grpOver p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (mvPolynomialInProof_41 n f)).comp (grpOver p (fun _ : ι => n) K) = (grpOver p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (wittVectorEqAevalIdentity (p := p) (K := K) (naturalInProof_37 := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem renameEqSubfield (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (ExpSymSubmoduleValuationSubringData p n ι)) (r' : κ' → WittVector p (ExpSymSubmoduleValuationSubringData p n ι'))
    (hr : ∀ i j, rename (mvPolynomialInProof_41 n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : κ => n) :
    rename (mvPolynomialInProof_41 n f) (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r Q) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ' => n) r' (rename (mvPolynomialInProof_41 n g) Q) := by
  have h : (rename (mvPolynomialInProof_41 n f)).comp (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r) =
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ' => n) r').comp (rename (mvPolynomialInProof_41 n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, depEqCoeff, rename_X, depEqCoeff]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem renameMemSubmodule (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (ExpSymSubmoduleValuationSubringData p n ι))
    (r' : κ' → WittVector p (ExpSymSubmoduleValuationSubringData p n ι')) (hr : ∀ i j, rename (mvPolynomialInProof_41 n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : ExpSymSubmoduleValuationSubringData p n ι) (hP : P ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k r) :
    rename (mvPolynomialInProof_41 n f) P ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (mvPolynomialInProof_41 n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (renameEqSubfield f g r r' hr Q).symm⟩
  · exact Arithmetic.A.renameMemDep_2 g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact renameMemSubmoduleDep (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem mulMembership_76 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem evalIdentity_143 (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (map (Int.castRingHom (AllDegreesForm.WittVectorSubfieldCarrier p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end PrimeMvPolynomialCondition_47

open PrimeMvPolynomialCondition_47 in
theorem renameMvPolynomial_2 : PrimeMvPolynomialCondition_47 := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (mvPolynomialInProof_41 n f) := by
    have h := aevalIdentityEqRename (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (naturalInProof_37 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (mvPolynomialInProof_41 n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← wittVectorEqSymbol f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ submoduleInProof_57 p n k ρ, φ P ∈ submoduleInProof_57 p n k ρ' := by
    intro P hP
    rw [hφ]
    exact mulMembership_76 _ (renameMemSubmodule k f g _ _ hr) (fun x hx => renameMemSubmoduleDep (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, mvPolynomialSubfield, mvPolynomialSubfield, renameEqGrpOver, map_rename]
  · rw [hφ]
    exact renameMemSubmoduleDep (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (mvPolynomialInProof_41 n f) ((eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p))
        (map (Int.castRingHom (AllDegreesForm.WittVectorSubfieldCarrier p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p))
          (map (Int.castRingHom (AllDegreesForm.WittVectorSubfieldCarrier p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [evalIdentity_143, evalIdentity_143]
      exact hr i j
    have hU : rename (mvPolynomialInProof_41 n f) (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (X u)) =
        grpOver p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p) (X (f u)) := by
      rw [renameEqGrpOver, rename_X]
    simp only [AllDegreesForm.submoduleSubfield_6, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨renameMemSubmoduleDep (φ := f) (fun _ => rfl) h1, renameMemSubmoduleDep (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine mulMembership_76 _ (fun x hx => ?_) (fun x hx => renameMemSubmoduleDep (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (renameMemSubmodule k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end Arithmetic.Flat
