module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.FiniteDimensionalMembership

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def baseChangeToAffine_2 {F : Type} [Field F] {W : WeierstrassCurve F} :
    AlgebraMapCarrier W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma tMemAffine {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : AlgebraMapCarrier W)
    (hT : ∀ x ∈ baseChangeToAffine_2 T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [baseChangeToAffine_2])
  have hy : y ∈ L := hT y (by simp [baseChangeToAffine_2])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem zModEqAffine (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, pointsAlgebraicClosure W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (affineInProof : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι affineInProof = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨hLNonneg, hfin, hMem_20, hS⟩ := finiteDimensionalMembership_3 F
    (insert u (Finset.univ.biUnion fun a ↦ baseChangeToAffine_2 (e a)))
  have : NumberField hLNonneg := NumberField.of_module_finite F hLNonneg
  let _ : DecidableEq hLNonneg := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) hLNonneg.val).range := fun a ↦
    tMemAffine hLNonneg (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) hLNonneg.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange hLNonneg).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have hELeL : ∀ a, Affine.Point.map (W' := W) hLNonneg.val (eL a) = e a := hg
  have hInjectiveIdentity_37 : Function.Injective eL := fun a b hab ↦ he (by rw [← hELeL, ← hELeL, hab])
  refine ⟨hLNonneg, inferInstance, inferInstance, inferInstance, hMem_20, hLNonneg.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, hELeL, hInjectiveIdentity_37, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp hLNonneg.val =
      hLNonneg.val.comp (σ : hLNonneg →ₐ[F] hLNonneg) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : hLNonneg →ₐ[F] hLNonneg) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, hELeL, hELeL]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have hInjectiveIdentity_4 : Function.Injective (Affine.Point.map (W' := W) (σ : hLNonneg →ₐ[F] hLNonneg)) :=
    Affine.Point.map_injective _
  exact ha (hInjectiveIdentity_37 (hInjectiveIdentity_4 (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end Corollaries
