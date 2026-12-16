module

public import P.Framework.SubmoduleSystems.MeasuredSystems.MeasuredSubmoduleSystem
public import P.Framework.SubmoduleSystems.MeasuredSystems.SizeBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relEqZero_2 (A : M.toSubmoduleSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem relIdentity (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.matrixEqS, Sub.comapIffValuation_4] at h

theorem relIdentity_3 {A B B' : M.toSubmoduleSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf A B, h, M.rel_inf]

theorem relBound_3 {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← relIdentity M A B, ← relIdentity M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem relBound (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem relBound_11 {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (relBound_3 M hA B).trans (relBound M A' hB)

theorem relBound_2 (A B C : M.toSubmoduleSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := relBound M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf, M.rel_inf]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (relBound_3 M inf_le_right C)

theorem relBound_7 (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [relIdentity_3 M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact relBound_3 M inf_le_left B

theorem relLeENNReal (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := relBound_3 M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := relIdentity M _ _
    _ ≤ M.rel A B := relBound M A le_sup_left

theorem relBound_9 (A A' B B' : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (relBound_2 M _ (A' ⊔ B) _).trans (add_le_add (relLeENNReal M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact relLeENNReal M B B' A'

theorem relBound_15 (A A' B B' : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (relBound_2 M _ (A' ⊓ B) _).trans (add_le_add (relBound_7 M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact relBound_7 M B B' A'

theorem relIdentity_6 (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) :=
  (relIdentity M _ _).symm.trans (M.rel_map t A B)

theorem relBound_5 (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [relIdentity_6]
  exact relBound M A (Sub.aLeComapSubmodule t B)

theorem relBound_8 (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.comap t) (B.comap t) ≤ M.rel A B := by
  rw [← relIdentity_6]
  exact relBound_3 M (Sub.comapSubmoduleLeB t A) B

theorem relIdentity_80 (e : κ ≃ ι) (A B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.comap (selImpl R e)) (B.comap (selImpl R e)) = M.rel A B := by
  have key : ∀ C : M.toSubmoduleSystem.Sub κ, (C.comap (selImpl R e)).comap (selImpl R e.symm) = C := fun C => by
    ext x
    rw [Sub.comapSubmoduleIff_2, Sub.comapSubmoduleIff_2, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (relBound_8 M _ A B) ?_
  have h := relBound_8 M (selImpl R e.symm) (A.comap (selImpl R e)) (B.comap (selImpl R e))
  rwa [key, key] at h

theorem mapMatrixEqProductSubmodules {J : Type} [Fintype J] {N : SubmoduleSystem.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.pi C).map (selImpl R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.selIff]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.submoduleSystemIff.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.submoduleSystemIff.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem subIff_47 {J : Type} [Fintype J] [DecidableEq J] {N : SubmoduleSystem.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.pi A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.submoduleSystemIff, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem relIdentity_74 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toSubmoduleSystem.Sub ι)
    (s : Finset J) :
    M.rel (Sub.pi A) (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [relEqZero_2]
  | @insert a s ha ih =>
    set P : M.toSubmoduleSystem.Sub (ι × J) := Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have hCutEqMin : (Sub.pi fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).comap (selImpl R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.iffIff, subIff_47, Sub.comapSubmoduleIff_2, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have absoluteValueInProof_13 : P ≤ Sub.pi A := Sub.subBound_5 fun j => by split_ifs <;> simp
    have hmapImpl : P.map (selImpl R fun i => (i, a)) = A a := by
      rw [hP, mapMatrixEqProductSubmodules]
      simp [ha]
    rw [Finset.sum_insert ha, hCutEqMin, M.rel_add inf_le_left absoluteValueInProof_13, ih, M.rel_inf, ← relIdentity_6, hmapImpl,
      add_comm]

theorem relIdentity_12 {J : Type} [Fintype J] (A B : J → M.toSubmoduleSystem.Sub ι) :
    M.rel (Sub.pi A) (Sub.pi B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.subIdentity_8, M.rel_inf] using relIdentity_74 M A B Finset.univ

theorem relEqCard_2 (A B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.mvPolynomialIffEval ι) (B.mvPolynomialIffEval ι) = Fintype.card ι * M.rel A B := by
  refine (relIdentity_80 M (Equiv.prodComm κ ι) _ _).trans ((relIdentity_12 M _ _).trans ?_)
  simp

theorem relEqCard_3 (ι : Type) [Fintype ι] (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toSubmoduleSystem.Sub Unit,
      X.pow ι = (Sub.pi fun _ : ι => X).comap (selImpl R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.submoduleSystemIff, Sub.aevalMemSubmodule_3]
  rw [hp, hp, relIdentity_80, relIdentity_12]
  simp

private theorem aIdentity_147 {N : SubmoduleSystem.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.directSum B).map (selImpl R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.selIff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.directSumSubmodulesIffInl.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.directSumSubmodulesIffInl.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem bIdentity_29 {N : SubmoduleSystem.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.directSum B).map (selImpl R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.selIff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.directSumSubmodulesIffInl.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.directSumSubmodulesIffInl.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem subIdentity_225 {N : SubmoduleSystem.{u} R} :
    (⊥ : N.Sub ι).comap (selImpl R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).directSum (⊤ : N.Sub κ) := by
  rw [Sub.directSumSubmodulesEqComap, Sub.subEqTop_2, inf_top_eq]

private theorem subIdentity_297 {N : SubmoduleSystem.{u} R} :
    (⊥ : N.Sub κ).comap (selImpl R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).directSum (⊥ : N.Sub κ) := by
  rw [Sub.directSumSubmodulesEqComap, Sub.subEqTop_2, top_inf_eq]

theorem relIdentity_43 (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.directSum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.directSum B) ((⊥ : M.toSubmoduleSystem.Sub ι).directSum B) = M.rel A ⊥ := by
    rw [relIdentity_3 M (B' := (⊥ : M.toSubmoduleSystem.Sub ι).comap (selImpl R Sum.inl))
      (by rw [subIdentity_225, Sub.directSumSubmodulesIdentity_3, Sub.directSumSubmodulesIdentity_3]; simp), ← relIdentity_6, aIdentity_147]
  have h2 : M.rel ((⊥ : M.toSubmoduleSystem.Sub ι).directSum B) ⊥ = M.rel B ⊥ := by
    rw [relIdentity_3 M (B' := (⊥ : M.toSubmoduleSystem.Sub κ).comap (selImpl R Sum.inr))
      (by rw [subIdentity_297, Sub.directSumSubmodulesIdentity_3]; simp), ← relIdentity_6, bIdentity_29]
  rw [M.rel_add bot_le (Sub.directSumSubmodulesBound bot_le le_rfl), h1, h2]

theorem relIdentity_75 {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubmoduleSystem.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toSubmoduleSystem.Sub ι} {A' B : M.toSubmoduleSystem.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.toSubmoduleSystem.Sub (ι ⊕ κ),
      G = Γ ⊓ A.comap (selImpl R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (selImpl R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.selIff, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.iffIff.2 ⟨(hΓ _).2 rfl, Sub.comapSubmoduleIff_2.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.comapSubmoduleIff_2.1 (Sub.iffIff.1 hz).2,
        ((hΓ z).1 (Sub.iffIff.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (selImpl R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.selIff, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.iffIff.2 ⟨(hΓ _).2 rfl, Sub.comapSubmoduleIff_2.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.comapSubmoduleIff_2.1 (Sub.iffIff.1 hz).2⟩
  have h3 : G ⊓ B'.comap (selImpl R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.comap (selImpl R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.iffIff, Sub.comapSubmoduleIff_2, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (selImpl R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.comap (selImpl R (Sum.inr : κ → ι ⊕ κ))) := relIdentity_6 M   _ _ _
    _ = M.rel G (B'.comap (selImpl R (Sum.inl : ι → ι ⊕ κ))) := relIdentity_3 M h3.symm
    _ = M.rel (G.map (selImpl R (Sum.inl : ι → ι ⊕ κ))) B' := (relIdentity_6 M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem relIdentity_52 (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.subInProof_34 t) B = M.rel A (B.subInProof_53 t) := by
  obtain ⟨Γ, rangeImage_8, hΓ⟩ := inrIff_3 (M := M.toSubmoduleSystem) t
  exact relIdentity_75 M (Γ := ⟨Γ, rangeImage_8⟩) hΓ rfl rfl

private theorem matrixEqLinearMap_7 [DecidableEq ι] (f : M.toSubmoduleSystem.subalgebraEnd) :
    linearMapProj (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [sumIdentity_15, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem relIdentity_24 (f : M.toSubmoduleSystem.subalgebraEnd) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.subInProof_3 f) B = M.rel A (B.subInProof_18 f) := by
  classical
  obtain ⟨Γ, rangeImage_8, hΓ⟩ := inrIff_3 (M := M.toSubmoduleSystem) (Matrix.diagonal fun _ : ι => f)
  refine relIdentity_75 M (Γ := ⟨Γ, rangeImage_8⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← matrixEqLinearMap_7 M f]
  exact hΓ x

end ArithmeticProofFramework.RelAddEdistTheory
