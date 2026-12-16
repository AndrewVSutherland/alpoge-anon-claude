module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.Coord

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def toAffinePoint (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coordImpl l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, coordIdentity_2] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem ackMembershipMembership_3 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    ackMembership K' x ∈ toAffinePoint K' A := fun l => by simpa [ackMembership, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem ackMembershipEqArithmeticAction (t : Matrix κ ι K) (x : ι → W) :
    ackMembership K' (arithmeticAction W t x) = arithmeticAction (K' ⊗[K] W) (t.map (algebraMap K K')) (ackMembership K' x) := by
  funext k
  simp [ackMembership, arithmeticActionEqSum, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem coordEqArithmeticAction (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => coordImpl l (arithmeticAction _ (t.map (algebraMap K K')) z k)) = arithmeticAction W t fun i => coordImpl l (z i) := by
  funext k
  simp [arithmeticActionEqSum, map_sum, algebraMap_smul]

private theorem yMemS_4 {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, ackMembership K' (fun i => coordImpl l (y i)) ∈ S) : y ∈ S := by
  refine yMemS (Module.Basis.singleton Unit K) fun π => ?_
  convert h (natDegreeIdentity (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, ackMembership, existsMatrix]

private theorem subIff_70 {M : SubmoduleSystem.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.pi A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.pi, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure SubmoduleSystemBasisSubmoduleRetData {M : SubmoduleSystem.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  xMemU : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, existsMatrix b π y ∈ X.1

namespace SubmoduleSystemBasisSubmoduleRetData
section PP
variable {M : SubmoduleSystem.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem valuationIffComap (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := algebraMapIdentity_55 F K'
  exact ⟨fun hS x hx => existsMatrixEqX b π hπ x ▸ h'.ret_mem _ (hS (h.xMemU x hx)) π,
    fun hX y hy => yMemS b fun π => h'.xMemU _ (hX (h.ret_mem y hy π))⟩

theorem hcEq_2 (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X) : S = S' :=
  le_antisymm ((h.valuationIffComap h').2 le_rfl) ((h'.valuationIffComap h).2 le_rfl)

theorem someInjectiveHcEq (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S X') : X = X' :=
  le_antisymm ((h.valuationIffComap h').1 le_rfl) ((h'.valuationIffComap h).1 le_rfl)

theorem numberFieldEqOne (b : Module.Basis n K F) : SubmoduleSystemBasisSubmoduleRetData b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, valueEqZero_239],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, valueEqZero_283]⟩

theorem degreeOfLeN (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : SubmoduleSystemBasisSubmoduleRetData b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.xMemU x hx.1, h'.xMemU x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem submoduleEqTop (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : SubmoduleSystemBasisSubmoduleRetData b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact injectiveMatrix_10 (K' := K') b a a' ▸ Submodule.add_mem_sup (h.xMemU a ha) (h'.xMemU a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact existsMatrixIdentity_2 b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : SubmoduleSystemBasisSubmoduleRetData b S X) (t : Matrix κ ι F) :
    SubmoduleSystemBasisSubmoduleRetData b (S.map (arithmeticAction _ (t.map (algebraMap F K')))) (X.map (matrixInProof_179 b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact injEqArithmeticAction (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.xMemU x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact existsMatrixEqArithmeticAction b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem comapSubmodule (h : SubmoduleSystemBasisSubmoduleRetData b T Y) (t : Matrix κ ι F) :
    SubmoduleSystemBasisSubmoduleRetData b (T.comap (arithmeticAction _ (t.map (algebraMap F K')))) (Y.comap (matrixInProof_179 b t)) :=
  ⟨fun x hx => (injEqArithmeticAction (K' := K') b t x ▸ h.xMemU _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (existsMatrixEqArithmeticAction b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem toAffinePoint (b : Module.Basis n K F) (A : M.Sub ι) :
    SubmoduleSystemBasisSubmoduleRetData b (toAffinePoint K' A.1) (Sub.pi fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (subIff_70.1 hx m),
   fun y hy π => subIff_70.2 fun j => hy (natDegreeIdentity b π j)⟩

theorem uEqSubmodule [DecidableEq ι] (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    S = (BasisTensorProductTheory.toAffinePoint K' X.1).map (arithmeticAction _ ((matrixInProof_255 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => yMemS b fun π => arithmeticActionEqInj (K' := K') b
    (existsMatrix b π y) ▸ Submodule.mem_map_of_mem (ackMembershipMembership_3 (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine yMemS b fun π => ?_
  rw [existsMatrixEqArithmeticAction, injEqArithmeticAction, injEqAlgebraMap, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, arithmeticActionEqInj]
  exact S.smul_mem _ (h.xMemU _ (subIff_70.1 ((SubmoduleSystemBasisSubmoduleRetData.toAffinePoint b X).ret_mem z hz π) l))
end PP

theorem up {M : FiniteMassSubmoduleSystem.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : SubmoduleSystemBasisSubmoduleRetData b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), SubmoduleSystemBasisSubmoduleRetData c S Y ∧
      Fintype.card n * FiniteMassSubmoduleSystem.rank Y = Fintype.card m * FiniteMassSubmoduleSystem.rank X := by
  classical
  have hX := h.someInjectiveHcEq (h.uEqSubmodule ▸ (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (K' := K') b X).map (matrixInProof_255 b ι))
  refine ⟨(Sub.pi fun _ : m => X).map (matrixInProof_179 c ((matrixInProof_255 b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.uEqSubmodule] using
      (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (K' := K') c X).map ((matrixInProof_255 b ι).map φ)
  · rw [cardInProof_43 φ b c (matrixInProof_255 b ι) X, ← hX]
end SubmoduleSystemBasisSubmoduleRetData

section Bc
variable {M : SubmoduleSystem.{u} K}

theorem submoduleForallAndEq (A B : M.Sub ι) : toAffinePoint K' (A ⊓ B).1 = toAffinePoint K' A.1 ⊓ toAffinePoint K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem subEqTop_16 : toAffinePoint K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem subEqBot_15 : toAffinePoint K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => yMemS_4 fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, ackMembership]

theorem subEq_2 (A B : M.Sub ι) : toAffinePoint K' (A ⊔ B).1 = toAffinePoint K' A.1 ⊔ toAffinePoint K' B.1 := by
  refine le_antisymm (fun y hy => yMemS_4 fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show ackMembership K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (ackMembershipMembership_3 ha) (ackMembershipMembership_3 ha')

theorem arithmeticActionIdentity_57 (t : Matrix κ ι K) (A : M.Sub ι) :
    toAffinePoint K' (A.map t).1 = (toAffinePoint K' A.1).map (arithmeticAction _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => yMemS_4 fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ ackMembershipEqArithmeticAction (K' := K') t a ▸ Submodule.mem_map_of_mem (ackMembershipMembership_3 ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact coordEqArithmeticAction l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem comapSubmoduleEqComap_2 (t : Matrix κ ι K) (B : M.Sub κ) :
    toAffinePoint K' (B.comap t).1 = (toAffinePoint K' B.1).comap (arithmeticAction _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [coordEqArithmeticAction]; rfl
end Bc

end ArithmeticProofFramework.BasisTensorProductTheory
