module

public import P.ArtinLFunctions.BrauerInduction.NontrivialSubmoduleCondition
public import P.ArtinLFunctions.BrauerInduction.Proj
public import P.ArtinLFunctions.BrauerInduction.MulAction

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module

theorem sNeCharacter {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : NontrivialSubmoduleCondition τ) (galInProof_11 : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (hasCompactSupportInProof_5 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = subtypeToMonoidHom S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A) := ISupIInfMaxGenEigenspaceEqTopOfTheory.iSupIndepInProof τ hasCompactSupportInProof_5
  have htop : ⨆ χ, ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A χ = ⊤ := ISupIInfMaxGenEigenspaceEqTopOfTheory.topIdentity_67 τ hasCompactSupportInProof_5
  letI : Fintype {χ : A → ℂ // ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A χ ≠ ⊥} := ISupIInfMaxGenEigenspaceEqTopOfTheory.mulActionInProof τ hA
  set V : {χ : A → ℂ // ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A i.1
  have hISupIndepEqSubtype : iSupIndep V := hind.comp Subtype.val_injective
  have hTopIdentity_32 : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A)
  have hmapV : ∀ (g : H) (i : {χ : A → ℂ // ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v hvImpl => ISupIInfMaxGenEigenspaceEqTopOfTheory.conjMemMembership τ hA g i.1 v hvImpl
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // ISupIInfMaxGenEigenspaceEqTopOfTheory.mulEqDiagonal_2 τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans hTopIdentity_32)
  have htrImpl : ∀ i, ∃ x : H, x • i₀ = i :=
    LinearProjOfIsComplApplyRightTheory.iIdentity_10 V hISupIndepEqSubtype τ hmapV i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    LinearProjOfIsComplApplyRightTheory.representationMulAction V τ hmapV i₀, ?_,
    LinearProjOfIsComplApplyRightTheory.characterEqMulAction V hISupIndepEqSubtype hTopIdentity_32 τ hmapV i₀ htrImpl⟩
  intro hS
  apply hnc
  have hallImpl : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := htrImpl i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have hvImpl : v ∈ ⨆ i, V i := hTopIdentity_32 ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [hallImpl i]) (le_iSup V i₀)] at hvImpl
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply galInProof_11
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (ISupIInfMaxGenEigenspaceEqTopOfTheory.iffSubmoduleMemIInf_5 τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end ArtinLSeries
