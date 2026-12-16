module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
public import P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
import P.Framework.SubmoduleSystems.FiniteMassSystems.Length
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure FiniteMassSubmoduleSystem.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteMassSubmoduleSystem.{u} K)
    (N : FiniteMassSubmoduleSystem.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  hSubGt : ∀ ι [Fintype ι] A, FiniteMassSubmoduleSystem.rank (app ι A) = FiniteMassSubmoduleSystem.rank A
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  hAppIdentity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * FiniteMassSubmoduleSystem.rank (M := N) ((app ι A).map (t.map F.val)) = FiniteMassSubmoduleSystem.rank (M := M)
      ((SubmoduleSystem.Sub.pi fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), RealValuedLattice.rankDistance B ((app κ A).map t) < ε

private theorem relIdentityAddCommLt {R : Type} [CommRing R] {N : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : RealValuedLattice.rankDistance C X < ε := by
  rw [RealValuedLattice.relIdentity_2, ← FiniteMassSubmoduleSystem.relIdentity_4, ← FiniteMassSubmoduleSystem.relIdentity_4, add_comm,
    ← ENNReal.toReal_add (FiniteMassSubmoduleSystem.relDistinct _ _) (FiniteMassSubmoduleSystem.relDistinct _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem FiniteMassSubmoduleSystem.existsBaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : FiniteMassSubmoduleSystem.{u} K) :
    ∃ N : FiniteMassSubmoduleSystem.{u} K', Nonempty (FiniteMassSubmoduleSystem.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := MeasuredSubmoduleSystem.existsSubmoduleSystem_2 (BasisTensorProductTheory.submoduleSystemENNReal K' M)
  have hfin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← SubmoduleSystem.Hom.appEqTop φ (ι := Unit), ← SubmoduleSystem.Hom.appEqBot φ (ι := Unit), hrel]
    exact BasisTensorProductTheory.relDistinct _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (BasisTensorProductTheory.boundedLatticeHomSub_4 K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← SubmoduleSystem.Hom.appEqBot φ (ι := ι), hrel]
    exact BasisTensorProductTheory.relIdentity_50 A
  · intro ι κ _ _ t A
    simp [BasisTensorProductTheory.algebraMapIdentity_119, φ.app_map]
  · intro ι κ _ _ t C
    simp [BasisTensorProductTheory.comapSubmoduleIdentity_39, φ.app_comap]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map, ← SubmoduleSystem.Hom.appEqBot φ (ι := κ), hrel]
    exact BasisTensorProductTheory.cardIdentity_51 b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := BasisTensorProductTheory.sIdentity_24 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map]
    exact relIdentityAddCommLt hS

namespace FiniteMassSubmoduleSystem.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : FiniteMassSubmoduleSystem.{u} K} {N N' : FiniteMassSubmoduleSystem.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem appIdentity_9 (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.directSum C) = (B.app ι A).directSum (B.app κ C) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, InfHomClass.map_inf, B.hAppIdentity, B.hAppIdentity, mulVecLinInProof_2, mulVecLinInProof_2,
    ← SubmoduleSystem.Sub.directSumSubmodulesEqComap]

theorem appEqSub {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (SubmoduleSystem.Sub.pi A) = SubmoduleSystem.Sub.pi fun j => B.app ι (A j) := by
  simp only [SubmoduleSystem.Sub.subEqUniv, map_finset_inf, Function.comp_def, B.hAppIdentity, mulVecLinInProof_2]

variable [Algebra.IsAlgebraic K K']

private theorem submoduleSystemSub_22 (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      rank (M := M) ((SubmoduleSystem.Sub.pi fun _ : Fin n => A).map (BasisTensorProductTheory.matrixInProof_179 b s)) =
        rank (M := M') ((SubmoduleSystem.Sub.pi fun _ : Fin n => A').map (BasisTensorProductTheory.matrixInProof_179 b s))) :
    rank (M := N) ((B.app ι A).map t) = rank (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := BasisTensorProductTheory.algebraMapEqZero_2 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (BasisTensorProductTheory.cardPos b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem submoduleSystemSub_19 (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U (a i))) =
      rank (M := M') (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B.app Unit (U (a i)))) =
      rank (M := N') (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [FiniteMassSubmoduleSystem.submoduleSystemIdentity_2, FiniteMassSubmoduleSystem.submoduleSystemIdentity_2, ← B.appEqSub, ← B'.appEqSub]
  refine submoduleSystemSub_22 B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [BasisTensorProductTheory.subIdentity_38, BasisTensorProductTheory.subIdentity_38]
  exact h (BasisTensorProductTheory.matrixInProof_179 b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U (a i))) =
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B.app Unit (U (a i)))) =
      rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.submoduleSystemSub_19 B U U' h t a

theorem appIdentity_46 (B' : BaseChange M' N') (ψ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hψ : SubAppCondition ψ) :
    ∃! χ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have honeImpl (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → rank C' = rank C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (submoduleSystemSub_22 B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.appEqSub, ← ψ.app_map]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.directSum A₂, Matrix.fromCols t₁ t₂,
      by rw [B.appIdentity_9, SubmoduleSystem.Sub.directSumSubmodulesIdentity],
      by rw [ψ.appIdentity_9, B'.appIdentity_9, SubmoduleSystem.Sub.directSumSubmodulesIdentity]⟩
  have hmapImpl {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, SubmoduleSystem.Sub.hIdentity _ _ _, SubmoduleSystem.Sub.hIdentity _ _ _⟩
  have hdenseImpl (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ RealValuedLattice.isAlgClosedIsLocalRing {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, hDerivationEqAlgebraMap_2⟩ := BasisTensorProductTheory.appIdentity_31 hlg
    (fun ι _ => by simpa using honeImpl ι ⊤) hsup hmapImpl hdenseImpl
  have hSubEqApp (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    hDerivationEqAlgebraMap_2 ι _ _ (honeImpl ι A)
  refine ⟨χ, ⟨hχ, hSubEqApp⟩, fun χ' ⟨hχ', submoduleSystem_30⟩ => SubmoduleSystem.Hom.ext fun ι _ C => RealValuedLattice.aEqB_5 ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := RealValuedLattice.relBound_4 (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.inrLeCard, χ'.app_map, submoduleSystem_30, ← hSubEqApp, ← χ.app_map, hχ.inrLeCard, RealValuedLattice.supCommInfCommEq _ C] at h₁
  linarith

theorem subEqApp {G : Type} [Group G] (a : ClosedAppSubAppData G M) :
    ∃ b : ClosedAppSubAppData G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.appIdentity_46 B (a.hom g) (a.coneStep g)
  choose χ hχ using fun g => (hE g).exists
  have hidImpl : χ 1 = SubmoduleSystem.Hom.idImpl N.toSubmoduleSystem :=
    (hE 1).unique (hχ 1) ⟨SubAppCondition.idImpl N, fun ι _ A => by rw [SubmoduleSystem.Hom.appEqA, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [SubmoduleSystem.Hom.appIdentity_10, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [hidImpl, SubmoduleSystem.Hom.appEqA], fun g h ι _ A => by
    rw [hmul, SubmoduleSystem.Hom.appIdentity_10]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end FiniteMassSubmoduleSystem.BaseChange

end ArithmeticProofFramework
