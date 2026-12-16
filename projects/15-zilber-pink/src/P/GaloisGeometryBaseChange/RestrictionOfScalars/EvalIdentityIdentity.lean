module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace SymmCompSelfSelfCompSymmTheory_2

theorem directSumSubmodulesIdentity_21 {R : Type} [CommRing R] {M : SubmoduleSystem R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.directSum B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).directSum (B.map u) := by
  ext y
  simp only [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [arithmeticActionEqElim_2]
      simp only [Sum.elim_inl, arithmeticActionEqZero, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [arithmeticActionEqElim_2]
      simp only [Sum.elim_inr, arithmeticActionEqZero, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, hcyImpl⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [arithmeticActionEqElim_2]
      simp only [Sum.elim_inl, arithmeticActionEqZero, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [arithmeticActionEqElim_2]
      simp only [Sum.elim_inr, arithmeticActionEqZero, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun hcyImpl k

theorem selIdentity_2 (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : intMatrixCast K (selImpl ℤ f) = selImpl K f := by
  ext k i
  simp only [intMatrixCast, selImpl, Matrix.map_apply]
  split_ifs <;> simp

theorem selIdentity_4 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : idealMemAdjoin b (selImpl L f) = selImpl ℚ (Prod.map f id) := by
  ext p q
  simp only [idealMemAdjoin, selImpl]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem redIdentity_18 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (selImpl ℚ f)) = (A.red P Z).map (selImpl _ f) := by
  have h1 := (A.map_red_le_and_rel_le P (selImpl ℤ f) Z).1
  have h2 := (A.map_red_le_and_rel_le P (selImpl ℤ f.symm) (Z.map (selImpl ℚ f))).1
  simp only [selIdentity_2] at h1 h2
  rw [SubmoduleSystem.Sub.hIdentity, selIdentity, Equiv.self_comp_symm, oneIdentity_6, SubmoduleSystem.Sub.matrixEqS] at h2
  refine le_antisymm ?_ h1
  have h3 := SubmoduleSystem.Sub.monoIdentity (selImpl _ f) h2
  rwa [SubmoduleSystem.Sub.hIdentity, selIdentity, Equiv.symm_comp_self, oneIdentity_6, SubmoduleSystem.Sub.matrixEqS] at h3

end SymmCompSelfSelfCompSymmTheory_2

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P)

theorem evalIdentityIdentity_28 {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : evalIdentity_4.W.M.Sub κ) (S' : evalIdentity_4.W.M.Sub κ') :
    evalIdentity_4.e (κ ⊕ κ') (S.directSum S') =
      ((evalIdentity_4.e κ S).directSum (evalIdentity_4.e κ' S')).map (selImpl ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (s := selImpl ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [selIdentity, Equiv.symm_comp_self, oneIdentity_6])
    (by rw [selIdentity, Equiv.self_comp_symm, oneIdentity_6])]
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, map_inf, evalIdentity_4.matrixSub, evalIdentity_4.matrixSub, SymmCompSelfSelfCompSymmTheory_2.selIdentity_4, SymmCompSelfSelfCompSymmTheory_2.selIdentity_4]
  ext x
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  exact Iff.rfl

theorem matrixIdentity_825 {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    matrixInProof_108 ω ι (κ ⊕ κ') * selImpl (AlgebraicClosureZMod P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (matrixInProof_108 ω ι κ) 0 0 (matrixInProof_108 ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [selImpl, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [matrixInProof_108, Matrix.fromBlocks]
  · intro p _ hp
    simp only [selImpl]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem evalIdentityIdentity_23 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : evalIdentity_4.W.M.Sub κ) (S' : evalIdentity_4.W.M.Sub κ') :
    evalIdentity_4.resSub ω ι (S.directSum S') = (evalIdentity_4.resSub ω ι S).directSum (evalIdentity_4.resSub ω ι S') := by
  simp only [NumberFieldBasisFinrankActData.resSub]
  rw [evalIdentity_4.evalIdentityIdentity_28 S S', SymmCompSelfSelfCompSymmTheory_2.redIdentity_18, A.red_directSum, SubmoduleSystem.Sub.hIdentity, matrixIdentity_825 ω ι,
    SymmCompSelfSelfCompSymmTheory_2.directSumSubmodulesIdentity_21]

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
