module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ExpectNbijSqrtInv

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {q q' : ℕ}

theorem dependsOnCoord (q l : ℕ) :
    DependsOn (coordVar q l) (({coordIndex q l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ω ω' e =>
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q)) (e _ (by simp))

def sizeZMod [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (CoordinateAlphabet.size (coordIndex q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (zMod_35 q)
theorem coordEqAlgebraMap [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : MixedSampleSpace) :
    coordVar q l ω = sizeZMod h l (ω (coordIndex q l)) := rfl

theorem coordInProof_2 [NeZero q] (h : 2 ≤ q) (l : ℕ) : IsUniformLocal (coordVar q l) :=
  ExportDependsOnTheory.injInjective (coordInProof h l)
    ((ExportDependsOnTheory.cardEqQ h l).trans (ZMod.card q).symm)

theorem indepCoord {l l' : ℕ} (ne : coordIndex q l ≠ coordIndex q' l') : Indep (coordVar q l) (coordVar q' l') :=
  indepInProof (dependsOnCoord q l) (dependsOnCoord q' l') (Finset.disjoint_singleton.2 ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (naturalInProof_3 : ℕ) (q' naturalInProof_2 : ℕ)

def submoduleInProof_228 (v : ℤ) (ω : MixedSampleSpace) : MixedSampleSpace :=
  Function.update ω (coordIndex q naturalInProof_3) ((sizeZMod h naturalInProof_3).symm (coordVar q naturalInProof_3 ω - (v * (coordVar q' naturalInProof_2 ω).val : ℤ)))

theorem coordIdentity_20 (v : ℤ) (ω : MixedSampleSpace) :
    coordVar q naturalInProof_3 (submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω) = coordVar q naturalInProof_3 ω - (v * (coordVar q' naturalInProof_2 ω).val : ℤ) := by
  simp [submoduleInProof_228, coordEqAlgebraMap h]

theorem submoduleIdentity_165 (v : ℤ) (ω : MixedSampleSpace) {n : MixedAlphabetIndex} (hn : n ≠ coordIndex q naturalInProof_3) :
    submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω n = ω n := Function.update_of_ne hn _ _

theorem submoduleIdentity_75 (ω : MixedSampleSpace) : submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 0 ω = ω := by simp [submoduleInProof_228, coordEqAlgebraMap h]

variable {naturalInProof_3 q' naturalInProof_2} (ne : coordIndex q naturalInProof_3 ≠ coordIndex q' naturalInProof_2)
include ne
theorem coordIdentity_18 (v : ℤ) (ω : MixedSampleSpace) : coordVar q' naturalInProof_2 (submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω) = coordVar q' naturalInProof_2 ω :=
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q')) (submoduleIdentity_165 h naturalInProof_3 q' naturalInProof_2 v ω (Ne.symm ne))

theorem submoduleIdentity_69 (v v' : ℤ) (ω : MixedSampleSpace) :
    submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v (submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v' ω) = submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 (v + v') ω := by
  have hX := coordIdentity_20 h naturalInProof_3 q' naturalInProof_2 v' ω
  have hY := coordIdentity_18 h ne v' ω
  unfold submoduleInProof_228 at *
  rw [Function.update_idem, hX, hY]
  exact congrArg (fun x => Function.update ω (coordIndex q naturalInProof_3) ((sizeZMod h naturalInProof_3).symm x)) (by push_cast; ring)

def equivPerm_34 (v : ℤ) : Equiv.Perm MixedSampleSpace where
  toFun := submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v
  invFun := submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 (-v)
  left_inv ω := by rw [submoduleIdentity_69 h ne, neg_add_cancel, submoduleIdentity_75]
  right_inv ω := by rw [submoduleIdentity_69 h ne, add_neg_cancel, submoduleIdentity_75]

theorem renamingEquivPerm_2 (v : ℤ) : Renaming (equivPerm_34 h ne v) {coordIndex q naturalInProof_3, coordIndex q' naturalInProof_2} := by
  refine ⟨fun ω => funext fun n => submoduleIdentity_165 h naturalInProof_3 q' naturalInProof_2 v ω fun e => n.2 (by simp [e]),
    fun ω ω' e => ?_⟩
  have mvPolynomialBound_4 := dependsOnCoord q naturalInProof_3 fun n hn => congrFun e ⟨n, by simp_all⟩
  have ratFunc_6 := dependsOnCoord q' naturalInProof_2 fun n hn => congrFun e ⟨n, by simp_all⟩
  refine funext fun ⟨n, hn⟩ => show submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω n = submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω' n from ?_
  by_cases hx : n = coordIndex q naturalInProof_3
  · subst hx; simp [submoduleInProof_228, mvPolynomialBound_4, ratFunc_6]
  · simp only [submoduleIdentity_165 h naturalInProof_3 q' naturalInProof_2 v _ hx, congrFun e ⟨n, hn⟩]

def equivPermSubtype (v : ℤ) : mixedRenamingGroup := ⟨equivPerm_34 h ne v, _, renamingEquivPerm_2 h ne v⟩
theorem addEqMul_21 (v v' : ℤ) : equivPermSubtype h ne (v + v') = equivPermSubtype h ne v * equivPermSubtype h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (submoduleIdentity_69 h ne v v' ω).symm)

theorem coordIdentity_8 (v : ℤ) :
    moveVar (equivPermSubtype h ne v) (coordVar q naturalInProof_3) = fun ω => coordVar q naturalInProof_3 ω + (v * (coordVar q' naturalInProof_2 ω).val : ℤ) :=
  funext fun ω => (coordIdentity_20 h naturalInProof_3 q' naturalInProof_2 (-v) ω).trans (by push_cast; ring)

theorem coordIdentity_4 (v : ℤ) : moveVar (equivPermSubtype h ne v) (coordVar q' naturalInProof_2) = coordVar q' naturalInProof_2 :=
  funext fun ω => coordIdentity_18 h ne (-v) ω

end Shift

end ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
