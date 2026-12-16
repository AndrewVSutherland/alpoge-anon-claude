import P.NumberFieldHouses.RestrictionOfScalars.ExistsSubalgebraAlgebraicIndependent

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework SubmoduleSystem

section Closed
variable (T : ClosedSubmoduleSystem) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem ClosedImpl.comapSubmoduleMembership_2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (selImpl ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.comapSubmoduleIdentity (selEqOne e) (by simpa using selEqOne e.symm)]
  exact T.map_mem_C _ X hX

def sublatticeSub_10 (ι : Type) [Fintype ι] : Sublattice ((T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def subInProof_165 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι :=
  flat.symm (T.scale t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIffFlat_2 {A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι} : A ∈ sublatticeSub_10 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flatIdentity_12 (t : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) : flat (subInProof_165 T n t A) = T.scale t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flatIdentity_16 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (subInProof_165 T n t ((subInProof_106 n T.o).pow ι)) = T.scale t (T.o.pow (ι × n)) := by
  rw [flatIdentity_12, flatIdentity_8]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubBound_2 (ι : Type) [Fintype ι] : sublatticeSub_5 T.toLatticeSystem n ι ≤ sublatticeSub_10 T n ι :=
  fun _ hA => T.L_le_C _ hA

omit [DecidableEq n] [Nonempty n] in
theorem botMemSublatticeSub (ι : Type) [Fintype ι] : ⊥ ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_4 (t : Matrix κ ι ℤ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A.map t ∈ sublatticeSub_10 T n κ := by
  rw [sublatticeSubIffFlat_2, flat_map]
  exact T.map_mem_C _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem comapSubmoduleMemSublatticeSub_2 (t : Matrix κ ι ℤ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ) (hB : B ∈ sublatticeSub_10 T n κ) : A ⊓ B.comap t ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_inf, flatIdentity_2]
  exact T.inf_comap_mem_C _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem directSumSubmodulesMemSublattice (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) (B : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ)
    (hB : B ∈ sublatticeSub_10 T n κ) : A.directSum B ∈ sublatticeSub_10 T n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat_2, flatIdentity_4]
  exact ClosedImpl.comapSubmoduleMembership_2 T _ (T.directSum_mem_C _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_10 (t : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subInProof_165 T n t A ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, flatIdentity_12]
  exact T.scale_mem_C t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem flatInjectiveEq (t : ℝ) (A : sublatticeSub_5 T.toLatticeSystem n ι) :
    subInProof_165 T n t A.1 = (sublatticeSub_7 T.toLatticeSystem n (-t) ι A).1 := flat.injective <| by
  rw [flatIdentity_12, flatEqShift]
  exact T.scale_eq_shift_neg t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem aBound_12 (t : ℝ) (ht : 0 ≤ t) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subInProof_165 T n t A ≤ A := by
  rw [← flat.le_iff_le, flatIdentity_12]
  exact T.scale_le t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem subIdentity_150 (t φ : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subInProof_165 T n t A ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι) =
      subInProof_165 T n t (A ⊔ subInProof_165 T n (φ - t) ((subInProof_106 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flatIdentity_12, flatIdentity_16, flatIdentity_12, OrderIso.map_sup, flatIdentity_16]
  exact T.scale_sup_scale t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem orderIsoMapSupMem (φ : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι) ∈ sublatticeSub_5 T.toLatticeSystem n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatIdentity_16]
  exact T.sup_scale_mem_L φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem orderIsoMapSupEq_2 (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) (B : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι)
    (hB : B ∈ sublatticeSub_10 T n ι) : relFlat T.toCompleteMeasuredSubmoduleSystem n A B = ⨆ φ : ℕ, relFlat T.toCompleteMeasuredSubmoduleSystem n
      (A ⊔ B ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι)) (B ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι)) := by
  simp only [relFlat, OrderIso.map_sup, flatIdentity_16]
  rw [← ENNReal.iSup_div, T.rel_eq_iSup_rel_sup_scale _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem existsSublatticeSub (A : ℕ → (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 T.toLatticeSystem n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ subInProof_165 T n k ((subInProof_106 n T.o).pow ι)) :
    ∃ B ∈ sublatticeSub_10 T n ι, ∀ k : ℕ, B ⊔ subInProof_165 T n k ((subInProof_106 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flatIdentity_16]
  refine ⟨flat.symm B, by rw [sublatticeSubIffFlat_2, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flatIdentity_16]
  exact hk k

omit [DecidableEq n] in
theorem tendstoGtAtTop_78 (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_5 T.toLatticeSystem n ι) :
    Tendsto (fun φ : ℝ => relFlat T.toCompleteMeasuredSubmoduleSystem n A (subInProof_165 T n (-φ) ((subInProof_106 n T.o).pow ι)) +
      relFlat T.toCompleteMeasuredSubmoduleSystem n (subInProof_165 T n φ ((subInProof_106 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [relFlat, flatIdentity_16, ← ENNReal.add_div]
  exact (tendstoIff (n := n)).2 (T.tails _ hA)

def ClosedImpl.existsSubalgebraAlgebraicIndependent : ClosedSubmoduleSystem where
  toLatticeSystem := SubSublatticeFinMapMemData.existsSubalgebraAlgebraicIndependent T.toLatticeSystem n
  C := sublatticeSub_10 T n
  L_le_C := sublatticeSubBound_2 T n
  bot_mem' := botMemSublatticeSub T n
  map_mem_C := fun {_ _} [_] [_] t A hA => sublatticeSubMembership_4 T n t A hA
  inf_comap_mem_C := fun {_ _} [_] [_] t A hA B hB => comapSubmoduleMemSublatticeSub_2 T n t A hA B hB
  directSum_mem_C := fun {_ _} [_] [_] A hA B hB => directSumSubmodulesMemSublattice T n A hA B hB
  scale := subInProof_165 T n
  scale_mem_C := fun t {_} [_] A hA => sublatticeSubMembership_10 T n t A hA
  scale_eq_shift_neg := fun t {_} [_] A => flatInjectiveEq T n t A
  scale_le := fun t ht {_} [_] A hA => aBound_12 T n t ht A hA
  scale_sup_scale := fun t φ {_} [_] A hA => subIdentity_150 T n t φ A hA
  sup_scale_mem_L := fun φ {_} [_] A hA => orderIsoMapSupMem T n φ A hA
  rel_eq_iSup_rel_sup_scale := fun {_} [_] A hA B hB => orderIsoMapSupEq_2 T n A hA B hB
  limit := fun {_} [_] A hA h => existsSublatticeSub T n A hA h
  tails := fun {_} [_] A hA => tendstoGtAtTop_78 T n A hA

def ClosedImpl.closedInProof_21 : ClosedSubMatrixActData T (ClosedImpl.existsSubalgebraAlgebraicIndependent T n) n where
  e _ _ := flat
  map t S := by rw [matrixIdentity_281]; exact flat_map t S
  comap t S := by rw [matrixIdentity_281]; exact flatIdentity_2 t S
  rel S S' := cardEqA_2 _
  o ι _ := flatIdentity_8 ι
  mem _ := Iff.rfl
  finrankEqSubmodule t _ _ S := flatIdentity_12 T n t S
end Closed

theorem closedClosed : ClosedCondition_3 := fun T n _ _ _ => ⟨ClosedImpl.existsSubalgebraAlgebraicIndependent T n, ⟨ClosedImpl.closedInProof_21 T n⟩⟩

end Arithmetic.AllDegreesForm
