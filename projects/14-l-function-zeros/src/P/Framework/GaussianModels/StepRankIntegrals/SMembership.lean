module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem scalarColumnImageEqMatrix (q : R) (U : M.Sub Unit) : U.columnImage (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem submoduleSystemEqU (U : M.Sub Unit) : U.columnImage (fun _ : Unit => 1) = U := by rw [scalarColumnImageEqMatrix, one_smul, matrixEqS]
theorem scalarColumnImageIdentity_4 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    isUnitGtElim v U = (U false).columnImage (fun j => v j false) ⊔ (U true).columnImage fun j => v j true := by
  simp only [isUnitGtElim, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem matrixEqU (U : M.Sub Unit) : isUnitGtElim (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [isUnitGtElim] using submoduleSystemEqU U
theorem matrixEqInl (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  rw [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem matrixIdentity_133 [DecidableEq ρ] (U : M.Sub Unit) : isUnitGtElim (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := scalarColumnImageIff.1 hx
    refine aevalMemSubmodule_3.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => columnImage (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (scalarColumnImageIff.2 ⟨x i, aevalMemSubmodule_3.1 hx i, rfl⟩)
end SubmoduleSystem.Sub

theorem GenDirectSumSubmodulesMatrixSubCases.polynomialEqAlgebraMap {R : Type} [CommRing R] {A B : Type} {M : SubmoduleSystem.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : GenDirectSumSubmodulesMatrixSubCases R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ e' : GenDirectSumSubmodulesMatrixSubCases R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | directSumSubmodules _ _ ih₁ ih₂ =>
    exact ⟨.directSumSubmodules ih₁.choose ih₂.choose, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ih.choose_spec]⟩
  | elimFromRows t _ _ ih₁ ih₂ =>
    exact ⟨.elimFromRows t ih₁.choose ih₂.choose,
      by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem GenDirectSumSubmodulesMatrixSubCases.lIdentity_3 {R : Type} [CommRing R] {A : Type} {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A Unit, e.eval U = U a ⊔ U b := by
  have gEqInl : ValuationSubringFintyCondition (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ gEqInl
     (GenDirectSumSubmodulesMatrixSubCases.directSumSubmodules (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relDistinct_6 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  LatticeSystem.relDistinct (N := T.toLatticeSystem) ⟨S, hS⟩ ⟨S', hS'⟩
theorem relIdentity_4 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toLatticeSystem.logIndex (S ⊔ S') - T.toLatticeSystem.logIndex S' := by
  rw [LatticeSystem.integralIdentityEqRel (N := T.toLatticeSystem) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.toMeasuredSubmoduleSystem.relIdentity, T.rel_eq_zero_of_le le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem sIdentity_17 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toLatticeSystem.logIndex S' ≤ T.toLatticeSystem.logIndex S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toLatticeSystem.strictMonoGtIntegralIdentity ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem isomMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS
theorem subLeSupLeftMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.C ι := T.L_le_C ι (isomMem φ hS)
theorem isAdmissibleReflLe (φ : ℝ) (S : T.Sub ι) : S ≤ T.subInProof φ S := le_sup_left
theorem shiftMonotoneLe {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ' S ≤ T.subInProof φ S :=
  sup_le_sup_left (subAddCancelSubNonnegLe h hSSIdentityMem) S
theorem sMembership_8 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toLatticeSystem.logIndex (T.subInProof φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.pow_mem ι
  rw [relIff hS, T.rel_eq_iSup_rel_sup_scale _ hSSIdentityMem _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.toLatticeSystem.logIndex (T.o.pow ι ⊔ T.subInProof 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.toMeasuredSubmoduleSystem.relIdentity]
  change T.rel _ (T.subInProof n S) ≤ _
  rw [← ENNReal.ofReal_toReal (relDistinct_6 ho (isomMem n hS)), relIdentity_4 ho (isomMem n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toLatticeSystem.strictMonoGtIntegralIdentity ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (isomMem n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (isomMem 0 hS)⟩) (sup_le_sup_left (shiftMonotoneLe (Nat.cast_nonneg n) S) _)
end ClosedSubmoduleSystem

end ArithmeticProofFramework
