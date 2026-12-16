module
public import P.Framework.GaussianModels.StepRankIntegrals.SMembership
public import P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
import P.Framework.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
open ClosedSubmoduleSystem SubmoduleSystem.Sub

variable {T : ClosedSubmoduleSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem submoduleSystemSubMem : T.o ∈ T.C Unit := ClosedSubmoduleSystem.nIdentity T.o ▸ ClosedSubmoduleSystem.hSSIdentityMem

omit [Fintype ρ] in
theorem matrixMulApply_3 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : GaussianRealCondition v) : ValuationSubringFintyCondition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem scalarColumnImageIdentity_2 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.scale t (U.columnImage v) = (T.scale t U).columnImage v :=
  ClosedSubmoduleSystem.mapMatrixEqUnits t (Matrix.of fun i _ => v i) hU

theorem inrBoundInclusion (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.inrBound S ≤ T.inrBound S' :=
  ClosedSubmoduleSystem.inrBoundBound_2 hS (ClosedSubmoduleSystem.inrBoundBound hS' ho).1 (le.trans (ClosedSubmoduleSystem.inrBoundBound hS' ho).2.1)

theorem inrBoundEqS_2 (h : T.IsPure S) : T.inrBound S = S :=
  le_antisymm (ClosedSubmoduleSystem.inrBoundBound_2 h.1 h le_rfl) (ClosedSubmoduleSystem.inrBoundBound h.1 h.2.1).2.1

theorem inrBoundBound_5 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.normLeN S φ / φ ≤ T.localRank (T.inrBound S) :=
  ge_of_tendsto (ClosedSubmoduleSystem.inrBoundBound hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    AntitoneIoiTheory.monotoneOnGtIoi hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem cardBound_22 (ho : S ≤ T.o.pow ρ) : T.localRank S ≤ Fintype.card ρ := by
  have h := SubalgebraIsFractionRingCondition.relLeENNReal_7 ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.IsPure (U i))
include hU

theorem submoduleSystemSubLe_4 : isUnitGtElim v U ≤ T.o.pow ρ :=
  AntitoneIoiTheory.supLeLe v fun i => ClosedSubmoduleSystem.nIdentity T.o ▸ (hU i).2.1

theorem inrBoundLeSum_2 : T.localRank (T.inrBound (isUnitGtElim v U)) ≤ ∑ i, T.localRank (U i) := by
  have h := AntitoneIoiTheory.inrBoundLeSum v hU (fun _ => (ClosedSubmoduleSystem.subEqZero_3 (T := T)).1) fun _ => bot_le
  have hb : isUnitGtElim v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [SubmoduleSystem.Sub.isUnitGtElim, SubmoduleSystem.Sub.columnImage]
  rw [hb, inrBoundEqS_2 ClosedSubmoduleSystem.subEqZero_3.1] at h
  simpa [(ClosedSubmoduleSystem.subEqZero_3 (T := T) (ι := ρ)).2, (ClosedSubmoduleSystem.subEqZero_3 (T := T) (ι := Unit)).2] using h

theorem sumBound_65 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.localRank (U (c j)) ≤ T.normLeN (isUnitGtElim v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (SubmoduleSystem.Sub.pi fun j => U (c j)).comap (selImpl ℤ e) ≤ isUnitGtElim v U := by
    intro x hx
    rw [SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => AntitoneIoiTheory.scalarColumnImageBound_2 v U (c j) (SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have hAevalEqPow : T.scale φ (T.o.pow ρ) = (SubmoduleSystem.Sub.pi fun _ : ρ => T.scale φ (T.o.pow Unit)).comap (selImpl ℤ e) := by
    rw [ClosedSubmoduleSystem.univIdentitySupIdentityEq φ submoduleSystemSubMem, ClosedSubmoduleSystem.nIdentity]
    exact SubmoduleSystem.Sub.ext fun x => by rw [SubmoduleSystem.Sub.aevalMemSubmodule_3, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff]; rfl
  have h₁ : selImpl ℤ e * selImpl ℤ e.symm = 1 := by rw [selIdentity, Equiv.symm_comp_self, oneIdentity_6]
  have h₂ : selImpl ℤ e.symm * selImpl ℤ e = 1 := by rw [selIdentity, Equiv.self_comp_symm, oneIdentity_6]
  have key : T.normLeN ((SubmoduleSystem.Sub.pi fun j => U (c j)).comap (selImpl ℤ e)) φ = ∑ j, T.normLeN (U (c j)) φ := by
    unfold ClosedSubmoduleSystem.normLeN
    rw [hAevalEqPow, ← SubmoduleSystem.Sub.comapSubmoduleIdentity h₂ h₁, ← SubmoduleSystem.Sub.comapSubmoduleIdentity h₂ h₁, MeasuredSubmoduleSystem.relIdentity_10 _ h₁, MeasuredSubmoduleSystem.relIdentity_12,
      ENNReal.toReal_sum fun j _ => SubalgebraIsFractionRingCondition.relDistinct_2 (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.normLeN (U (c j)) φ = φ * T.localRank (U (c j)) := fun j =>
    (ClosedSubmoduleSystem.mulIdentity_63 (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.localRank (U (c j)) = T.normLeN ((SubmoduleSystem.Sub.pi fun j => U (c j)).comap (selImpl ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (AntitoneIoiTheory.eNNRealToRealMonoLe (submoduleSystemSubLe_4 hU) hD φ) hφ.le

omit hU in
theorem scalarColumnImageLeS {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.scale (-b) ((A b).columnImage w) ≤ S) : U.columnImage w ≤ S := by
  obtain ⟨boundInProof_9, hupImpl, hIsLeastSubsetS⟩ := h
  have hB := T.inf_comap_mem_C (Matrix.of fun i (_ : Unit) => w i) U boundInProof_9 S hS
  refine SubmoduleSystem.Sub.comapSubmoduleIff.2 ((hIsLeastSubsetS _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (hupImpl _ ⟨b, rfl⟩) (SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_)
  rw [← ClosedSubmoduleSystem.mapMatrixEqUnits (-b) _ (hA b)]
  exact le b

end ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
