module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem scalarColumnImageBound_2 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).columnImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).columnImage fun j => v j i) (Finset.mem_univ i)

theorem iSupMonoLe (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : isUnitGtElim v U ≤ isUnitGtElim v V :=
  Finset.sup_mono_fun fun i _ => SubmoduleSystem.Sub.scalarColumnImageInclusion _ (h i)

theorem scalarColumnImageBound (v : ρ → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ρ := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
  exact SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun i => U.1.smul_mem (v i) hw

theorem supLeLe (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (scalarColumnImageBound _ _).trans (SubmoduleSystem.Sub.spanBound_2 (h i))

theorem matrixEqInl_4 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : isUnitGtElim (Matrix.fromCols v 1) U = isUnitGtElim v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ isUnitGtElim (1 : Matrix ρ ρ R) fun _ => V := by
    refine SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => SubmoduleSystem.Sub.iffIffConst.1 (scalarColumnImageBound_2 (1 : Matrix ρ ρ R) (fun _ => V) j)
      (SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨x j, SubmoduleSystem.Sub.aevalMemSubmodule_3.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using scalarColumnImageBound_2 v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact scalarColumnImageBound _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using scalarColumnImageBound_2 (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using scalarColumnImageBound_2 (Matrix.fromCols v 1) U (.inr j)
end PP

theorem relBound_22 {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toSubmoduleSystem.Sub Unit) {V : κ → M.toSubmoduleSystem.Sub Unit} {B : M.toSubmoduleSystem.Sub ρ}
    (h : ∀ i, (V i).columnImage (fun j => v j i) ≤ B) : M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).columnImage fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.rel_eq_zero_of_le bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.relBound_19 _ _ _).trans (add_le_add ?_ ih))
    exact (M.relBound _ (h a)).trans (M.relBound_5 _ _ _)

theorem eNNRealToRealSum {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v U) - FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v V) ≤ ∑ i, (FiniteMassSubmoduleSystem.rank (U i) - FiniteMassSubmoduleSystem.rank (V i)) := by
  have key := relBound_22 M.toMeasuredSubmoduleSystem v U (V := V) (B := isUnitGtElim v V) fun i => scalarColumnImageBound_2 v V i
  rw [← FiniteMassSubmoduleSystem.relEqSub (iSupMonoLe v h), ← Finset.sum_congr rfl fun i _ => FiniteMassSubmoduleSystem.relEqSub (h i),
    ← ENNReal.toReal_sum fun i _ => FiniteMassSubmoduleSystem.relDistinct _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FiniteMassSubmoduleSystem.relDistinct _ _) key

section Closed
variable {T : ClosedSubmoduleSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem relDistinct_17 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubmoduleSystem.hSTendstoMem φ (T.pow_mem ρ))).2 (T.toMeasuredSubmoduleSystem.relBound_3 ho _)

theorem eNNRealToRealMonoLe (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relDistinct_17 ho φ) (T.toMeasuredSubmoduleSystem.relBound_3 le _)

theorem inrBoundBound_3 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.localRank (T.inrBound S) ≤ T.localRank (T.inrBound S') := by
  obtain ⟨hp, hle, -⟩ := ClosedSubmoduleSystem.inrBoundBound hS' ho
  exact eNNRealToRealMonoLe hp.2.1 (ClosedSubmoduleSystem.inrBoundBound_2 hS hp (le.trans hle)) 1

theorem inrBoundEqCard : T.localRank (T.inrBound (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (ClosedSubmoduleSystem.inrBoundBound_2 ClosedSubmoduleSystem.hSSIdentityMem ClosedSubmoduleSystem.cardIdentity_5.1 le_rfl) (ClosedSubmoduleSystem.inrBoundBound ClosedSubmoduleSystem.hSSIdentityMem le_rfl).2.1]
  exact ClosedSubmoduleSystem.cardIdentity_5.2

theorem monotoneOnGtIoi (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.normLeN S φ / φ) (Set.Ioi 0) := by
  have h0 : T.normLeN S 0 = 0 := by
    rw [ClosedSubmoduleSystem.normLeN, ClosedSubmoduleSystem.sIdentity ClosedSubmoduleSystem.hSSIdentityMem, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (ClosedSubmoduleSystem.convexOnIci hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem inrBoundLeSum (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.IsPure (U i)) (hV : ∀ i, T.IsPure (V i))
    (h : ∀ i, V i ≤ U i) :
    T.localRank (T.inrBound (isUnitGtElim v U)) - T.localRank (T.inrBound (isUnitGtElim v V)) ≤ ∑ i, (T.localRank (U i) - T.localRank (V i)) := by
  have hSubringIdentityEqLeMaxOfLeRight : T.o.pow Unit = T.o := ClosedSubmoduleSystem.nIdentity _
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := by simpa [hSubringIdentityEqLeMaxOfLeRight] using ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.IsPure (W i)) → isUnitGtElim v W ∈ T.C ρ ∧ isUnitGtElim v W ≤ T.o.pow ρ :=
    fun W hW => ⟨ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => (hW i).1, supLeLe v fun i => (hW i).2.1.trans hSubringIdentityEqLeMaxOfLeRight.le⟩
  have d (i) : 0 ≤ T.localRank (U i) - T.localRank (V i) := sub_nonneg.2 (eNNRealToRealMonoLe (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.normLeN (isUnitGtElim v U) φ ≤ φ * ∑ i, (T.localRank (U i) - T.localRank (V i)) + T.normLeN (isUnitGtElim v V) φ := by
    have hcol (i) : (T.subInProof φ (V i)).columnImage (fun j => v j i) ≤ T.scale φ (T.o.pow ρ) ⊔ isUnitGtElim v V := by
      rw [ClosedSubmoduleSystem.subInProof, SubmoduleSystem.Sub.columnImage, SubmoduleSystem.Sub.subDirectSumSubmodules, sup_comm]
      exact sup_le_sup ((scalarColumnImageBound _ _).trans_eq (by rw [hSubringIdentityEqLeMaxOfLeRight, ClosedSubmoduleSystem.univIdentitySupIdentityEq φ hPrimrecSuccIdentity_3])) (scalarColumnImageBound_2 v V i)
    have hi (i) : T.rel (U i) (T.subInProof φ (V i)) ≤ ENNReal.ofReal (φ * (T.localRank (U i) - T.localRank (V i))) := by
      have := (hU i).relLeENNReal_2 (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have triImpl := (T.toMeasuredSubmoduleSystem.relBound_2 _ _ _).trans (add_le_add ((relBound_22 T.toMeasuredSubmoduleSystem v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.toMeasuredSubmoduleSystem.relIdentity_9 le_rfl (isUnitGtElim v V)).le)
    have fin := relDistinct_17 (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) triImpl).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (ClosedSubmoduleSystem.inrBoundBound (mem U hU).1 (mem U hU).2).2.2
    ((ClosedSubmoduleSystem.inrBoundBound (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.localRank (U i) - T.localRank (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end ArithmeticProofFramework.AntitoneIoiTheory
