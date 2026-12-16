module

public import P.WittLinearExtension.ModuleRealization.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem valueEqZero_360 {v : IsUnitRealZMODConditionCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem realZMODCondition_3 {v v' : IsUnitRealZMODConditionCarrier p} {n : ℕ} (c : WittVectorSubfieldCarrier p) (h : v.RealZMODCondition n v') : (c • v).RealZMODCondition n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem supportEqZero (v : IsUnitRealZMODConditionCarrier p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem limUniq (digits : PrimeSubfieldCondition_4) (zero : ArithmeticAllDegreesFormCondition_33) (cancel : PrimeSubfieldCondition_17) (cancelInProof_2 : PrimeSubfieldCondition_15)
    (uniformMordellCountSharpEqRoot : ArithmeticAllDegreesFormCondition_16) (existsIsAlgebraicFieldIntermediate : PrimeSubfieldCondition_12) (base : PrimeSubfieldCondition_7) (move : PrimeSubfieldCondition_11) (submoduleLeSum : PrimeSubfieldCondition_13)
    (spanBoundGt : PrimeSubfieldCondition_14) (cancelInProof : PrimeSubgroupZModCondition) (rangeIoc : PrimeSubfieldCondition_10) (relationGt : PrimeSubmoduleSubfieldCondition) : ArithmeticAllDegreesFormCondition_17 := by
  intro lim vAddRingChar traceEqZero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', OverAevalIdentityCondition O v j y → OverAevalIdentityCondition O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact CondSuccCondition.reflImpl _ le_rfl))
  let line : IsUnitRealZMODConditionCarrier p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (OverAevalIdentityCondition O v j)
  have updateIdentity_5 : ∀ {v j y}, OverAevalIdentityCondition O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (OverAevalIdentityCondition O v j) ⟨y, hy⟩) hy
  have hRealZMODCondition : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.RealZMODCondition (m + 1) v' →
      O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) = O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v') := fun v v' j h0 h0Impl hc =>
    existsIsAlgebraicFieldIntermediate lim (uniformMordellCountSharpEqRoot digits) p m Ω κ X O _ _ (valueEqZero_360 _ h0) (valueEqZero_360 _ h0Impl) (realZMODCondition_3 _ hc)
  let C : ℕ → Set (IsUnitRealZMODConditionCarrier p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, OverAevalIdentityCondition O v j y ∧
    ∀ s : stableGLModPow p m, EquivSwapCondition s i → X.a s • y = y}
  have hGrpOverIdentity_9 : ∀ i (v : IsUnitRealZMODConditionCarrier p), v.IsUnitRealZMODConditionCondition → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have subfieldInProof_4 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have AddSubgroupEncardCondition : i ∈ ({0, i} : Finset ℕ) := by simp
    refine relationGt vAddRingChar traceEqZero p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (isHomogeneousMemAlgebraMap a j), base lim p m Ω κ X O a j (hF 0 subfieldInProof_4) ha hj,
        fun s hs => spanBoundGt p m Ω κ X s i a j (hF 0 subfieldInProof_4) (hF i AddSubgroupEncardCondition) hs⟩
    · intro v v' hvImpl hFInProof_2 hHBIdentity_2 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvImpl (hFInProof_2 0 subfieldInProof_4) (hFInProof_2 i AddSubgroupEncardCondition) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hRealZMODCondition v v' j (hFInProof_2 0 subfieldInProof_4) (hHBIdentity_2 0 subfieldInProof_4) hc]⟩, hs⟩
    · intro g v hvImpl hFInProof_2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvImpl (hFInProof_2 0 subfieldInProof_4) (hFInProof_2 i AddSubgroupEncardCondition) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hFInProof_2 0 subfieldInProof_4) (hg 0 subfieldInProof_4).1 (hg 0 subfieldInProof_4).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, cancelInProof p m g s i hs' (hg 0 subfieldInProof_4).1 (hg i AddSubgroupEncardCondition).1 (hg 0 subfieldInProof_4).2 (hg i AddSubgroupEncardCondition).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v hvImpl hFInProof_2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvImpl (hFInProof_2 0 subfieldInProof_4) (hFInProof_2 i AddSubgroupEncardCondition) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ subfieldInProof_4)
      have hai : a ≠ i := fun e => ha (e ▸ AddSubgroupEncardCondition)
      obtain ⟨y', hy', ht⟩ := submoduleLeSum lim cancel cancelInProof_2 p m Ω κ X O a t v j y ha0 (hFInProof_2 0 subfieldInProof_4) hj hy
      exact ⟨y', hy', fun s hs' => rangeIoc lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 → OverAevalIdentityCondition O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hGrpOverIdentity_9 _ v hu h0 (supportEqZero v) h0 (supportEqZero v) j hj
    rw [updateIdentity_5 hy]
    exact hy
  refine ⟨{
    toWordSubmoduleSubfieldSubfieldRule := O
    line := line
    congr := ?_
    int := ?_
    hSubmoduleSubfieldIdentity := ?_
    hJLeAdd := ?_
    swap := ?_
    overLine := ?_
    cNePow := ?_ }⟩
  · intro v v' j h0 h0Impl hu hj hc
    have hg := good v j h0 hu hj
    exact (updateIdentity_5 (y := line v j) ⟨hg.1, by rw [hg.2, hRealZMODCondition v v' j h0 h0Impl hc]⟩).symm
  · intro a j h0 ha hj
    exact updateIdentity_5 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (updateIdentity_5 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := submoduleLeSum lim cancel cancelInProof_2 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [updateIdentity_5 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hGrpOverIdentity_9 i v hu h0 hi h0 hi j hj
    rw [updateIdentity_5 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
