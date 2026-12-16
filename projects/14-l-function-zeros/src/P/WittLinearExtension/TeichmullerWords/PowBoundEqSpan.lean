module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.GroupActionModules.FrangeAct

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.ToLpZeroToLpConstSmulTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem addEqBox (k k' : ℕ →₀ ℤ) : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (k + k') = ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k + ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k' := by
  funext x
  unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem powBoundEqSubMembership (k : ℕ →₀ ℤ) : (X.powBoundInProof_16 k).up = X.C.subMembership ((X.measurableSumMeasurablePiApply k).mem.toLp (ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k)) := rfl

theorem powBoundIdentity_3 (k k' : ℕ →₀ ℤ) : (X.powBoundInProof_16 (k + k')).up = (X.powBoundInProof_16 k).up ⊞₂ (X.powBoundInProof_16 k').up := by
  rw [powBoundEqSubMembership, powBoundEqSubMembership, powBoundEqSubMembership, ← X.C.subMembershipIdentity, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (addEqBox k k') x)

theorem powBoundEqZero_2 : (X.powBoundInProof_16 0).up = 0 := by
  have h0 : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.measurableSumMeasurablePiApply 0).mem
  rw [powBoundEqSubMembership, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.subMembershipEqZero]

theorem powBoundEqAevalIdentity_2 (l n : ℕ) :
    (X.powBoundInProof_16 (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (aevalIdentity_2 (basisVec l : VectorModPow p m)) := by
  have hlinImpl : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (Finsupp.single l 1) := by
    funext x
    unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
    simp [Finsupp.sum_single_index]
  rw [powBoundEqSubMembership, MemLp.toLp_congr _ ((X.measurableSumMeasurablePiApply (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun hlinImpl x),
    MemLp.toLp_const_smul _ (X.measurableSumMeasurablePiApply (Finsupp.single l 1)).mem, X.C.subMembershipIdentity_2, ← powBoundEqSubMembership,
    show X.powBoundInProof_16 (Finsupp.single l 1) = X.nlImpl l from rfl, X.aevalIdentityIdentity_2]

theorem powBoundEqSpan {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.powBoundInProof_16 k).up = boxSum k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (aevalIdentity_2 (basisVec l : VectorModPow p m)) := by
  have hL : ∀ L : List ℕ, (X.powBoundInProof_16 (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (aevalIdentity_2 (basisVec l : VectorModPow p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact powBoundEqZero_2 X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [powBoundIdentity_3, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, powBoundEqAevalIdentity_2]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold boxSum
  conv_lhs => rw [hk']
  exact hL _

end ArtinLSeries.ProjectiveLineCones.ToLpZeroToLpConstSmulTheory
