import P.TranscendenceValuations.CurveOrbitPoints.IsHomogeneousNeFinrankIdentity
import P.TranscendenceValuations.CurveOrbitPoints.NotAlgebraicIndependent
import P.TranscendenceValuations.CurveOrbitPoints.SectionValueIdentity
import P.TranscendenceValuations.CurveOrbitPoints.AnalyticAtInr
import P.TranscendenceValuations.CurveOrbitPoints.MemResolveRight
import P.TranscendenceValuations.CurveOrbitPoints.AddSubmonoidAeval
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial IntermediateField FunctionFieldHeights
open ValuationHeightToolkit (totalDegreeEqAeval)
variable {κ : Type} [Field κ]

theorem isRelPrimePull : PullCondition_5 := fun isRelPrimeBind evalIff_7 κ _ _ _ f d2 T O E smImpl hE submoduleZMod valuationIdentity_7 hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, pullIdentity_17]
    exact (isRelPrimeBind.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => valuationIdentity_7 ⟨submoduleZMod, fun E' _ d =>
      ⟨E, 0, ⟨hE, submoduleZMod, k + 1, k.succ_pos, h⟩, by rwa [EncPrimrecCondition.ackMembershipIdentity_2, EncPrimrecCondition.ackMembershipEqA]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).pullEqTotalDegree submoduleZMod).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).pullEqTotalDegree submoduleZMod).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).pullIsHomogeneous submoduleZMod.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.powIdentity_24, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, constantZeroImpl, valuationSubringInProof_7, sumLeMul⟩ := isHomogeneousNeFinrankIdentity smImpl hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (addSubmonoidInProof κ 2) (frameInProof κ)
  have submoduleInProof_36 : Transcendental κ (finrankIdentity A B) := fun h => by
    obtain ⟨a, z⟩ := algebraMapEqA_4 h
    refine sumLeMul a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 constantZeroImpl)).1 ((IsScalarTower.algebraMap_apply κ (addSubmonoidInProof κ 2) (frameInProof κ) a).symm.trans z)).symm
  have eRImpl : intermediateFieldFrame κ ≤ adjoin κ (totalDegreeEqAeval fun i : Fin (2 + 1) => algebraMap (addSubmonoidInProof κ 2) (frameInProof κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact addSubmonoidAeval (AlgebraicClosure (frameInProof κ)) isRelPrimeBind evalIff_7 d2 hA hB submoduleInProof_36 (sectionValueIdentity_2 (IsScalarTower.toAlgHom κ (frameInProof κ) (AlgebraicClosure (frameInProof κ)))
    (isAlgebraicInProof_57 smImpl.lt smImpl.proveClosedDistanceConstraints (fun a m => notAlgebraicIndependent_3 _ a fun i => eRImpl (m i)) valuationSubringInProof_7 (smImpl.pull _ _ valuationSubringInProof_7) submoduleInProof_36))

theorem dPos_2 : PullCondition_3 := memResolveRight analyticAtInr

end ProjectiveDynamics.CurveOrbitUltraproduct
