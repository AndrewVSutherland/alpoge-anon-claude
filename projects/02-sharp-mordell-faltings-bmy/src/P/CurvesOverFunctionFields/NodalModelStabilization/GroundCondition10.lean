import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem groundCondition_20 : GroundCondition_29 := by
  intro G K hI enumInProof hEvalGt hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, f4⟩ := sk.2.2.2.1 β n1 v2
  have oneMemPow := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.topInProof β).1 = 0 := (hS.2 _ (S.topMemRangeBound.mpr n1)).mpr (by rwa [S.hTopIdentity])
  have tt := (f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, x2Impl⟩ := K.coord L Ω F t hB X b S M hM (S.signIdentity β)
  have x0 : M.v (S.topInProof (S.signIdentity β)).1 (M.par (S.signIdentity β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have tendstoGtAtTop : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : logLeNatAbs r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := FieldPointAbsoluteValueStrictData.continuousLeReal hB b
    (max_lt ((iffUnfoldNegPos x0).mp (x2Impl f1).1) ((iffUnfoldNegPos tendstoGtAtTop).mp (r1 ▸ hη)))
  have cbImpl : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.SubmoduleSubmoduleConditionCondition b.1 (S.signIdentity β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.RangeBoundTopCondition_5 {S.signIdentity β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.rangeBoundIffOnePoint.mp f1 (Finset.mem_singleton.mp h)⟩
  have toSubmoduleInProof_2 := Finset.mem_singleton_self (S.signIdentity β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := enumInProof L Ω F t hB X b S M hM {S.signIdentity β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have k1Impl : S₁.topInProof (e.up β) = e.up (S.topInProof β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => oneMemPow (Finset.mem_singleton.mp h ▸ e2)
  have k2Impl := (R.cut _ toSubmoduleInProof_2).2
  have m1 := (R.nodes β).mpr n1
  have prodEqMul := (R.nodes _).mpr (S.topMemRangeBound.mpr f1)
  have w2Impl : S₁.val (S₁.topInProof (e.up β)).1 = 2 := by rw [k1Impl, e.fst, R.val, v2]
  obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := (K.skel L S₁).2.2.2.1 _ m1 w2Impl
  have k3 : S₁.signIdentity (e.up β) = S₁.topInProof (e.up (S.topInProof (S.signIdentity β))) := by
    rcases (subgroupInProof_2 _ prodEqMul).mp (by rw [k1Impl, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.injectiveTop (e.up.injective (h.trans k1Impl)))).elim
    · rw [h, S₁.hTopIdentity]
  have k4 : (S₁.signIdentity (e.up β)).1 ≠ (e.up β).1 := by
    rw [k3, k2Impl, e.fst]
    exact ((R.indepFunGt _ toSubmoduleInProof_2).1 _).symm
  have hL : S₁.SmallGenusMatrixNewData {(S₁.topInProof (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.rangeBoundIffOnePoint.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr w2Impl⟩
      rw [k1Impl, e.fst, e.genusImpl]
      exact (hS.1 _).2 d0
    · rcases (subgroupInProof_2 _ (S₁.topMemRangeBound.mpr hγ)).mp h with h | h <;> rw [S₁.injectiveTop h]
      · exact k4
      · rw [continuousLinearMapInProof]
        exact k4.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, p3Impl⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.rangeBoundIffOnePoint.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.gEqInl _ _ hi'.symm
  have maxLeMaxRightMap : β' ∈ S₂.rangeBound := S₂.rangeBoundIffOnePoint.mpr fun h => by
    have := p2 β'
    rw [h, hβ', FintFieldAlgRedData.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.lengthInProof β' = M.differentialEqAevalAeval β - logLeNatAbs (b.1 c) := by
    rw [p3Impl β' maxLeMaxRightMap, hβ', if_pos (Set.mem_singleton _), EtaleCoordinates.differentialEqAevalAeval, k3,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 prodEqMul).2, EtaleCoordinates.lengthInProof, EtaleCoordinates.lengthInProof, k1Impl, k2Impl, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ toSubmoduleInProof_2)).2.2.2 f1, EtaleCoordinates.differentialEqAevalAeval, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', maxLeMaxRightMap, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (iffUnfoldNegLeNegIff cbImpl tendstoGtAtTop).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (iffUnfoldNegPos cbImpl).mpr c2
    linarith

end Arithmetic.FunctionFieldCurves.SkelParTheory
