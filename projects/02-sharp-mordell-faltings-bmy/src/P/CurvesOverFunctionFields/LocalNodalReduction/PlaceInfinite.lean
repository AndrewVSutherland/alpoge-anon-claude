import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem placeInfinite : GroundLiftCondition := by
  intro G hS hG logSc hO L Ω F _ _ _ _ _ _ t hB X b S M hM
  have cl := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
  have hz : ∀ i, X.D (M.z i) ^ (-1 : ℤ) ≠ 0 := fun i => zpow_ne_zero _ (h1 _ _ (h2 S _ hV i).1).1
  choose c _ hc using fun i => hV.genEqAlgebraMap (h2 S _ hV i).2.1 (hz i)
  have h0 : ∀ i, M.red i (c i • X.D (M.z i) ^ (-1 : ℤ)) ≠ 0 := fun i => (hV.redIff (hc i).le).1 (hc i)
  let E : ∀ i, EqnLocallyOpensToBaseData L (S.K i) := fun i => evalLePow L (M.red i (c i • X.D (M.z i) ^ (-1 : ℤ))) + ((S.X i).K + S.wittVectorRangeBound i)
  have key : ∀ β : S.endInProof, M.v β.1 (c β.1 • M.gen X β) = 1 ∧ β.2.valuationIdentity (M.red β.1 (c β.1 • M.gen X β)) = E β.1 β.2 := by
    intro β
    obtain ⟨-, g1, -, g2⟩ := logSc L Ω F t hB X b S M hM β
    obtain ⟨continuousLinearMapInProof, subgroupInProof_2⟩ := (hS L S).2.2.1 β
    have e : c β.1 • M.gen X β = c β.1 • X.D (M.z β.1) ^ (-1 : ℤ) * (M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ)) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ (hz _)]
    have decayLog : M.ratFuncEqTop X (-1) (M.gen X β) β.1 ≠ 0 := (hV.redIff g1.le).1 g1
    rw [β.2.valuationIdentityIdentity_2 cl.unfoldVAdd decayLog continuousLinearMapInProof, sub_eq_zero] at g2
    refine ⟨by rw [e, map_mul, hc, one_mul]; exact g1, ?_⟩
    rw [e, hV.polynomialIdentityIdentity _ _ _ (hc _).le g1.le, Finsupp.add_apply, Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 (h0 _),
      ← subgroupInProof_2, ← g2]
    exact cl.unfoldVAdd _ _ _ _ _ (h0 _) decayLog
  let φ : S.endInProof → ℤ := fun β => M.ringHomBound β X.K - E β.1 β.2
  have up : ∀ β, ∑ᶠ (x) (_ : M.Over x β), x.valuationIdentity (M.gen X β) =
      M.ringHomBound β X.K + if β ∈ S.rangeBound then M.ringHomBound (S.topInProof β) X.K else 0 := fun β => by
    rw [← M.overEqRangeBound]
    exact finsum_congr fun x => finsum_congr fun hx => (logSc L Ω F t hB X b S M hM β).1 x hx
  have smooth : ∀ β ∉ S.rangeBound, φ β = 0 := fun β hβ => by
    have := hM.slope β _ _ (c β.1) (key β).1 (by rw [S.rangeBoundIffTop.1 hβ]; exact (key β).1)
    rw [up, if_neg hβ, if_neg hβ, (key β).2] at this
    simp only [φ]
    omega
  have node : ∀ β ∈ S.rangeBound, φ β + φ (S.topInProof β) = 0 := fun β hβ => by
    have e : -c (S.topInProof β).1 • M.gen X β = c (S.topInProof β).1 • M.gen X (S.topInProof β) := by
      rw [(hO L Ω F t hB X b S M hM β hβ).1, neg_smul, smul_neg]
    have := hM.slope β _ _ (-c (S.topInProof β).1) (key β).1 (e ▸ (key _).1)
    rw [up, if_pos hβ, if_pos hβ, (key β).2, e, (key _).2] at this
    simp only [φ]
    omega
  let T : Finset S.endInProof := S.rangeBound ∪ (X.K.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)
  have s1 := M.sumIdentity_129 X.K T fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have s2 := S.sumIdentity_119 E T fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have s3Impl : ∑ β ∈ S.rangeBound, φ β = ∑ β ∈ T, φ β := Finset.sum_subset Finset.subset_union_left fun β _ h => smooth β h
  have s4Impl := Finset.sum_eq_zero node
  rw [Finset.sum_add_distrib, S.rangeBoundIdentity_2, s3Impl, Finset.sum_sub_distrib, ← s1, ← s2, cl.ratFunc_7] at s4Impl
  have cardGt : ∑ i, (E i).asIdealEqP = ∑ i, S.d i := Finset.sum_congr rfl fun i _ => by
    rw [EqnLocallyOpensToBaseData.mLeAdd, cl.arithmeticCondition_2 _ _ _ (h0 i), zero_add]
    rfl
  change ∑ i, S.d i = 2 * genusImpl Ω F - 2
  omega

end Arithmetic.FunctionFieldCurves.LocalImpl
