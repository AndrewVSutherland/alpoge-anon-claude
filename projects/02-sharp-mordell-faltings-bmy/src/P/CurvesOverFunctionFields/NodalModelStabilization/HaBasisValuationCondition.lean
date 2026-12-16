import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem surjectiveSymmApplyApply {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    {M' : EtaleCoordinates Ω F S'} {e : S.endInProof ≃ S'.endInProof} (h : M.ValuationSubringIntComputablePred M' e) : M'.ValuationSubringIntComputablePred M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem haBasisValuationCondition : FilterConditionFreeRingCondition := by
  intro G K hS hMatrixDistinct L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.aevalEqAlgebraMap
  have hR := G.spanRange_3.mean L Ω t hB
  have mulMemOfReal : ∀ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), ValuationEtaleCoordinatesSlopePar b.1 M → ∀ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b.1 M' →
      ∀ e, M.ValuationSubringIntComputablePred M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.topInProof (e γ))
    obtain ⟨a, a1, a2, a3, a4Impl⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.overInProof x))
      fun h => hn (h ▸ M.overIff.mpr (M.overInProof x))
    have subInProof_48 : a ∈ M'.idealMvPowerSeries (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := hMatrixDistinct L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.qIdentity_2 hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.overInProof x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a subInProof_48).2 x hx
    rw [((he γ).2 a (a1 _)).2, a4Impl, map_one] at v2
    rw [a3, map_zero, sub_zero, hOneIdentity_29.oneIdentity_44 _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have pMemIdeal : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨mulMemOfReal S M hM S' M' hM' e he β x, fun h =>
    mulMemOfReal S' M' hM' S M hM e.symm (surjectiveSymmApplyApply he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.topInProof β) = S'.topInProof (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).hitImpl β
    have h1 := (pMemIdeal β x).mpr hx
    rcases M'.qIdentity_2 h1 ((pMemIdeal _ x).mpr (M.overIff.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.topInProof (e β))
      rcases M.qIdentity_2 hx ((pMemIdeal δ x).mp (hδ ▸ M'.overIff.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨pMemIdeal β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have x2Impl := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at x2Impl
  unfold EtaleCoordinates.lengthInProof
  rw [← op, (he (S.topInProof β)).1]
  by_cases hβ : β ∈ S.rangeBound
  swap
  · rw [S.rangeBoundIffTop.mp hβ, x1, x2Impl]
  have hβ' : e β ∈ S'.rangeBound := S'.rangeBoundIffOnePoint.mpr fun h => S.rangeBoundIffOnePoint.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.toValuationAlgebraMapInjRedData
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, x2Impl, div_one]
  have primrecGtUnpair := (hV.redIff u1.le).mp u1
  have wittVector : β.2.valuationIdentity (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.redIdentity_3 x2Impl.le x1, β.2.valuationIdentityIdentity_2 hC.unfoldVAdd ((hV.redIff x2Impl.le).mp x2Impl) ((hV.redIff x1.le).mp x1),
      ← ((he β).2 _ x2Impl.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have analyticAtInProof := (β.2.valuationIdentityIff_2 hC primrecGtUnpair (.inr wittVector.ge)).mpr wittVector
  have l1 := β.2.algebraMapInProof_11 hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr wittVector.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at analyticAtInProof l1
  have lb := b.algebraMapEqOne (inv_ne_zero analyticAtInProof)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc ((map_ne_zero _).mpr (inv_ne_zero analyticAtInProof)),
      x.valuationIdentityIdentity_2 hC.unfoldVAdd (nz x2Impl) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((pMemIdeal β x).mpr hx), sub_self])
    (by rw [hV.mulIdentity_27, lb, u1, one_mul]) (by
      have := β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.algebraMapInProof_4 hC.ratFunc l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ analyticAtInProof, map_one, ← hV.redEqAlgebraMap_2 lb.le u1.le] at this)
  have w := one.topEqOne_3
  rw [hV.mulIdentity_27, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end Arithmetic.FunctionFieldCurves.SkelParTheory
