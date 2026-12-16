import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace twoIdeal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem sumIdentity_708 {k K : Type} [Field k] [Field K] [Algebra k K] (D : EqnLocallyOpensToBaseData k K) :
    ∑ᶠ P, D P = D.asIdealEqP := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem idealIdentity_68 {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {V : ValuationRedRedData F S} (hK : V.SchemeBranchSmoothCurveIntegralData b) (β : S.endInProof)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.idealInProof Ω β (a / g) = V.idealInProof Ω β a - V.idealInProof Ω β g := by
  have h1 : V.idealInProof Ω β (1 : F) = 0 := by
    simpa using hK.submoduleInProof_136 β 1 one_ne_zero
  have h2 := hK.mulEqAdd_3 β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.mulEqAdd_3 β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end twoIdeal

theorem twoIdeal : IdealConditionEndConditionCondition := by
  intro k hRingsIdentity hOne L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨hO1, hO2, ofFunInProof_14, -⟩ := hOne L Ω F t ht X b S M hM G hG
  have hK : M.toValuationRedRedData.SchemeBranchSmoothCurveIntegralData b.1 := k.scaleInProof ht hM
  have hC := k.aevalEqAlgebraMap
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.idealInProof Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.idealInProof Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = arithmeticInProof_19 M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.polynomialIdentityEqZero i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.idealInProof Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(evalLePow L (M.red i (c • φ)) + wittVectorIdeal M G i) := by
      funext P
      rw [twoIdeal.idealIdentity_68 hK _ hφ (hG.ne _), hK.qEqIdeal ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        valuationIdentityIdentity_4 hC.ratFunc_4 hg, (hO2 ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (evalLePow L (M.red i (c • φ)) + wittVectorIdeal M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, twoIdeal.sumIdentity_708, EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.endInProof,
      M.ringHomBound β (hdivImpl M G) + (if β ∈ S.rangeBound then M.ringHomBound (S.topInProof β) (hdivImpl M G) else 0) =
      wittVectorIdeal M G β.1 β.2 + (if β ∈ S.rangeBound then wittVectorIdeal M G (S.topInProof β).1 (S.topInProof β).2 else 0) := by
    intro β
    rw [← M.overEqRangeBound (hdivImpl M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), hdivImpl M G x = ∑ᶠ (x) (_ : M.Over x β), -x.valuationIdentity (G β) :=
      finsum_congr fun x => finsum_congr fun hx => hO1 x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.valuationIdentity_5 ht hM β (hG.ne β), (hO2 β).1, (hO2 β).2.1]
    split_ifs <;> ring
  have one : (hdivImpl M G).asIdealEqP = ∑ i, arithmeticInProof_19 M G i := by
    set T : Finset S.endInProof := S.rangeBound ∪ (hdivImpl M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (wittVectorIdeal M G i).support with hT
    have h1 : (hdivImpl M G).asIdealEqP = ∑ β ∈ T, M.ringHomBound β (hdivImpl M G) :=
      M.sumIdentity_129 _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, arithmeticInProof_19 M G i = ∑ β ∈ T, wittVectorIdeal M G β.1 β.2 :=
      S.sumIdentity_119 (wittVectorIdeal M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.rangeBound ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => wittVectorIdeal M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.rangeBound, M.ringHomBound β (hdivImpl M G) = ∑ β ∈ T \ S.rangeBound, wittVectorIdeal M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.rangeBound, (M.ringHomBound β (hdivImpl M G) + M.ringHomBound (S.topInProof β) (hdivImpl M G)) =
        ∑ β ∈ S.rangeBound, (wittVectorIdeal M G β.1 β.2 + wittVectorIdeal M G (S.topInProof β).1 (S.topInProof β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.rangeBoundIdentity_2 (fun β => M.ringHomBound β (hdivImpl M G)),
      S.rangeBoundIdentity_2 (fun β => wittVectorIdeal M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i hvImpl
  have hConstantCoeffEqZero : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvImpl
    exact ofFunInProof_14 i hvImpl.symm
  rw [← (two φ hConstantCoeffEqZero i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.endInProof := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.idealMvPowerSeries β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (hO2 β).2.2.1]
    simp only [hβ]
    rw [hvImpl]
    exact div_self (ofFunInProof_14 i)
  have hslImpl : M.idealInProof Ω β (φ / G β) = β.2.valuationIdentity (M.red β.1 (φ / G β)) := by
    have := hK.qEqIdeal β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (hRingsIdentity L Ω F t ht X b S M hM).2 β
  have hreg : β.2.oneLeFinrank 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have hNeInProof : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.polynomialIdentityEqZero β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.idealInProof Ω β (φ / G β)
  rw [hslImpl]
  rcases hreg with h | h
  · exact absurd h hNeInProof
  · exact h

end Arithmetic.Parshin.NodalReduction
