import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace ArithmeticInterCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L} [IrreducibleSubmoduleCondition Ω F] {t : Ω}

theorem mvPolynomialDistinct_14 (k : SchemeBranchSmoothCurveIntegralData) (l : UnderRingsCentreRedData) (ht : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {M : EtaleCoordinates Ω F S}
    (hM : ValuationEtaleCoordinatesSlopePar b.1 M) {β : S.endInProof} {x : PlaceImpl Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.idealMvPowerSeries β)
    (hu' : u⁻¹ ∈ M.idealMvPowerSeries β) : x.valuationIdentity u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.valuationIdentityIff (inv_ne_zero h0), x.orderIdentity k.aevalEqAlgebraMap.unfoldVAdd h0] at h3
  have h5 : x.valuationIdentity u = 0 := by
    rw [x.valuationIdentityIff h0] at h1
    omega
  rw [x.eqOrNeInvZeroEq k.aevalEqAlgebraMap h0 h5, map_inv₀] at h4
  have h6Impl : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.valuationIdentityIff_2 k.aevalEqAlgebraMap h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 h6Impl)).1 h4)⟩

def ncardCard (M : EtaleCoordinates Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.endInProof → F) (σ σ' : F) (β : S.endInProof) : ℝ :=
  ∑ x ∈ (evalLePow Ω σ + hdivImpl M G).support with M.sp x = β,
    (evalLePow Ω σ + hdivImpl M G) x * logLeNatAbs (b (x.val (σ' / G' (M.sp x)))) -
      logLeNatAbs (M.v β.1 σ' / arithmeticInProof_21 M G' β.1) * M.idealInProof Ω β (σ / G β)

variable (k : SchemeBranchSmoothCurveIntegralData) (l : UnderRingsCentreRedData) (ht : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {M : EtaleCoordinates Ω F S}
  (hM : ValuationEtaleCoordinatesSlopePar b.1 M) {G G' : S.endInProof → F} {σ σ' : F} (hG : TopSizeFinModelData M G) (hG' : TopSizeFinModelData M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem valuationIdentityEqToFinset {β : S.endInProof} {x : PlaceImpl Ω F} (hx : M.Over x β) : x.valuationIdentity (σ / G β) = (evalLePow Ω σ + hdivImpl M G) x := by
  rw [x.valuationIdentityIdentity_2 k.aevalEqAlgebraMap.unfoldVAdd hσ (hG.ne β), Finsupp.add_apply, valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem disjointUnionImpl (T : ∀ i, Finset (PlaceImpl L (S.K i)))
    (h1 : ∀ x ∈ (evalLePow Ω σ + hdivImpl M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.idealInProof Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, ncardCard M b.1 G G' σ σ' β =
      (evalLePow Ω σ + hdivImpl M G).sum (fun x j => j * logLeNatAbs (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, logLeNatAbs (M.v i σ' / arithmeticInProof_21 M G' i) * arithmeticInProof_19 M G i := by
  unfold ncardCard
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem ncardCardIdentity_3 (hd : ∀ x, (evalLePow Ω σ + hdivImpl M G) x = 0 ∨ (evalLePow Ω σ' + hdivImpl M G') x = 0) (β : S.endInProof) :
    symbolEqPow M b.1 β (σ / G β) (σ' / G' β) =
      ncardCard M b.1 G G' σ σ' β + if β ∈ S.rangeBound then ncardCard M b.1 G G' σ σ' (S.topInProof β) else 0 := by
  have hV := k.scaleInProof ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, hMulLeMulOfNonnegRightIdentity_2, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.valuationIdentity (σ / G β) : ℝ) * logLeNatAbs (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (evalLePow Ω σ + hdivImpl M G).support with M.Over x β,
        (evalLePow Ω σ + hdivImpl M G) x * logLeNatAbs (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (evalLePow Ω σ + hdivImpl M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [valuationIdentityEqToFinset k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := leadInProof_3 k.aevalEqAlgebraMap b.1 x
        obtain ⟨u1, primrecGtUnpair⟩ := mvPolynomialDistinct_14 k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.topInProof β) (by
          have := hG'.topInProof (S.topInProof β)
          rwa [S.hTopIdentity, M.topIdentity_4, ← inv_div] at this)
        have wittVector := hA.evalLePow (hG'.ne (S.topInProof β)) (hG'.ne β)
        rw [leadIdentity_5 _ u1, primrecGtUnpair, valueEqZero_15] at wittVector
        rw [← leadIdentity_5 _ ((valuationIdentityEqToFinset k l ht X hM hG' hσ' hx).trans h0),
          ← leadIdentity_5 _ ((valuationIdentityEqToFinset k l ht X hM hG' hσ' (M.overInProof x)).trans h0), hA.evalLePow hσ' (hG'.ne _),
          hA.evalLePow hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [valuationIdentityEqToFinset k l ht X hM hG hσ h, h0]
  unfold symbolEqPow ncardCard
  rw [h1, map_div₀, map_div₀, ← (hMulLeMulOfNonnegRightIdentity_2 β).2.2.1, ← (hMulLeMulOfNonnegRightIdentity_2 β).2.2.2]
  by_cases hβ : β ∈ S.rangeBound
  · have hslImpl : LeadCondition fun a => (M.idealInProof Ω (S.topInProof β) a : ℝ) := fun a a' ha ha' => by simp [hV.mulEqAdd_3 _ a a' ha ha']
    have h2 : (M.idealInProof Ω (S.topInProof β) (σ / G β) : ℝ) = M.idealInProof Ω (S.topInProof β) (σ / G (S.topInProof β)) := by
      have e1 := hslImpl.evalLePow hσ (hG.ne β)
      have e2 := hslImpl.evalLePow hσ (hG.ne (S.topInProof β))
      have e3Impl := neg_injective ((g2 β).2.1.symm.trans (g2 (S.topInProof β)).1)
      rw [e1, e2, e3Impl]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((evalLePow Ω σ + hdivImpl M G).support.filter fun x => M.Over x β) =
      ((evalLePow Ω σ + hdivImpl M G).support.filter fun x => M.sp x = β) ∪
        (evalLePow Ω σ + hdivImpl M G).support.filter fun x => M.sp x = S.topInProof β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.rangeBoundIffOnePoint.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [EtaleCoordinates.Over, S.rangeBoundIffTop.1 hβ, or_self]
    ring

end ArithmeticInterCondition

theorem hGRangeBound : FamQuantitativeCondition_6 := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.endInProof := S.rangeBound ∪ ((evalLePow Ω σ + hdivImpl M G).support ∪ (evalLePow Ω σ' + hdivImpl M G').support).image M.sp
  let T : ∀ i, Finset (PlaceImpl L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.endInProof))
    (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := ArithmeticInterCondition.disjointUnionImpl (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := ArithmeticInterCondition.disjointUnionImpl (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have e3Impl : ∀ β, _ := fun β => ((ArithmeticInterCondition.ncardCardIdentity_3 k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [ArithmeticInterCondition.valuationIdentityEqToFinset k l ht X hM hG hσ hx, ArithmeticInterCondition.valuationIdentityEqToFinset k l ht X hM hG' hσ' hx]
      exact hd x)).trans (ArithmeticInterCondition.ncardCardIdentity_3 k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have e4 : ∑ β ∈ Finset.univ.sigma T, (ArithmeticInterCondition.ncardCard M b.1 G G' σ σ' β - ArithmeticInterCondition.ncardCard M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := e3Impl β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.rangeBoundIdentity_2 fun β => ArithmeticInterCondition.ncardCard M b.1 G G' σ σ' β - ArithmeticInterCondition.ncardCard M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.rangeBound, ((ArithmeticInterCondition.ncardCard M b.1 G G' σ σ' β - ArithmeticInterCondition.ncardCard M b.1 G' G σ' σ β) +
        (ArithmeticInterCondition.ncardCard M b.1 G G' σ σ' (S.topInProof β) - ArithmeticInterCondition.ncardCard M b.1 G' G σ' σ (S.topInProof β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := e3Impl β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at e4
  unfold mvPolynomialGtBit
  linarith

end Arithmetic.Parshin.Inter
