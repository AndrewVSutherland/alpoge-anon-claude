import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace invApply

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem wittVectorEqD {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (φ : PlaceImpl k K → ℤ)
    (D : EqnLocallyOpensToBaseData k K) (h : ∀ P, φ P = D P) : EqnLocallyOpensToBaseData.wittVector_11 φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hfin]

theorem prodEqSum_24 (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have hpowImpl : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have hMultiplicativeIdentity : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hpowImpl a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), hpowImpl a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      hMultiplicativeIdentity _ hj0, ih hs]

variable {S : FintFieldAlgRedData L}

def cardEqAlgebraMap (M : EtaleCoordinates Ω F S) (β : S.endInProof) (x : PlaceImpl Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def castGtEqSubring (M : EtaleCoordinates Ω F S) (E : EqnLocallyOpensToBaseData Ω F) (β : S.endInProof) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), cardEqAlgebraMap M β x ^ (-E x)

variable [IrreducibleSubmoduleCondition Ω F] {t : Ω} {b : FieldPointAbsoluteValueStrictData L t} {M : EtaleCoordinates Ω F S}

theorem subringLeCard (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (hM : ValuationEtaleCoordinatesSlopePar b.1 M) :
    TopSizeFinModelData M (M.gen X)⁻¹ ∧ hdivImpl M (M.gen X)⁻¹ = X.K ∧
      ∀ i, arithmeticInProof_19 M (M.gen X)⁻¹ i = S.d i ∧ arithmeticInProof_21 M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.aevalEqAlgebraMap
  have hG := k.loc.rangeEqTop L Ω F t hB X b S M hM
  have hO := k.loc.parInProof L Ω F t hB X b S M hM
  have hCardEqCardLeUniv := k.loc.skel L S
  have hK := k.scaleInProof hB hM
  have hV := hM.toValuationAlgebraMapInjRedData
  have hDistStrictBound : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have hNeInProof : ∀ i, Nonempty (PlaceImpl L (S.K i)) := fun i => by
    have := hC.ratFunc_8 L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.endInProof, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold EtaleCoordinates.mvPolynomialEqEval_2 at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hFInProof_4 : ∀ β : S.endInProof, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have submoduleSpanInProof_54 : TopSizeFinModelData M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (hFInProof_4 ⟨i, P⟩).trans (hFInProof_4 ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.rangeBound
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.algebraMapMembership_3 hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.rangeBoundIffTop.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.algebraMapMembership_3 hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.orderIdentity hC.unfoldVAdd (hg0 _), (hG (M.sp x)).1 x (M.overInProof x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨submoduleSpanInProof_54, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold hdivImpl
    refine wittVectorEqD _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.orderIdentity hC.unfoldVAdd (hg0 _), (hG (M.sp x)).1 x (M.overInProof x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (hDistStrictBound i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.redIff hc.le).mp hc
    have e : wittVectorIdeal M (M.gen X)⁻¹ i =
        (S.X i).K + S.wittVectorRangeBound i - evalLePow L (M.red i (c • X.D (M.z i))) := by
      unfold wittVectorIdeal
      refine wittVectorEqD _ _ fun P => ?_
      have h1 := hK.mulEqAdd_3 (⟨i, P⟩ : S.endInProof) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.submoduleInProof_136 _ 1 one_ne_zero] at h1
      have h2 := hK.mulEqAdd_3 (⟨i, P⟩ : S.endInProof) _ _ (hg0 ⟨i, P⟩) (hDistStrictBound i)
      have h3 := hK.qEqIdeal (⟨i, P⟩ : S.endInProof) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.qEqIdeal (⟨i, P⟩ : S.endInProof) _ c hc
      have hrf : M.ratFuncEqTop X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold EtaleCoordinates.ratFuncEqTop
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.redIff (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := hCardEqCardLeUniv.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.valuationIdentity (M.ratFuncEqTop X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.valuationIdentityIdentity_2 hC.unfoldVAdd hn1 hsk.1] at h5
      have hValuationIdentityEqAdd : P.valuationIdentity (S.gen ⟨i, P⟩) = (S.X i).K P + S.wittVectorRangeBound i P := hsk.2
      change M.idealInProof Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.valuationIdentity (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.idealInProof Ω ⟨i, P⟩ (X.D (M.z i)) = P.valuationIdentity (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        valuationIdentityIdentity_4 hC.ratFunc_4 hr0]
      omega
    unfold arithmeticInProof_19 FintFieldAlgRedData.d
    rw [e, EqnLocallyOpensToBaseData.aevalLeTotalDegree, hC.arithmeticCondition_2 L (S.K i) _ hr0, sub_zero]
  · have := hNeInProof i
    have e : (fun P : PlaceImpl L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => hFInProof_4 ⟨i, P⟩
    unfold arithmeticInProof_21
    rw [e]
    exact ciSup_const

theorem lieSubalgebraLeCard (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (E : EqnLocallyOpensToBaseData Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.rangeBound) : ∃ G, TopSizeFinModelData M G ∧ hdivImpl M G = E ∧
      wittVectorIdeal M G = M.push E ∧ (∀ i, arithmeticInProof_21 M G i = 1) ∧ ∀ β ∈ S.rangeBound, G β = 1 := by
  have hC := k.aevalEqAlgebraMap
  have hK := k.scaleInProof hB hM
  have hV := hM.toValuationAlgebraMapInjRedData
  have hcoImpl := k.loc.coord L Ω F t hB X b S M hM
  have hNeInProof : ∀ i, Nonempty (PlaceImpl L (S.K i)) := fun i => by
    have := hC.ratFunc_8 L (S.K i)
    infer_instance
  have hOrderEqCastGt : ∀ β x, M.Over x β → x.valuationIdentity (cardEqAlgebraMap M β x) = 1 := fun β x hx => ((hcoImpl β).1 x hx).2
  have rEqZero : ∀ β x, M.Over x β → cardEqAlgebraMap M β x ≠ 0 := fun β x hx h => by
    have := hOrderEqCastGt β x hx
    rw [h, PlaceImpl.valuationEqWithZero] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (cardEqAlgebraMap M β x) = 1 := fun β x hx => by
    unfold cardEqAlgebraMap
    rw [Valuation.map_sub_eq_of_lt_left, (hcoImpl β).2.2.1]
    rw [hV.ext, (hcoImpl β).2.2.1]
    exact ((hcoImpl β).1 x hx).1.1
  have hIdealIdentity_77 : ∀ β x, M.Over x β → M.idealInProof Ω β (cardEqAlgebraMap M β x) = 1 := fun β x hx => by
    rw [hK.qEqIdeal β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (hcoImpl β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((hcoImpl β).1 x hx).1.1
    unfold cardEqAlgebraMap
    rw [hV.redIdentity hp.le hc.le, (hV.polynomialIdentityEqZero _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have hValuationIdentityIdentity_40 : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.valuationIdentity (cardEqAlgebraMap M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((hcoImpl β).2.1 _ ((hcoImpl β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have hAevalIffEval : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : cardEqAlgebraMap M β x = cardEqAlgebraMap M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold cardEqAlgebraMap
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr hAevalIffEval
    have hc0 := hC.ratFunc Ω F y _ hAevalIffEval
    rw [e, y.valuationIdentityEqMin hC (rEqZero β y hy) hc (by rw [hOrderEqCastGt β y hy, hc0]; norm_num),
      hOrderEqCastGt β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have hb0Impl : ∀ β, castGtEqSubring M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (rEqZero β x (hmem β x hx))
  have hbv : ∀ β : S.endInProof, M.v β.1 (castGtEqSubring M E β) = 1 := fun β => by
    unfold castGtEqSubring
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have hRangeBound_5 : ∀ β ∈ S.rangeBound, castGtEqSubring M E β = 1 := fun β hβ => by
    unfold castGtEqSubring
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have hTopIdentity_33 : ∀ β, castGtEqSubring M E (S.topInProof β) = castGtEqSubring M E β := fun β => by
    by_cases hn : β ∈ S.rangeBound
    · rw [hRangeBound_5 β hn, hRangeBound_5 _ (S.topMemRangeBound.mpr hn)]
    · rw [S.rangeBoundIffTop.mp hn]
  have hAddEqBy_10 : ∀ y : PlaceImpl Ω F, y.valuationIdentity (castGtEqSubring M E (M.sp y)) = -E y := fun y => by
    unfold castGtEqSubring
    rw [prodEqSum_24 y.valuationIdentity (fun a a' ha ha' => hC.unfoldVAdd Ω F y a a' ha ha') (y.valuationIdentityIffExp hC.unfoldVAdd)
      _ _ _ fun x hx => rEqZero _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [hOrderEqCastGt _ y (M.overInProof y), mul_one]
    · intro x hx hxy
      rw [hValuationIdentityIdentity_40 _ x y (hmem _ x hx) (M.overInProof y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have hIdealIdentity_78 : ∀ β : S.endInProof, M.idealInProof Ω β (castGtEqSubring M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.idealInProof Ω β 1 = 0 := by simpa using hK.submoduleInProof_136 β 1 one_ne_zero
    unfold castGtEqSubring
    rw [prodEqSum_24 (M.idealInProof Ω β) (hK.mulEqAdd_3 β) h1 _ _ _ fun x hx => rEqZero _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [hIdealIdentity_77 β x (hmem β x hx), mul_one]
  refine ⟨castGtEqSubring M E, ⟨hb0Impl, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, hRangeBound_5⟩
  · rw [hTopIdentity_33, div_self (hb0Impl β)]
    have := M.algebraMapMembership_3 hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [hAddEqBy_10, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold hdivImpl
    exact wittVectorEqD _ _ fun x => by rw [hAddEqBy_10, neg_neg]
  · funext i
    unfold wittVectorIdeal EtaleCoordinates.push
    congr 1
    funext P
    rw [hIdealIdentity_78, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := hNeInProof i
    unfold arithmeticInProof_21
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (castGtEqSubring M E ⟨i, P⟩) = 1)).trans ciSup_const

end invApply

theorem invApply : EndConditionCardConditionCondition_3 := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨invApply.subringLeCard k hB X hM, fun E hE => invApply.lieSubalgebraLeCard k hB X hM E hE⟩

end Arithmetic.Parshin.NodalReduction
