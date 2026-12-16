import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod
import P.CanonicalClassInequality.NodeLengthInequality.ToFunFinrankBound

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction LamFramesCondition_2
open scoped NNReal Classical Matrix

theorem modelPre_2 : PointsSpanCondition_2 := by
  intro k prodEqZero hLabBoundIdentity reflInProof_15 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.aevalEqAlgebraMap
  have hM : IdealMvPolynomialCutMoveData X b.1 M := hP.model
  have hpre := hM.pre
  have hF : DualDualConeConditionFreeRingData X b.1 M := algebraMapMapRingHom k hB X b M hM
  have hsub : P ⊆ S.rangeBound := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.algebraMapEqOne (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have hzeroImpl : ∀ y, X.finrankBound y 0 = 0 := fun y => by simpa using (hC.ratFunc_13 Ω F X y 0 0 0).2
  have := hC.ratFunc_8 Ω F
  choose! Y Y' hYne hYSubsetMulAction parInProof_23 hValuationIdentityIdentity_7 parInProof_24 parInProof_25 using
    fun β (hβ : β ∈ P) => hLabBoundIdentity L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, hDn, hinj, hD⟩ := reflInProof_15 L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set toRingHomInProof := (hC.ratFunc_4 Ω F X.x hx0).toFinset with hSLeStep
  have permInProof_12 : ∀ y j, y ∉ toRingHomInProof → E.prodMemF y.R j = 0 := by
    intro y j hy
    have h0 : y.valuationIdentity X.x = 0 := by simpa [toRingHomInProof] using hy
    have hmem : X.x ∈ y.R := (hC.placeCondition_2 Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set valuationIdentity_254 := P.biUnion fun β => ({Y β, Y' β} : Finset (PlaceImpl Ω F)) with hCsubN
  have hPar_5 : ∀ y, y ∈ valuationIdentity_254 ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [valuationIdentity_254]
  have hYDistinct_2 : ∀ y, y ∉ valuationIdentity_254 → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((hPar_5 y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((hPar_5 y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have hq2Impl : ∀ q ∈ X.R 2 0, ∀ y : PlaceImpl Ω F, y.oneLeFinrank (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.placeCondition Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.toFunEqZero] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ toRingHomInProof, toFunFinrankBound X hC y (E.prodMemF y.R j) -
    ∑ β ∈ P, if j = io β then toFunFinrankBound X hC (Y β) (genPar X M β) + toFunFinrankBound X hC (Y' β) (genPar X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ toRingHomInProof, X.finrankBound y (E.prodMemF y.R j * q) - ∑ β ∈ P,
      if j = io β then X.finrankBound (Y β) (genPar X M β * q) + X.finrankBound (Y' β) (genPar X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [finrankBoundIdentity_31]
  have hSpanGtWithLp : ∀ j k, ∑ y ∈ toRingHomInProof, X.finrankBound y (E.prodMemF y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := toRingHomInProof) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [permInProof_12 y j h, zero_mul, hzeroImpl])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, hSpanGtWithLp]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.finrankBound (Y β') (genPar X M β' * η k) +
          X.finrankBound (Y' β') (genPar X M β' * η k) else 0) =
          X.finrankBound (Y β) (genPar X M β * η k) + X.finrankBound (Y' β) (genPar X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' hNeInProof
          exact ite_eq_right fun e => hNeInProof (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine lenLeMul X M hC hF hb2 (hsub hβ) (hw0 _) (hYSubsetMulAction β hβ) (parInProof_23 β hβ) (parInProof_25 β hβ)
        (fun a ha h => (parInProof_24 β hβ a ha).1 h) (hw0 k) ?_ ?_
      · by_cases hk : io β = k
        · exact Or.inr ⟨by rw [hk], ite_eq_left hk⟩
        · exact Or.inl (ite_eq_right hk)
      · obtain ⟨a, ha, a', ha', he⟩ := hA.value β hβ k
        refine ⟨a, ha, a', ha', ?_⟩
        rw [← he]
        congr 1
        by_cases hk : io β = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
    · simp only [not_exists, not_and] at hj
      have hsum : (∑ β ∈ P, if j = io β then X.finrankBound (Y β) (genPar X M β * η k) +
          X.finrankBound (Y' β) (genPar X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have hBallMembership_8 : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ sSupInProof X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact submoduleMemSpanRangeIffExistsFunLe b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs hcs1 hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (hBallMembership_8 j)
  have hFinrankBoundIdentity_3 : ∀ y (f g : F), X.finrankBound y (f - g) = X.finrankBound y f - X.finrankBound y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.ratFunc_13 Ω F X y _ _ 0).1, (hC.ratFunc_13 Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.endInProof).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (PlaceImpl Ω F)) := by
    intro β hβ β' hβ' hNeInProof
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ hYSubsetMulAction β hβ
      · exact (Finset.mem_singleton.1 e) ▸ parInProof_23 β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ hYSubsetMulAction β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ parInProof_23 β' hβ'
    rcases M.qIdentity_2 ho ho' with e | e
    · exact hNeInProof e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have hRangeBoundEqBy : ∀ y ∈ valuationIdentity_254, M.sp y ∈ S.rangeBound := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (hPar_5 y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ hYSubsetMulAction β hβ
      · exact e ▸ parInProof_23 β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.topMemRangeBound.2 (hsub hβ)
  have hDisjointEqDisjointLeft_3 : Disjoint valuationIdentity_254 D := Finset.disjoint_left.2 fun y hy hyDImpl => hDn y hyDImpl (hRangeBoundEqBy y hy)
  set SSImpl := toRingHomInProof ∪ valuationIdentity_254 ∪ D with extInProof_4
  have hPar_6 : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ SSImpl, X.finrankBound y ((E.prodMemF y.R j - rangeWittVector X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have hqqImpl := hq2Impl q hq
    simp only [sub_mul, hFinrankBoundIdentity_3, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ SSImpl, X.finrankBound y (E.prodMemF y.R j * q) = ∑ y ∈ toRingHomInProof, X.finrankBound y (E.prodMemF y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [SSImpl, hy]
      · rw [permInProof_12 y j hy, zero_mul, hzeroImpl]
    have h2 : ∑ y ∈ SSImpl, X.finrankBound y (rangeWittVector X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ valuationIdentity_254 ∪ D, X.finrankBound y (rangeWittVector X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [SSImpl, h]
      · have minpolyInProof_4 : y ∉ valuationIdentity_254 := fun h => hy (Finset.mem_union_left _ h)
        have hyDImpl : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.ratFunc_16 Ω F X y _ (y.leTransInProof (le_of_eq (by ring)) (y.algebraMapInProof_3 hC.unfoldVAdd
          (rangeBoundElim X M hC hF hsub cs hValuationIdentityIdentity_7 y (hYDistinct_2 y minpolyInProof_4) hyDImpl j) (hqqImpl y)))
    have h3 : ∑ y ∈ D, X.finrankBound y (rangeWittVector X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => finrankBoundEqGen X M hC hF hsub hDn hinj cs hy j (hqqImpl y)
    have h4 : ∑ y ∈ valuationIdentity_254, X.finrankBound y (rangeWittVector X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.finrankBound (Y β) (genPar X M β * q) + X.finrankBound (Y' β) (genPar X M β * q) else 0 := by
      rw [hCsubN, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (hYne β hβ), finrankBoundIdentity_17 X M hC hF hsub hA.topInProof hDn cs hβ (hYSubsetMulAction β hβ) j (hqqImpl _),
        finrankBoundIdentity_17 X M hC hF hsub hA.topInProof hDn cs hβ (parInProof_23 β hβ) j (hqqImpl _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union hDisjointEqDisjointLeft_3, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : PlaceImpl Ω F, y.oneLeFinrank (X.K y) (f - (E.prodMemF y.R j - rangeWittVector X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, hinImpl, hout⟩ := (hC.dualInProof_7 Ω F X (-X.K) SSImpl
      (fun y => E.prodMemF y.R j - rangeWittVector X M P io D cs (M.sp y) j)).2 fun q hq => hPar_6 j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ SSImpl
    · simpa using hinImpl y hy
    · have hyx : y ∉ toRingHomInProof := fun h => hy (by simp [SSImpl, h])
      have minpolyInProof_4 : y ∉ valuationIdentity_254 := fun h => hy (by simp [SSImpl, h])
      have hyDImpl : y ∉ D := fun h => hy (by simp [SSImpl, h])
      rw [permInProof_12 y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.addValuationWithTop Ω F y _ _ _ (by simpa using hout y hy)
        (rangeBoundElim X M hC hF hsub cs hValuationIdentityIdentity_7 y (hYDistinct_2 y minpolyInProof_4) hyDImpl j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + rangeWittVector X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.aevalEqZero_8 β
    have hinv : y.oneLeFinrank (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.valuationIdentityIff (inv_ne_zero hg0), y.orderIdentity hC.unfoldVAdd hg0, hF.rangeEqTop β y hy]
    have hsplit : (E.prodMemF y.R j - (f j + rangeWittVector X M P io D cs β j)) / M.gen X β =
        -(f j - (E.prodMemF y.R j - rangeWittVector X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (rangeWittVector X M P io D cs (M.sp y) j - rangeWittVector X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.addValuationWithTop Ω F y _ _ _ ?_ ?_
    · have := y.algebraMapInProof_3 hC.unfoldVAdd (y.unfoldMapNeg hC.unfoldVAdd (hf j y)) hinv
      simpa using this
    · rcases M.qIdentity_2 hy (M.overInProof y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.inlInProof_5 _
      · rw [e, topIdentity_59 X M hsub hA.topInProof hDn cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have hPowBound_87 : β ∈ S.rangeBound := h.1.elim (fun h => hsub h) fun h => S.topMemRangeBound.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β hPowBound_87
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.topInProof β)) / M.gen X β = (M.par β * M.par (S.topInProof β))⁻¹ := by
            field_simp
          rw [e2, y.valuationIdentityIff (inv_ne_zero hxy), y.orderIdentity hC.unfoldVAdd hxy, hC.unfoldVAdd Ω F y _ _ hx hy',
            hF.clear β hPowBound_87 y hy, hF.clear _ (S.topMemRangeBound.2 hPowBound_87) y (M.overIff.2 hy)]
          simp
        · rw [zero_div]
          exact y.inlInProof_5 _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold rangeWittVector
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have hPowBound_87 : β ∈ S.rangeBound := h.1.elim (fun h => hsub h) fun h => S.topMemRangeBound.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β hPowBound_87
        have e2 : genPar X M β / M.gen X β = (M.par β * (M.par β - M.par (S.topInProof β)))⁻¹ := by
          unfold genPar
          have := hF.aevalEqZero_8 β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.hParEqOne β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.hParEqOne β]; exact hF.hParLtOne β hPowBound_87), hF.hParEqOne β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [algebraMapGen_2, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, hspImpl⟩ := Finset.mem_filter.1 hy
      have hov : M.Over y β := by
        rw [← hspImpl]
        exact M.overInProof y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.hParEqOne β]
        exact hF.mid β y hov
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.hParEqOne β]
      have hz0Impl : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.aevalEqZero_8 β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact hcs1 j y
  ·
    intro β j
    rw [topIdentity_59 X M hsub hA.topInProof hDn cs hF.node β j]
    ring

end Arithmetic.Parshin.CanonicalClassInequality
