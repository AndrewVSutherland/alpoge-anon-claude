import P.CurvesOverFunctionFields.NodalModelStabilization.GroundCondition11

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem hcMean : GroundCondition_7 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.aevalEqAlgebraMap
  have hR := G.spanRange_3.mean L Ω t hB
  have hV := hM.toValuationAlgebraMapInjRedData
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.valuationIdentityIdentity_15 hC hR _ hc, ← hV.valuationIdentityIdentity_15 hC hR _ hc']
  have two := fun γ => addLeMatrix K.skel hβ h2 (γ := γ)
  have f1 := InjOnOfInjectiveInjIffTheory.topIdentity_34 S β
  have f2 : S.signIdentity β ∈ S.rangeBound := (InjOnOfInjectiveInjIffTheory.signIdentityIdentity_2 S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.topInProof β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.genEqAlgebraMap (g1 i) ha
  have y0Impl := (hV.redIff he.le).mp he
  let Z := (hC.ratFunc_4 Ω F a ha).toFinset
  let ι : PlaceImpl L (S.K i) ↪ S.endInProof := .sigmaMk (β := fun i => PlaceImpl L (S.K i)) i
  let B₀ := (S.rangeBound ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (evalLePow L (M.red i (e • a))).support
  have b1Impl : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have b2Impl : ∀ γ : S.endInProof, γ.1 = i → γ ∈ S.rangeBound ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : degreeLeFinrank (M.DualNumberInProof i) a = ∑ γ ∈ B₀.map ι, M.logLeFinrank γ a := by
    rw [valuationIdentityIdentity_28 _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.toFinsetIdentity hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (b2Impl γ h1 ?_), if_pos h3]
      · refine fun δ hδ hNeInProof => if_neg fun h4 => ?_
        rcases M.qIdentity_2 h3 h4 with h5 | rfl
        · exact hNeInProof h5
        · exact S.other γ hNeInProof ((b1Impl _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.rangeBound
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.rangeBoundIffTop.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, b1Impl γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.toValuationRedRedData.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.arithmeticCondition_2 L _ _ y0Impl, EqnLocallyOpensToBaseData.asIdealEqP,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.valuationIdentityIdentity_15 hC hR P he).trans (valuationIdentityIdentity_4 hC.ratFunc_4 y0Impl P).symm
  have s3Impl : (B₀.map ι).filter (· ∈ S.rangeBound) = {S.topInProof β, S.topInProof (S.signIdentity β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (b1Impl γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨b2Impl _ hi (Finset.mem_union_left _ (S.topMemRangeBound.mpr hβ)), S.topMemRangeBound.mpr hβ⟩
    · exact ⟨b2Impl _ f1 (Finset.mem_union_left _ (S.topMemRangeBound.mpr f2)), S.topMemRangeBound.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.cardIdentity_16 hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, s3Impl]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.injectiveTop e).symm, S.hTopIdentity, S.hTopIdentity]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.hTopIdentity, add_zero]

end Arithmetic.FunctionFieldCurves.SkelParTheory
