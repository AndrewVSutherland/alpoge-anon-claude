import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.EmbZeta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.GL.HRSubsetEmptyTheory

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

theorem filterInProof_21 {α : Type} {T : ℕ → ℝ} {S : ArgCarrier α} (hT : submoduleInProof_26 T) (hB : ContainsSpecialLinearImpl T S) :
    ∀ᶠ m in filterInProof_5, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem hRInProof {α : Type} {S₁ S₂ S₃ : ArgCarrier α} (h₁ : ArgCondition_2 S₁ S₂) (h₂ : ArgCondition_2 S₂ S₃) :
    ArgCondition_2 S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem subringCondition_15 {D : CardSubMembershipCondition} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : SequenceOfBlowups_2 D.n 0} {g : ZetaCarrier_2 D.n}
    (h : SubringCondition_2 D T N S g) (hs : ArgCondition_2 S' S) : SubringCondition_2 D T N S' g :=
  subringInProof_58 h hs

theorem monoInProof_11 {n δ : ℕ} {S S' : SequenceOfBlowups_2 n 0} {g : ZetaCarrier_2 n} {J : Finset (ContinuousDifferentiableCondition n)}
    (h : FilterMvPolynomialCondition δ S g J) (hs : ArgCondition_2 S' S) : FilterMvPolynomialCondition δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem monoInProof_15 {n δ δ' : ℕ} {S : SequenceOfBlowups_2 n 0} {g : ZetaCarrier_2 n} {J : Finset (ContinuousDifferentiableCondition n)}
    (h : FilterMvPolynomialCondition δ S g J) (hd : δ ≤ δ') : FilterMvPolynomialCondition δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem monoInProof_25 {n : ℕ} {S S' : SequenceOfBlowups_2 n 0} {g : ZetaCarrier_2 n} {J : Finset (ContinuousDifferentiableCondition n)}
    (h : ZetaCondition S g J) (hs : ArgCondition_2 S' S) : ZetaCondition S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, monoInProof_11 hδ hs⟩

theorem cardCondition_24 {n k : ℕ} {S S' : SequenceOfBlowups_2 n 0} {g : ZetaCarrier_2 n} (h : CardCondition_29 S g k)
    (hs : ArgCondition_2 S' S) : CardCondition_29 S' g k := by
  obtain ⟨δ, hδ, hJImpl⟩ := h
  exact ⟨δ, hδ, fun J hJcImpl => monoInProof_11 (hJImpl J hJcImpl) hs⟩

theorem monoInProof_13 {n : ℕ} {S S' : SequenceOfBlowups_2 n 0} {g : ZetaCarrier_2 n}
    {Pm : ContinuousDifferentiableCondition n → ℕ → MvPolynomial (ContinuousDifferentiableCondition n) ℂ} {J0Impl : Finset (ContinuousDifferentiableCondition n)} (h : FilterVarsCondition S g Pm J0Impl)
    (hs : ArgCondition_2 S' S) : FilterVarsCondition S' g Pm J0Impl :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem subringInProof_335 {D : CardSubMembershipCondition} {T : ℕ → ℝ} {S S' : SequenceOfBlowups_2 D.n 0} {g : ZetaCarrier_2 D.n} {I : Finset (Fin D.n)}
    {aaImpl ddImpl : ℕ → Fin D.n → ℤ} (h : DisjointSubgroupEquivCondition D T S g I aaImpl ddImpl) (hs : ArgCondition_2 S' S) :
    DisjointSubgroupEquivCondition D T S' g I aaImpl ddImpl :=
  ⟨h.1, h.2.1, subringInProof_58 h.2.2 hs⟩

theorem andFilter {n : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 n 0} {g : ZetaCarrier_2 n} (hT : submoduleInProof_26 T) (hB : ContainsSpecialLinearImpl T S)
    (h : ZetaCondition S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hG0Impl, hEqInProof_36, -, mvPolynomialEval_42⟩, ⟨x, hx⟩⟩ := (hδ.and (filterInProof_21 hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hEqInProof_36)
  have hz := mvPolynomialEval_42 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hG0Impl
  rw [hC, hz, map_zero]

theorem decayLogSubgroup : UnlikelyIntersections.GL.SubgroupModelCondition_4 := by
  intro mapDomainEqDegree decayLog pf pc decayLogSubgroup_3 decayLogSubgroup_5 decayLogSubgroup_4 decayLogSubgroup_6 n1 toNNRealSubmodule continuousLinearMapInProof zetaInProof_11 zetaInProof_9 subgroupInProof_2 zetaInProof_7 zetaInProof_12 zetaInProof_6 zetaInProof_8 zetaInProof_10 D T N S g k J0Impl hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := zetaInProof_6 pf D T N S g J0Impl.card J0Impl hT hR hB hK rfl
  have hR1 := subringCondition_15 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hdegImpl, hvan, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos J0Impl.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact andFilter hT hB1 hrel
    · exact h0
  obtain ⟨S2Impl, Ti, hs2Impl, hB2, hTi, hHR_8⟩ := decayLogSubgroup_5 pf D T N S1 g hT hR1 hB1
  have hR2Impl := subringCondition_15 hR1 hs2Impl
  have hc2Impl := decayLogSubgroup_4 D T N S2Impl g Ti hT hR2Impl hTi hHR_8
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : subringInProof_3 S2Impl (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    subringInProof_65 hc2Impl fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨NumberFieldIndepConditionCondition, aaImpl, ddImpl, hEquivIdentity, frameInProof_3, hFrame_114⟩ := decayLogSubgroup_6 pf pc decayLogSubgroup_3 D T N S2Impl g I hT hR2Impl hB2 hI2
  have hR3 := subringCondition_15 hR2Impl hEquivIdentity
  have hByIdentity_204 : DisjointSubgroupEquivCondition D T NumberFieldIndepConditionCondition g I aaImpl ddImpl := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.haaImpl i]
    · rw [Finset.disjoint_left]
      intro i hRangeEqMemInsertOfMem elimCond_2
      have hiTImpl : D.a i ∈ powerSeries D := hTi ((hI i).mp hRangeEqMemInsertOfMem)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (hR2Impl.and (filterInProof_21 hT hB2)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 elimCond_2).1
      have hn := (Finset.mem_filter.mp hiTImpl).2.2
      rw [hai] at hn
      exact hn elimCond_2
    · refine ((subringInProof_58 hc2Impl hEquivIdentity).and hFrame_114).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨mvPolynomialInProof_18, hSBound_4, frameInProof_8, varsX_2⟩ := n1 D.n T NumberFieldIndepConditionCondition frameInProof_3
  have matroidInProof_2 := subringCondition_15 hR3 hSBound_4
  obtain ⟨NumberFieldFinrankCondition_7, absDiv, hMap_12, frameInProof_10⟩ := toNNRealSubmodule pf D T N mvPolynomialInProof_18 g hT matroidInProof_2 frameInProof_8 varsX_2
  have ofComplexInProof_7 := subringCondition_15 matroidInProof_2 absDiv
  have varsX_3 : SequenceOfBlowupsContainsSpecial T NumberFieldFinrankCondition_7 := sHs varsX_2 absDiv hMap_12
  have hLocIdentity_45 : Loc T NumberFieldFinrankCondition_7 = Loc T mvPolynomialInProof_18 := varsX_2 NumberFieldFinrankCondition_7 absDiv hMap_12
  have hSubringIdentity_60 := subringInProof_335 hByIdentity_204 (hRInProof absDiv hSBound_4)
  have hHR_2 : ArgCondition_2 NumberFieldFinrankCondition_7 S1 := hRInProof absDiv (hRInProof hSBound_4 (hRInProof hEquivIdentity hs2Impl))
  obtain ⟨CharZeroSubmoduleCondition, frameInProof, hSumUnivSixIdentity, integerInProof_24, hF⟩ := continuousLinearMapInProof pf pc D T N NumberFieldFinrankCondition_7 g I aaImpl ddImpl hT ofComplexInProof_7 hMap_12 hSubringIdentity_60
    (fun j hj => frameInProof_10 j (by rwa [hLocIdentity_45] at hj)) Pm δ hdegImpl (fun e => subringInProof_58 (hvan e) hHR_2)
  have hDimEqAdd := subringCondition_15 ofComplexInProof_7 hSumUnivSixIdentity
  have hEmb_3 : ArgCondition_2 CharZeroSubmoduleCondition S1 := hRInProof hSumUnivSixIdentity hHR_2
  have hEmb_2 : ArgCondition_2 CharZeroSubmoduleCondition S := hRInProof hEmb_3 hs1
  let finiteIndexInProof_26 : Fin J0Impl.card → ContinuousDifferentiableCondition D.n := fun i => ((J0Impl.equivFin.symm i : J0Impl) : ContinuousDifferentiableCondition D.n)
  have hJi : Function.Injective finiteIndexInProof_26 := Subtype.val_injective.comp J0Impl.equivFin.symm.injective
  have hUnivIdentity_17 : Finset.univ.image finiteIndexInProof_26 = J0Impl := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (J0Impl.equivFin.symm i).2
    · intro he
      exact ⟨J0Impl.equivFin ⟨e, he⟩, by simp [finiteIndexInProof_26]⟩
  have hUnivEqBy_4 : FilterVarsCondition CharZeroSubmoduleCondition g Pm (Finset.univ.image finiteIndexInProof_26) := by
    rw [hUnivIdentity_17]
    exact monoInProof_13 hlc hEmb_3
  obtain ⟨hordle, hInt, hpullImpl⟩ := zetaInProof_11 D T N CharZeroSubmoduleCondition g (Loc T NumberFieldFinrankCondition_7) Pm frameInProof hT hF
  obtain ⟨S', hs', hB', hex⟩ := mapDomainEqDegree frameInProof.PrimrecPredEncCondition frameInProof.ℓ frameInProof.sumLeMul frameInProof.naturalInProof_11 J0Impl.card T hT.1 (frameInProof.toRingHomInProof CharZeroSubmoduleCondition) (hordle integerInProof_24)
    hF.base frameInProof.f hF.frameInProof_30 hF.hSubringIdentity frameInProof.h hF.hFrameBound (frameInProof.eg ∘ finiteIndexInProof_26) (hF.injectiveFrame.comp hJi)
    (hInt J0Impl.card finiteIndexInProof_26)
  obtain ⟨hps, hpB⟩ := hpullImpl S' hs' hB'
  have hpS : ArgCondition_2 (frameInProof.pull CharZeroSubmoduleCondition S') S := hRInProof hps hEmb_2
  have hmax : ∀ v, v ∈ Loc T (frameInProof.pull CharZeroSubmoduleCondition S') → v ∉ Loc T NumberFieldFinrankCondition_7 → False := by
    intro v hvImpl submoduleZMod_125
    rw [varsX_3 _ (hRInProof hps hSumUnivSixIdentity) hpB] at hvImpl
    exact submoduleZMod_125 hvImpl
  rcases hex with hw | ⟨hk1Impl, hrel⟩ | ⟨hAlgebraMapNeZero, hl1Impl, hclImpl⟩ | h4 | ⟨hk1Impl, h5⟩
  ·
    obtain ⟨v, submoduleZMod_125, hvImpl⟩ := zetaInProof_9 D T N CharZeroSubmoduleCondition g (Loc T NumberFieldFinrankCondition_7) Pm frameInProof hT hF S' hs' hw
    exact (hmax v hvImpl submoduleZMod_125).elim
  ·
    refine ⟨frameInProof.pull CharZeroSubmoduleCondition S', hpS, hpB, hk1Impl, Or.inl ?_⟩
    have h2 := zetaInProof_8 D T N CharZeroSubmoduleCondition g (Loc T NumberFieldFinrankCondition_7) Pm frameInProof hT hF J0Impl.card finiteIndexInProof_26 hJi S' hs' hrel
    rwa [hUnivIdentity_17] at h2
  ·
    obtain ⟨v, submoduleZMod_125, hvImpl⟩ := zetaInProof_10 D T N CharZeroSubmoduleCondition g (Loc T NumberFieldFinrankCondition_7) Pm frameInProof hT hF hl1Impl.symm hAlgebraMapNeZero S' hs' hclImpl
    exact (hmax v hvImpl submoduleZMod_125).elim
  ·
    exact (zetaInProof_7 subgroupInProof_2 D T N CharZeroSubmoduleCondition g (Loc T NumberFieldFinrankCondition_7) Pm frameInProof J0Impl.card finiteIndexInProof_26 hT hDimEqAdd hF hUnivEqBy_4 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', locB, hR'', hC''⟩ := zetaInProof_12 decayLog subgroupInProof_2 pf D T N CharZeroSubmoduleCondition g (Loc T NumberFieldFinrankCondition_7) Pm frameInProof J0Impl.card
      finiteIndexInProof_26 δ hk1Impl hJi hT hDimEqAdd hF hUnivEqBy_4 hδ hdegImpl S' hs' hB' h5
    exact ⟨S'', hRInProof hs'' hpS, locB, hk1Impl, Or.inr ⟨g', hR'', hC''⟩⟩

theorem hRInProof_2 : UnlikelyIntersections.GL.SubgroupModelCondition_4 := decayLogSubgroup

theorem submoduleIdentityLie : UnlikelyIntersections.GL.ModelSequenceOfBlowupsCondition := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n), SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → CardCondition_29 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n), SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S →
      CardCondition_29 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (ContinuousDifferentiableCondition D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : SequenceOfBlowups_2 D.n 0) (δ : ℕ), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, FilterMvPolynomialCondition δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subsetRfl S, hB, le_rfl, by simp⟩
        · intro J zetaInProof_4 _ ih2 hc
          obtain ⟨S1, naturalInProof_38, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨S2Impl, hs2Impl, hB2, -, aMemB⟩ := hL D T N S1 g (k + 1) J hT (subringCondition_15 hR hs1) hB1
            (cardCondition_24 hK hs1) (hc J (Finset.mem_insert_self J zetaInProof_4))
          rcases aMemB with ⟨derivationInProof_10, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨S2Impl, max naturalInProof_38 derivationInProof_10, hRInProof hs2Impl hs1, hB2, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact monoInProof_15 hrel (le_max_right _ _)
            · exact monoInProof_15 (monoInProof_11 (hr1 J' hJ') hs2Impl) (le_max_left _ _)
          · exact (h0 S2Impl g' hR' hB2 (leRflCardEqOne _ S2Impl g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hJImpl => (Finset.mem_powersetCard.mp hJImpl).2)
      exact ih S' g (subringCondition_15 hR hs') hB'
        ⟨δ, hδ, fun J hJImpl => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJImpl⟩)⟩
  exact key (4 * D.n) S g hR hB (cardConditionCard S g)

end

end UnlikelyIntersections.GL.HRSubsetEmptyTheory
