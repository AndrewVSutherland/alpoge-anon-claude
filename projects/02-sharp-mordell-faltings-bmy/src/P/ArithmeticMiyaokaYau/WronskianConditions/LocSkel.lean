import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem locSkel : ArithmeticConditionCondition_40 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ valueNeZero_2 μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.topIdentity ↔ β ∈ S.rangeBound ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.topIdentity, S.val (S.topInProof β).1 = 2 ∧ S.signIdentity β ∈ S.topIdentity := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.topIdentity, S.d (S.topInProof β).1 = 0 := fun β h =>
    (hS.2 _ (S.topMemRangeBound.mpr (en.1 h).1)).mpr (by rw [S.hTopIdentity]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.topIdentity, S.topInProof β ∉ S.topIdentity := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, E1Impl, E2, -, -⟩ := cardIdentity_7 S.signIdentity S.topIdentity (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.RangeBoundTopCondition_5 E := fun β h => ⟨(en.1 (E1Impl h)).1, fun h' => ne β (E1Impl h) (E1Impl h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr valueNeZero_2
  have mid : ∀ β ∈ E, M.SubmoduleSubmoduleConditionCondition b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.topInProof β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((iffUnfoldNegLeNegIff x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.evalEqPow.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.evalEqPow.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have U1Impl : ∀ β : S.endInProof, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have U2Impl : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.indepFunGt β h).1 i hi
  have ddImpl : ∀ β : S.endInProof, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have submonoidInProof_8 : ∀ β ∈ S.topIdentity, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((U1Impl β).1 h')
  have k1Impl : ∀ β ∈ S.topIdentity, β ∉ E → S₁.topInProof (e.up β) = e.up (S.topInProof β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (E1Impl h'')
  have k3 : ∀ β ∈ S.topIdentity, β ∉ E → S₁.signIdentity (e.up β) = S₁.topInProof (e.up (S.topInProof (S.signIdentity β))) ∧
      S₁.signIdentity (S₁.topInProof (e.up (S.topInProof (S.signIdentity β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, f4⟩ := fb β h
    have tt := (f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
    have w2Impl : S₁.val (S₁.topInProof (e.up β)).1 = 2 := by rw [k1Impl β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, continuousLinearMapInProof, subgroupInProof_2⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) w2Impl
    have : S₁.signIdentity (e.up β) = S₁.topInProof (e.up (S.topInProof (S.signIdentity β))) := by
      rcases (subgroupInProof_2 _ ((R.nodes _).mpr (S.topMemRangeBound.mpr f1))).mp (by rw [k1Impl β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.injectiveTop (e.up.injective (h2.trans (k1Impl β h h'))))).elim
      · rw [h2, S₁.hTopIdentity]
    exact ⟨this, this ▸ continuousLinearMapInProof⟩
  have submoduleZMod : ∀ β ∈ S.topIdentity, β ∉ E → S.signIdentity β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.rangeBound, γ.1 ∉ U → (∃ β ∈ S.topIdentity, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.topInProof (e.up β) ∨ γ = S₁.topInProof (e.up (S.topInProof β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.gEqInl γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((U1Impl β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, genusImpl L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have g0Impl := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, g0Impl] at this
    rw [e.genusImpl, R.val]
    exact ⟨g0Impl, by omega⟩
  have alt : ∀ γ ∈ S₁.rangeBound, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [ddImpl]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [FintFieldAlgRedData.next, if_neg (by rw [(R.cut β h').1]; exact U2Impl β h'), (R.cut β h').1, (r2 β h').1]
      · rw [FintFieldAlgRedData.next, if_pos (by rw [k1Impl β hβ h']; exact (U1Impl _).2 (d0 β hβ)), (k3 β hβ h').1,
          (R.cut _ (submoduleZMod β hβ h')).2, (r2 _ (submoduleZMod β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [FintFieldAlgRedData.next, S₁.hTopIdentity, if_neg (submonoidInProof_8 β (E1Impl hβ)), ddImpl]
      exact (en.1 (E1Impl hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (k3 _ (fa β (E1Impl hβ)).2 ((E2 β (E1Impl hβ)).mp hβ)).2
      rw [(fb β (E1Impl hβ)).2.2.1] at this
      rw [FintFieldAlgRedData.next, S₁.hTopIdentity, if_pos ((U1Impl _).2 (d0 β (E1Impl hβ))), this, ddImpl]
      exact (en.1 (fa β (E1Impl hβ)).2).2
  have heightConjectureIffRoot : S₁.GenusCondition_4 := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.genusImpl]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.indepFunGt β hβ).2.1⟩
  have ap : S₁.OrderDualCondition U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.gEqInl γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have oneMemPow : S.topInProof β ∈ S.topIdentity := en.2 ⟨S.topMemRangeBound.mpr n1, (hS.2 β n1).mp ((U1Impl β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.topInProof β ∈ E
    · have := (R.cut _ h').2
      rw [S.hTopIdentity] at this
      rw [this]
      exact U2Impl _ h'
    · have := k1Impl _ oneMemPow h'
      rw [S.hTopIdentity] at this
      rw [← this, S₁.hTopIdentity]
      exact submonoidInProof_8 _ oneMemPow
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, heightConjectureIffRoot, alt, fun γ hγ γ' hγ' hNeInProof h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [FintFieldAlgRedData.next, if_pos h, h'] at this
    rcases (heightConjectureIffRoot γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (ddImpl β ▸ h3)).elim
    · have a1 := submonoidInProof_8 β (E1Impl hβ)
      have a2 := (U1Impl _).2 (d0 β (E1Impl hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (hNeInProof (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.hTopIdentity, S₁.hTopIdentity]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.hTopIdentity, S₁.hTopIdentity]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (hNeInProof (h4.trans h5.symm)).elim
  · obtain ⟨n1, n2Impl⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at n2Impl
      exact lt_irrefl _ n2Impl
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact U2Impl β h'), EtaleCoordinates.lengthInProof, (R.cut β h').1, R.par]
        have := (hm β h').1.algebraMapEqMax valueNeZero_2 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [k1Impl β hβ h']; exact (U1Impl _).2 (d0 β hβ)), EtaleCoordinates.lengthInProof, k1Impl β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at n2Impl
      exact (lt_irrefl _ n2Impl).elim

end Arithmetic.Parshin.Loc
