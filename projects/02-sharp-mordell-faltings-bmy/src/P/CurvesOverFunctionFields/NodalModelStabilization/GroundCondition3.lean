import P.CurvesOverFunctionFields.NodalModelStabilization.CenterInvariant

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

open InjOnOfInjectiveInjIffTheory in
theorem groundCondition_13 : GroundCondition_31 := by
  intro _ _ extInProof_4 hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ hoverImpl
  have hordImpl : ∀ (f : F) (γ γ' : S.endInProof), γ = γ' → γ.2.valuationIdentity (M.red γ.1 f) = γ'.2.valuationIdentity (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have hval2 : ∀ β : D.topPos.endInProof, (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T → S.val (S.topInProof (S.toExtInProof_4 T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.toExtInProof_4 T (D.topInProof β) = S.next T (S.toExtInProof_4 T β) := D.spec β
    have h2' : M.v (S.toExtInProof_4 T (D.topInProof β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T
    · have hf : S.toExtInProof_4 T (D.topInProof β) = S.signIdentity (S.toExtInProof_4 T β) := hs.trans (signIdentityIdentity hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.endInProof_2 D sp p).Over x β), x.valuationIdentity a) =
          ∑ᶠ (x) (_ : M.DualNumberInProof (S.topInProof (S.toExtInProof_4 T β)).1 x), x.valuationIdentity a :=
        finsum_congr fun x => by rw [propext ((hoverImpl β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.topPos.rangeBound ↔ S.signIdentity (S.toExtInProof_4 T β) ≠ S.toExtInProof_4 T β := by
        rw [D.topPos.rangeBoundIffOnePoint]
        constructor
        · intro h e; apply h; apply injectiveInProof_96; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.toExtInProof_4 T) e
      rw [hsum, extInProof_4 L Ω F t hB X b S M hM _ (rangeBoundMembership (η := S.toExtInProof_4 T β) β.1.2 hj) (hval2 β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.topPos.rangeBound
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (hordImpl _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.toExtInProof_4 T (D.topInProof β) = S.topInProof (S.toExtInProof_4 T β) := hs.trans (topIdentity_31 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.endInProof_2 D sp p).Over x β), x.valuationIdentity a) =
          ∑ᶠ (x) (_ : M.Over x (S.toExtInProof_4 T β)), x.valuationIdentity a :=
        finsum_congr fun x => by rw [propext ((hoverImpl β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.topPos.rangeBound ↔ S.toExtInProof_4 T β ∈ S.rangeBound := by
        rw [D.topPos.rangeBoundIffOnePoint, S.rangeBoundIffOnePoint]
        constructor
        · intro h e; apply h; apply injectiveInProof_96; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.toExtInProof_4 T) e
      rw [hsum, hM.slope (S.toExtInProof_4 T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.topPos.rangeBound
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (hordImpl _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have generalType : ∀ hValuePos_30 : S.endInProof, hValuePos_30.1 ∈ T → M.idealMvPowerSeries hValuePos_30 = M.idealMvPowerSeries γ → ∃ β, ∀ a ∈ (M.endInProof_2 D sp p).idealMvPowerSeries β, w a ≤ 1 := by
      intro hValuePos_30 h0 hO
      obtain ⟨δ, hδ, hValueNonneg⟩ := yIdentity_4 hT h0
      have hTBound_4 : δ.1 ∈ T := by rw [hValueNonneg]; exact h0
      refine ⟨placeInProof (γ := S.topInProof δ) (hT.matrixInProof_15 δ hδ hTBound_4), fun a ha => ?_⟩
      obtain ⟨ha1Impl, ha2Impl, ha3Impl⟩ := ha
      have hj : (S.topInProof (S.topInProof δ)).1 ∈ T := by rw [S.hTopIdentity]; exact hTBound_4
      have hj' : (S.topInProof (S.toExtInProof_4 T (placeInProof (γ := S.topInProof δ) (hT.matrixInProof_15 δ hδ hTBound_4)))).1 ∈ T := hj
      have hf : S.toExtInProof_4 T (D.topInProof (placeInProof (γ := S.topInProof δ) (hT.matrixInProof_15 δ hδ hTBound_4))) = S.signIdentity (S.topInProof δ) :=
        (D.spec _).trans (signIdentityIdentity hj')
      have hOneIdentity_14 : M.v (S.signIdentity (S.topInProof δ)).1 a ≤ 1 := by
        have := ha3Impl
        change M.v (S.toExtInProof_4 T (D.topInProof (placeInProof (γ := S.topInProof δ) (hT.matrixInProof_15 δ hδ hTBound_4)))).1 a ≤ 1 at this
        rwa [hf] at this
      have hstar : ∀ x, M.DualNumberInProof (S.topInProof (S.topInProof δ)).1 x → x.oneLeFinrank 0 a := fun x hx =>
        ha1Impl x (((hoverImpl _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.topInProof δ) (S.topMemRangeBound.mpr hδ) (hval2 _ hj') a hstar ha2Impl hOneIdentity_14 hValuePos_30
        (by rw [S.hTopIdentity, hValueNonneg])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact generalType γ h1 rfl
    by_cases h2 : (S.topInProof γ).1 ∈ T
    · exact generalType (S.topInProof γ) h2 (M.topIdentity_4 γ)
    refine ⟨placeInProof (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨ha1Impl, ha2Impl, ha3Impl⟩ := ha
    have h2' : (S.topInProof (S.toExtInProof_4 T (placeInProof (γ := γ) h1))).1 ∉ T := h2
    have hf : S.toExtInProof_4 T (D.topInProof (placeInProof (γ := γ) h1)) = S.topInProof γ := (D.spec _).trans (topIdentity_31 h2')
    have hOneIdentity_14 : M.v (S.topInProof γ).1 a ≤ 1 := by
      have := ha3Impl
      change M.v (S.toExtInProof_4 T (D.topInProof (placeInProof (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => ha1Impl x (((hoverImpl _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), ha2Impl, hOneIdentity_14⟩

end Arithmetic.FunctionFieldCurves.SkelParTheory
