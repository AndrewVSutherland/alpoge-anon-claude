import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem classDichotomyEffective {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : ClassDichotomyEffective P) : ClassDichotomyEffective P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem isStableClassIsOscillatingClass {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : dominantDegree β Q = 0) : IsStableClass β Q ∨ IsOscillatingClass β Q := by
  by_cases hL : ∃ m, dominantLead β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have hdegImpl : ∀ i ∈ dominantIndices β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ dominantDegree β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have nonnegativeLeMax : dominantPart β Q x m = dominantLead β Q m := by
      unfold dominantPart dominantLead
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, hdegImpl i hi]
      simp
    rw [nonnegativeLeMax]
    exact hL m

theorem classFormExistsClassFormCount_2 (overIndep_2 : InjectiveExpPolySumCondition) (hBd : IsRecurrenceSkolemPeriodCondition_2)
    (initInProof_4 : ArithmeticRothCondition_37) (hRoot : IsRecurrenceSkolemPeriodCondition_7) (sigmaInProof_5 : IsRecurrenceSkolemPeriodCondition_3)
    (initInProof_3 : ArithmeticRothCondition_36) (signThresholdEffective_3 : SignThresholdEffective)
    (computableCondition_150 : ComputableCondition_30) (computableCondition_149 : ComputableCondition_17) (computableCondition_151 : ComputableCondition_43)
    (initInProof_2 : ComputableConditionClassDichotomy) (leadInProof_7 : ClassDichotomyEffectivePositivity)
    (listHeightImpl : InitIsRecListCondition) :
    ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityStableOrOscillating ∧
      PositivitySimpleDominant ∧ PositivityTame ∧ PositivityOrderFive := by
  have atNatCast : IsRecurrenceSkolemPeriodCondition := initInProof_4 overIndep_2 hBd
  have boundsInProof : IsRecurrenceSkolemPeriodCondition_5 := initInProof_3 atNatCast hRoot sigmaInProof_5
  have hT : ClassDichotomyEffective fun _ β Q => IsTameClass β Q := initInProof_2 boundsInProof computableCondition_150 computableCondition_149 computableCondition_151
  have hSLImpl : ClassDichotomyEffective fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q :=
    classDichotomyEffective (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have numInProof_5 : ClassDichotomyEffective fun _ β Q => dominantDegree β Q = 0 :=
    classDichotomyEffective (fun _ _ _ h => isStableClassIsOscillatingClass h) hSLImpl
  refine ⟨?_, ?_, signThresholdEffective_3, ⟨hSLImpl, leadInProof_7 _ hSLImpl⟩, leadInProof_7 _ numInProof_5, ⟨hT, leadInProof_7 _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := hBd k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (atNatCast k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (leadInProof_7 _ hT).1
    obtain ⟨g, hg, hgcImpl⟩ := (leadInProof_7 _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have hclImpl : ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
      intro r hr s β Q hform _
      right; right; left
      have hc := (atNatCast _ _ _ _ (listHeightImpl a init hl) r hr s β Q hform).1
      have hsub : dominantCount β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold dominantCount dominantIndices
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl hclImpl, hgcImpl a init hl hclImpl⟩

end Arithmetic.Roth.Positivity
