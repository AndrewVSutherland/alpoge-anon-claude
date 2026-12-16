import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.SubmoduleEqBoth

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : GenElimCondition L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0} {e : Fin r → V}

theorem submoduleEqBoth_4 (hCoeffMemL : NormValuationMeanVData) (hG : ProjectiveVarietiesCondition_2) (hbase : ElimInrCondition L t) (htwImpl : ValuationFilterCondition_2 N σ j ν ν' e)
    (linearIndependentInProof_57 : LinearIndependent Ω (j ∘ e)) (b : FieldPointAbsoluteValueStrictData L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (tagIdentity_2 N σ j ν ν' e b) = both Ω j e ∧ PeriodPairMatrixPrimData b.1 (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) = r * arithmeticPair N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ expLenTagIdentity N σ j ν ν' e b p ∧
        Real.exp (-arithmeticPair N σ b) * expLenTagIdentity N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := hCoeffMemL.mean L Ω t hbase
  obtain ⟨H, hH, appendInProof_8⟩ := sumGt_25 N (hCoeffMemL.degree L Ω t hbase V V V) b htwImpl.ind htwImpl.mvPolynomialDistinct
    (htwImpl.spanRange_3.1 b) (htwImpl.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hfsImpl := submoduleIdentity_177 appendInProof_8 htwImpl.ind hfe
  have hSumEqUniv := sumGt_23 hM htwImpl hcol hH appendInProof_8
  have submoduleSpanInProof_56 := submoduleIdentity_177 hSumEqUniv linearIndependentInProof_57 fun i => submoduleMembership_75 htwImpl (hfe i)
  have hInjectiveGt : arithmeticPair N σ b = b.mvPolynomialIdentity N := by
    unfold arithmeticPair
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.valuationIdentity_2 N b
  obtain ⟨hPosIffNeZeroIdentity, hw1, hExpEqExpLog_2⟩ := expIdentity_134 hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hPosIffNeZeroIdentity
  have hexpImpl : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-arithmeticPair N σ b) := by rw [hInjectiveGt, hExpEqExpLog_2]
  refine submoduleEqBoth_2 hfsImpl submoduleSpanInProof_56 hexpImpl (by rw [hInjectiveGt, hw])
    (submoduleIdentity_125 hG (hCoeffMemL.norm Ω (V × V') (V × V') b.1) appendInProof_8 hSumEqUniv hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [botTop, Fin.append_left]
      exact tagIdentityIffSubmodule.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (appendInProof_8.apply i).le, (hSumEqUniv.apply i).le⟩)
    | right i =>
      simp only [botTop, Fin.append_right]
      refine tagIdentityIffSubmodule.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [UnivSupCondition.smul appendInProof_8 w (Submodule.subset_span ⟨i, rfl⟩), appendInProof_8.apply i, hSumEqUniv.toFunEqZero, mul_one,
        max_eq_left zero_le, hexpImpl]
  · rw [hfsImpl, submoduleSpanInProof_56]
    exact tagIdentitySubsetBoth htwImpl b
  · intro p hp
    rcases tagIdentityIffSubmodule.mp hp with ⟨hvImpl, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := sumIdentity_254 N hH appendInProof_8.linearIndependentGtPow hvImpl
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => htwImpl.heightConjectureIffRoot _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := UnivSupCondition.addBound_9 appendInProof_8 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact subBound_35 hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← hexpImpl] at h3
        exact_mod_cast h3
      exact sumIdentity_345 appendInProof_8 hSumEqUniv (hfsImpl ▸ h1) (submoduleSpanInProof_56 ▸ h2) hs hw1.le

theorem submoduleEqBoth_3 (hCoeffMemL : NormValuationMeanVData) (hG : ProjectiveVarietiesCondition_2) (hbase : ElimInrCondition L t) (htwImpl : ValuationFilterCondition_2 N σ j ν ν' e)
    (linearIndependentInProof_57 : LinearIndependent Ω (j ∘ e)) (submoduleSpanInProof_55 : SubmoduleSpanCondition_2 ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : FieldPointAbsoluteValueStrictData L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (tagIdentity_2 N σ j ν ν' e b) = both Ω j e ∧ PeriodPairMatrixPrimData b.1 (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) = r * arithmeticPair N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ expLenTagIdentity N σ j ν ν' e b p ∧
        Real.exp (-arithmeticPair N σ b) * expLenTagIdentity N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, appendInProof_8⟩ := sumGt_25 N (hCoeffMemL.degree L Ω t hbase V V V) b htwImpl.ind htwImpl.mvPolynomialDistinct
    (htwImpl.spanRange_3.1 b) (htwImpl.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hfsImpl := submoduleIdentity_177 appendInProof_8 htwImpl.ind hfe
  obtain ⟨s, f', hs, hSumEqUniv⟩ := submoduleSpanInProof_55.1 b
  have hr : s = r := by
    have h1 := PeriodPairMatrixPrimData.finrankIdentity_3 hSumEqUniv hs
    rw [finrank_span_eq_card linearIndependentInProof_57, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have hInjectiveGt : arithmeticPair N σ b = 0 := by
    unfold arithmeticPair
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have hexpImpl : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-arithmeticPair N σ b) := by simp [hInjectiveGt]
  refine submoduleEqBoth_2 hfsImpl hs hexpImpl (by rw [hInjectiveGt, map_one, valueEqZero_15])
    (submoduleIdentity_125 hG (hCoeffMemL.norm Ω (V × V') (V × V') b.1) appendInProof_8 hSumEqUniv one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [botTop, Fin.append_left]
      refine tagIdentityIffSubmodule.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [appendInProof_8.apply i, hSumEqUniv.apply i, hInjectiveGt]
      simp
    | right i =>
      simp only [botTop, Fin.append_right]
      refine tagIdentityIffSubmodule.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, appendInProof_8.apply i, hSumEqUniv.toFunEqZero, hInjectiveGt]
      simp
  · rw [hfsImpl, hs]
    exact tagIdentitySubsetBoth htwImpl b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (tagIdentitySubsetBoth htwImpl b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases tagIdentityIffSubmodule.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [hInjectiveGt, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact sumIdentity_345 appendInProof_8 hSumEqUniv (hfsImpl ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

namespace Arithmetic.FunctionFieldCurves.Pair

open PairAppendRightTheory

theorem hbaseInProof_2 : FinrankConditionCutOutInWeight_7 := by
  intro hCoeffMemL hG naturalInProof_50 L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e htwImpl b
  obtain ⟨linearIndependentInProof_57, submoduleSpanInProof_55, -⟩ := naturalInProof_50 L Ω t hbase N σ V V' r j ν ν' e htwImpl
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact submoduleEqBoth_4 hCoeffMemL hG hbase htwImpl linearIndependentInProof_57 b hcol
  · exact submoduleEqBoth_3 hCoeffMemL hG hbase htwImpl linearIndependentInProof_57 submoduleSpanInProof_55 b hcol

end Arithmetic.FunctionFieldCurves.Pair
