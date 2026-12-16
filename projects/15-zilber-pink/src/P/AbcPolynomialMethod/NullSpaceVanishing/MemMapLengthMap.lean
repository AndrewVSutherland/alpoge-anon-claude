import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.DivLeDivOfNonnegLeftHQ

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2 DivLeDivOfNonnegLeftHQTheory modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
variable [CardNatAbsCondition]

namespace NumberFieldCardCondition_5

variable {F : Type} [Field F] [NumberField F]

theorem arithmeticEqLog (a : ℤ) : varLocalHeight (a : 𝓞 F) = intLogHeight a := by
  unfold varLocalHeight intLogHeight
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, valueEqZero_128]

theorem logBound_133 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    varLocalHeight (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : varLocalHeight (a : 𝓞 F) = intLogHeight (a : ℤ) := by rw [← arithmeticEqLog (F := F), Int.cast_natCast]
  rw [e]; exact logBound_44 k h

theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJImpl : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end NumberFieldCardCondition_5

open NumberFieldCardCondition_5 in
theorem cardConstantSizeC : NumberFieldCardCondition_5 := by
  intro mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3Impl ofNatCond hAddLeL Q J pl w g τ γ M q y e ρ x hJImpl hτ hw hyeImpl hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivIdentity, hL⟩ := valueEqZero_23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardNatAbsCondition.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardNatAbsCondition.sz k : ℝ) ≤ J := by exact_mod_cast hJImpl
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardNatAbsCondition.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Impl : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ 2 / (CardNatAbsCondition.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardNatAbsCondition.sz k : ℝ) ≤ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardNatAbsCondition.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := CardNatAbsCondition.factorialBound k; omega)
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (CardNatAbsCondition.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inlInProof_57 m]
  have htT : ∀ l, 1 / (CardNatAbsCondition.sz k : ℝ) ≤ (subgroupInProof_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (traceEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBImpl (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have heightLeFinrank : ∀ l, (Q:ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Impl (hyeImpl l).2
  have hz0Impl : ∀ l : subgroupInProof ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((subgroupInProof_14 (κ := κ) x l : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Impl
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * varLocalHeight a ≤ J → (Q:ℝ) * (varLocalHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hNormStrictBound : (Q:ℝ) * varLocalHeight (0 : 𝓞 F) ≤ J := by rw [valueEqZero_33, mul_zero]; exact hJ0Impl
  have hnatImpl : ∀ a : ℕ, a ≤ gBImpl (Fintype.card ι) n k s → (Q:ℝ) * varLocalHeight (a : 𝓞 F) ≤ J := fun a ha =>
    intermediateFieldBound hAevalGtElim (logBound_133 k ha) hL hOneDivIdentity hIdealEqPosOfNeZero hJ'
  have hplImpl : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyeImpl (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0Impl
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((subgroupInProof_14 (κ := κ) x l : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J ∧
      (Q : ℝ) * (varLocalHeight (elimTraceEnd (s := s) (k := k) n y ρ pl v l) -
        ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hasDerivAtGtAeval hJ0Impl (hyeImpl m).1 (hA2 m).1 he1, heightLeFinrank m⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨arrIdentity NNReal.coe_one hJ0Impl (hplImpl j) hHQQ_5, heightLeFinrank (pl j)⟩
    · by_cases hji : j ≤ i
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have logHeightLeFinrank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hvImpl, logHeightLeFinrank]; exact ⟨hasDerivAtGtAeval hJ0Impl (hyeImpl m).1 (hA2 m).1 he1, heightLeFinrank m⟩
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have logHeightLeFinrank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvImpl, logHeightLeFinrank]; exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ (hnatImpl _ (hgp gp m))⟩
    · exact ⟨hz0Impl _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos F ι k _ (gBImpl (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivIdentity hJ')⟩
    · exact ⟨hz0Impl _, hs0 _ (hnatImpl _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hvImpl]; exact ⟨hz0Impl _, hs0 _ (hnatImpl _ (hgp gp m))⟩
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvImpl]; exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
  · intro v hvImpl
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvImpl i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupInProof_25 κ x i l = subgroupInProof_14 (κ := κ) x l ∨
      (subgroupInProof_25 κ x i l = 0 ∧ elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupInProof_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupInProof_10]) hl
      · exact absurd (by simp [subgroupInProof_10]) hl
      · exact absurd (by simp [subgroupInProof_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupInProof_10, h])
        exact ite_eq_right hji
      · exact absurd (by simp [subgroupInProof_10]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * normFinrank (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J
    obtain ⟨-, hWMemM, hwJ⟩ := hw i i.2
    rw [hQQ_2 i i.2]
    exact ⟨hWMemM, mulBoundInProof_16 NNReal.coe_one hJ0Impl hwJ hHQQ_5⟩

theorem memMapLengthMap : RulesConditionSubgroupElimCondition := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic.ConstantTuple.RuleSystem.Over
