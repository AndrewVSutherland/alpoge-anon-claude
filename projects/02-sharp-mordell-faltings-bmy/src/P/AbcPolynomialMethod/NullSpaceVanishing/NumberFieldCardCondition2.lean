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

def NumberFieldCardCondition_35 : Prop := ArithmeticAllDegreesFormCondition_7 → NumberFieldMvPolynomialCondition_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCondition ι Unit s k),
    (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCondition k ((Q + 1) * CardNatAbsCondition.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → MaxSubgroupCondition x (fun j _ => g j) τ γ →
    logFinrank_4 n F ≤ J → (∀ l, logFinrank_4 n F ≤ τ l * J ∧ RedBaseCondition n (y l)) →
    (∀ i, ∃ P : MvPolynomial ι ℤ, ρ i = MvPolynomial.map (Int.castRingHom _) P) →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)

open NumberFieldCardCondition_5 in
theorem flatHJ : NumberFieldCardCondition_35 := by
  intro flat mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3Impl ofNatCond hAddLeL Q J pl w g τ γ M q y e ρ x hJImpl hτ hw hyeImpl hρ hQQ_2 hA hF hy hint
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
  have finsuppSingle_53 : ∀ v, (∀ i, v ≠ .inr (.inl i)) → ∀ l, ∃ c : ℤ, elimTraceEnd (s := s) (k := k) n y ρ pl v l = c := by
    intro v hvImpl l
    rcases v with _ | i | ⟨i, gp⟩
    · exact ⟨0, Int.cast_zero.symm⟩
    · exact absurd rfl (hvImpl i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact ⟨(gp m : ℕ), (Int.cast_natCast _).symm⟩
      · obtain ⟨P, hP⟩ := hint c
        refine ⟨eval (fun m => ((gp m : ℕ) : ℤ)) P, ?_⟩
        change eval (fun m => ((gp m : ℕ) : 𝓞 F)) (ρ c) = Int.castRingHom _ _
        rw [hP, eval_map, eval₂_comp]
        exact congrArg (eval₂ _ · P) (funext fun m => (Int.cast_natCast _).symm)
      · exact ⟨(gp (pl j) : ℕ), (Int.cast_natCast _).symm⟩
      · by_cases hji : j ≤ i
        · exact ⟨(gp m : ℕ), (ite_eq_left hji).trans (Int.cast_natCast _).symm⟩
        · exact ⟨0, (ite_eq_right hji).trans Int.cast_zero.symm⟩
      · exact ⟨0, Int.cast_zero.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hF, fun l => ?_, fun v l => ?_, finsuppSingle_53⟩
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
  · have main : ∀ m, logFinrank_4 n F ≤ (maxSubgroup x m : ℝ) * J := fun m => (hy m).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hA2 m).1, one_div_pos.2 hIdealEqPosOfNeZero]) hJ0Impl)
    have one : logFinrank_4 n F ≤ ((1 : ℝ≥0) : ℝ) * J := by rwa [NNReal.coe_one, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    exacts [main m, one, one, main m, one]
  · have zero : RedBaseCondition n (0 : 𝓞 F) := Int.cast_zero (R := 𝓞 F) ▸ (flat (𝓞 F) n).1 0
    by_cases hvImpl : ∀ i, v ≠ .inr (.inl i)
    · obtain ⟨c, hc⟩ := finsuppSingle_53 v hvImpl l
      exact hc ▸ (flat (𝓞 F) n).1 c
    · obtain ⟨i, rfl⟩ : ∃ i, v = .inr (.inl i) := by simpa using hvImpl
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact (hy m).2
      · exact zero
      · exact (hy (pl j)).2
      · change RedBaseCondition n (if j ≤ i then y m else 0)
        split_ifs
        exacts [(hy m).2, zero]
      · exact zero

theorem memMapLengthMap : RulesConditionSubgroupElimCondition := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic.ConstantTuple.RuleSystem.Over
