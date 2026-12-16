import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData
import P.ArithmeticMiyaokaYau.SlopeInequalities.WBound

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace ValCondition_30

theorem infinitePlaceLeLogHeight (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hvImpl : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → AlgebraicClosureCarrier)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mulLeMax_3 {s : ℕ} (b u : Fin s → AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier) (π : Fin s × Fin s) :
    mvPolynomialInProof_3 b (fun i => c * u i) π = c * mvPolynomialInProof_3 b u π := by
  unfold mvPolynomialInProof_3; ring

theorem mulEqAdd_60 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) {s : ℕ} (b u : Fin s → AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier)
    (η : K) : evalEqZero X b (fun i => c * u i) η = c * evalEqZero X b u η := by
  unfold evalEqZero; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem cardGt_3 {s : ℕ} (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (b : Fin s → AlgebraicClosureCarrier) (hb : Function.Injective b) (w : Fin s → AlgebraicClosureCarrier)
    (p : AlgebraicClosureCarrier) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (mvPolynomialInProof_3 b w (i, j) - mvPolynomialInProof_3 b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (mvPolynomialInProof_3 b (fun t => p * w t) (i, j) - mvPolynomialInProof_3 b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [mulLeMax_3, mulLeMax_3, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end ValCondition_30

theorem valCondition_8 : ValCondition_30 := by
  intro V hPL hRP extInProof_5 hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u branchInProof_31 G q v β l hP hM hn₀ hn₁ hA hvImpl hq hlq hOneLeMul_4 hG
  have hValuationDistinct_3 : ∀ x, v x = (β x : ℝ) := fun x => congrFun hvImpl x
  have hna : IsNonarchimedean v := hA.1
  have hupImpl : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have aevalInProof_94 : β (up q) < 1 := by
    have := (hA.valuationLtOne_8 q).2 hlq
    rw [hValuationDistinct_3] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have hValueNeZero : P.π l ≠ 0 := fun h => by
    have := P.aIdentity l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero hValueNeZero hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have cardCondition := hM.fin v hna (P.p l) (P.prime l) (hA.oneStrictBound_8 (P.lt l))
  have argumentInProof_10 := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero cardCondition
  have hsub : ∀ φ ∈ mulEqCol v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact extInProof_5 K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ aevalInProof_94 hG φ (by rw [← hvImpl]; exact hφ)
  refine ⟨hupImpl, fun w hw => ?_, fun η' existsCongr a => ?_⟩
  · rw [hvImpl]; exact hG.isOpenMemTarget w hw
  · rw [Real.exp_log hB]
    have hLe_52 := (hsub _ existsCongr).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA hOneLeMul_4 η' existsCongr
    obtain ⟨ξ, hξ⟩ := (V.valuationInProof_13 AlgebraicClosureCarrier K X s b hP.branch).1 (u a)
    rw [← hξ _ hLe_52, map_sum]
    refine ValCondition_30.infinitePlaceLeLogHeight v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨hR2Impl, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ hR2Impl]
    obtain ⟨d, hd⟩ := hRP F K n C X s N b (u a) hP (fun γ i j h => hM.zMod_5 γ i j h a) (q' i) hR2Impl (hq' i).1.2
    have hlt := V.valuationInProof_18 AlgebraicClosureCarrier K X s b hP.branch β (q' i) hR2Impl (fun t => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a t) hgs
      (fun π => by
        rw [ValCondition_30.mulLeMax_3]
        have := argumentInProof_10.2 a π
        rw [hValuationDistinct_3] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := ValCondition_30.cardGt_3 v b hP.points.inj (u a) _ (cardCondition.ratio a) i' j l'
          (by rw [hValuationDistinct_3, hValuationDistinct_3]; exact_mod_cast h)
        rw [hValuationDistinct_3] at this; exact_mod_cast this)
    rw [ValCondition_30.mulEqAdd_60, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : AlgebraicClosureCarrier) * up d) < 1 := by rw [hValuationDistinct_3]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : AlgebraicClosureCarrier) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have hd1Impl : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.valuationIffComap _ _).2 (P.top l _ ((hA.valuationLtOne_8 _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 hd1Impl (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end Arithmetic.Parshin.PluricanonicalDegree
