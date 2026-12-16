import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree
open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem funPropClear : ValCondition_27 := by
  intro pl V hF cg factorialBoundIdentity lm ⟨c₁, algebraMapIdentity_3, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν rankOneInProof hmo hgen hg h₀ h₁ hodd logHeightLeNum ⟨κ, hκ, hHbasisApplyFinrankBound, hAlgebraMapEqZeroLtIff⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using hHbasisApplyFinrankBound ∅
  have hn : 0 ≤ ∑ l ∈ S, dNotMemAdjoin l := Finset.sum_nonneg fun l _ => (P.valuePos_17 l).le
  have hJImpl : 0 ≤ (J : ℝ) * (B + valuationLtOne_5 F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, dNotMemAdjoin l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) dNotMemAdjoin fun l _ =>
      ⟨(P.valuePos_17 l).le, fun _ => (P.valuationDistinct_7 l).le.trans (Real.one_le_exp (P.valuePos_17 l).le)⟩
    have complexInProof_12 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have y1Impl := hz l hl ()
      rw [← P.size] at y1Impl
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have hRLeY := l.add_le (z ()) (P.π l - z ())
      have maxInProof : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right y1Impl.le] at y2
      rw [add_sub_cancel, maxInProof] at hRLeY
      exact le_antisymm y2 ((le_max_iff.1 hRLeY).resolve_right y1Impl.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans complexInProof_12, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.aIdentity l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans complexInProof_12, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * dNotMemAdjoin l))) →
          (∀ w ∈ toNNRealIdentity n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, HermiteCondition v l → ⇑v = Val.logHeightLeFinrank_2 β →
            ValuationCondition β X b (toNNRealIdentity n₀ n₁) (valuationStrictBound e c) (ν l).ν ∧ SecNilIsNilpotentSecData v X n₀ n₁ (valuationStrictBound e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, hvImpl, ht, ev, valuationAlgebraMap_5⟩ := hAlgebraMapEqZeroLtIff l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have continuousLinearMapInProof := factorialBoundIdentity F K n C X s N g _ b l _ G rankOneInProof hgen hg (fun w => wBound h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) rankOneInProof.branch hgen hg (fun w => wBound h₀ h₁)
      (by simp [toNNRealIdentity]) logHeightLeNum (fun w hw => (g1 w (wBound h₀ h₁ hw)).2) continuousLinearMapInProof hvImpl ht ev valuationAlgebraMap_5
    have lq : l q < 1 := hq'' l hl ▸ P.valuationDistinct_7 l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨k1Impl, k2Impl, k3⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨k1Impl, fun v β hvImpl hβ => ⟨k2Impl v β hvImpl hβ, powLeOnePowLePowOfLeOne hvImpl.1 (b := b) ((hvImpl.valuationLtOne_8 q).2 lq).le (ν l).natAbsLeSubgroup
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (continuousLinearMapInProof v β hvImpl hβ).isOpenMemTarget _ (by simp [toNNRealIdentity]))
      (hβ ▸ (k2Impl v β hvImpl hβ).isOpenMemTarget _ (by simp [toNNRealIdentity])) (by simpa only [map_pow] using k3 v hvImpl)
      (g2 n₀ n₁ h₀ h₁ hodd q v hvImpl lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * dNotMemAdjoin l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.valuePos_17 l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have complexInProof_12 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1) := fun w => by
    have y1Impl := hHbasisApplyFinrankBound S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (complexInProof_12 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (complexInProof_12 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v hvImpl k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.valuationInProof_4 AlgebraicClosureCarrier v (oneBound_29 hvImpl.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l rankOneInProof hmo (by omega) hodd hvImpl hβ hq
    (hq'' l hl ▸ P.valuationDistinct_7 l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β hvImpl hβ).1, ((h3 l hl).2 v β hvImpl hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.heightConjectureIffRoot, hγ, logHeightLeNum w hw i γ hγ]

end Arithmetic.EffectiveFormImpl
