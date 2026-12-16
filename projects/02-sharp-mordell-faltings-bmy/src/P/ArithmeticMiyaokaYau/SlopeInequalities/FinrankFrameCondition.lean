import P.ArithmeticMiyaokaYau.SlopeInequalities.FrameFinitePlaceCondition

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def FinrankFrameCondition_4 : Prop := ∀ d J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlacePrimePrimeData F) (X : Frame AlgebraicClosureCarrier K) (s r N g n₀ n₁ : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → IntMetricSpaceMulActionDepClass g J), BranchPointsPointsDimData C X b N →
  ZModInfFinAbsoluteValueData F b u η → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)) →
  valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ OddAbsoluteValueCondition C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    ElimExpCondition g n₀ n₁ c q (A * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, HermiteCondition v l → ∀ k,
      MonicCondition v X b n₀ n₁ (valuationStrictBound e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        SecNilIsNilpotentSecData v X n₀ n₁ (valuationStrictBound e (c k)) (up q) (κ l).ν (κ l).m 0

def FinrankFrameCondition_2 : Prop := ∀ d N₀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlacePrimePrimeData F) (X : Frame AlgebraicClosureCarrier K) (s r g n₀ n₁ : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), BranchPointsPointsDimData C X b N₀ → ZModInfFinAbsoluteValueData F b u η → genusImpl AlgebraicClosureCarrier K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)) →
  valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N₀ B → (∀ l, IntegralCondition C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    ElimExpCondition g n₀ n₁ c q (A * (B + ht b + valuationLtOne_5 F + 1)) ∧ ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * valuationEqOne_2 v b u r ≤ t * (R l * dNotMemAdjoin l + (2 * g - 2) * (P.hasDerivAtEqEta l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : AlgebraicClosureCarrier) = 1 ∧ ∃ k, MonicConditionMaxCondition v X b n₀ n₁ (valuationStrictBound e (c k)) (up q) J u
          (t * (R l * dNotMemAdjoin l + (2 * g - 2) * (P.hasDerivAtEqEta l - Real.log (l N₀.factorial))))

theorem patchPlain (pl : NumberFieldPlaceCondition) (V : Val.ModelCondition) (hF : SpaceContinuousOnCondition) (cg : FrameDimCondition_2) (factorialBoundIdentity : FrameFinitePlaceCondition_4) (lm : FrameFinitePlaceCondition_3) :
    FinrankFrameCondition_4 := by
  intro d J
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨A * (J + 2), by positivity, ?_⟩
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
          (∀ w ∈ toNNRealIdentity n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β →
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

theorem rangeSumNonneg (pl : NumberFieldPlaceCondition) (finsuppAntidiagIffDegree : CoordsPoleUnitAbsoluteValueData) (ce : FinrankFrameCondition_4) : FinrankFrameCondition_2 := by
  intro d N₀ J
  obtain ⟨A, hA, hce⟩ := ce d J
  choose Cb sizesInProof_6 hUnivGtGood using fun s => finsuppAntidiagIffDegree.supportLeLog d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => sizesInProof_6 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R rankOneInProof hmo hgen hg h₀ h₁ hodd logHeightLeNum depCondition_7 hR
  obtain ⟨S₀, hCardIdentity_4, hunImpl⟩ := hUnivGtGood s F hd b rankOneInProof.points
  have hν : ∀ l, ∃ κ : IntMetricSpaceMulActionDepClass g J, R l < 2 * g - 2 → OddAbsoluteValueCondition C X g l κ.ν κ.m ∧ κ.addBound_20 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, hcert⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν rankOneInProof hmo hgen hg h₀ h₁ hodd logHeightLeNum depCondition_7
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, dNotMemAdjoin l + valuationLtOne_5 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + valuationLtOne_5 F + 1) := by
    have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := depCondition_7; simpa using h ∅
    have y1Impl : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => sizesInProof_6 s) (Finset.mem_range.2 (by have := rankOneInProof.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.valuePos_17 l).le).trans hCardIdentity_4
    have hRLeY : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + valuationLtOne_5 F + 1) :=
      mul_le_mul y1Impl (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce hUnivGtGood
  intro v l t hvImpl ht e
  have ha : HermiteCondition v l := ⟨hvImpl, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := finsuppAntidiagIffDegree.pole v s r b u
  obtain ⟨p2, p3Impl⟩ := p2 hvImpl _ (P.prime l).ne_zero (hmo.fin v hvImpl _ (P.prime l) (ha.oneStrictBound_8 (P.lt l)))
  have hn := P.valuePos_17 l
  have hr := P.valueNonneg_121 l
  have inlInr : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.finitePlaceLeOne _).1 (by simpa using oneBound_29 hvImpl N₀.factorial)
  have hN := Real.log_nonpos inlInr.le hN1
  have hR0Impl : 0 ≤ R l * dNotMemAdjoin l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.oneBound_32)) (mul_nonneg zero_le_three κ.valueNonneg_102)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.hasDerivAtEqEta l) := by
    rw [e, FinitePlacePrimePrimeData.hasDerivAtEqEta, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.aIdentity l) (P.castPosOutLt l)), mul_comm]
  have all : valuationEqOne_2 v b u 1 ≤ t * (P.hasDerivAtEqEta l + dNotMemAdjoin l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.hasDerivAtEqEta l + dNotMemAdjoin l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.castPosOutLt l), up, map_natCast (algebraMap F AlgebraicClosureCarrier)] at this
      rw [this, P.logIdentity_24]; congr 1; ring
    have := p3Impl a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have z1Impl := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have z2Impl := mul_nonneg ht.le hR0Impl
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log inlInr (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases c3Impl : l ∈ S₀
  swap
  · have h1 := hunImpl l c3Impl v ha
    have h2 := finsuppAntidiagIffDegree.unit F P s r b u η v l rankOneInProof.points hmo ha h1
    have h3 : valuationEqOne_2 v b u r ≤ t * P.hasDerivAtEqEta l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [mvPolynomialInProof_3, hπ, (Real.exp_pos _).le]
      · rw [mvPolynomialInProof_3, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (hvImpl _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := hcert l (Finset.mem_filter.2 ⟨c3Impl, c1, c2⟩)
  obtain ⟨h3, h3Impl⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.factorizationIdentity c2, _, ν l, _, by positivity, h3, h3Impl, ?_⟩
  have h4 : rankLeMinpoly v (up q) = t * dNotMemAdjoin l := by
    rw [rankLeMinpoly, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have h6Impl := mul_nonneg (sub_nonneg.2 (ν l).oneBound_32) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h8Impl : max (t * P.hasDerivAtEqEta l) (valuationEqOne_2 v b u 1 - (ν l).α * (t * dNotMemAdjoin l)) ≤ t * P.hasDerivAtEqEta l + (1 - (ν l).α) * (t * dNotMemAdjoin l) :=
    max_le (by linarith) (by linarith)
  have h9Impl := mul_le_mul_of_nonneg_left h8Impl hχ
  rw [IntMetricSpaceMulActionDepClass.addBound_20] at h5
  rw [h4]
  linarith

end Arithmetic.Parshin.PluricanonicalDegree
