module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LogElim
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgOfSize
public import P.BombieriLangHeights.DivisorialModels.LogNonneg
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Real

namespace LiftLangCondition_4

variable {F : Type} [Field F] [NumberField F]

theorem sumEqToFinset {f : Place F → ℝ} {S : Set (Place F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem placeEqLogHeight (hPL : NumberFieldPlaceCondition) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : Place F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : Place F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem placeGtLog_2 (hPL : NumberFieldPlaceCondition) (R : ℕ+) :
    (fun w : Place F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [Place.bound, h1, inv_one, max_self, Real.log_one])

theorem sumEqFinrank_2 (hC : PairForm.PairNumberFieldCondition) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, inrNormFinrank P y w = finrank ℚ F * P.heightOneSpectrumValuation y := by
  classical
  have hsub : (fun w => inrNormFinrank P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show inrNormFinrank P y w = 0
    unfold inrNormFinrank
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, hvImpl, _⟩ => hn ⟨v, hvImpl.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hcancelImpl : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, hcancelImpl]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : PairForm.AevalDegCondition P y v
  · have h' : ∃ v', (Sum.inr v : Place F) = .inr v' ∧ PairForm.AevalDegCondition P y v' := ⟨v, rfl, h⟩
    unfold inrNormFinrank
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : Place F) = .inr v' ∧ PairForm.AevalDegCondition P y v' := by
      rintro ⟨v', hvImpl, h''⟩
      cases hvImpl
      exact h h''
    unfold inrNormFinrank
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem supportGt_4 (hC : PairForm.PairNumberFieldCondition) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => inrNormFinrank P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show inrNormFinrank P y w = 0
    unfold inrNormFinrank
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, hvImpl, hm⟩ => hn ⟨v, hm, hvImpl.symm⟩)

omit [NumberField F] in
theorem aevalIdentity_40 {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) {z : PointImpl P.K F}
    (hz : AlgOfSizeCondition (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.valuationStrictBound_2 g).le.trans (hG.valuationStrictBound_2 (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (LiftCondition_4.algOfSize hg (hP.2.2.1 b))
  have hq : QuotOfSize g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : AlgOfSize (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (LiftCondition_4.valuationNeZero hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(LiftLangCondition.mvPolynomialIdentity_16 z P.x hx (P.g j)).2] at this

end LiftLangCondition_4

namespace LiftLangCondition_4

theorem subgroupIffMatrix {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.addBound_4 g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.addLeMax 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.mulLeMax a1 a2
  have a4Impl : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have ackBound_2 : g ≤ G^[2] g := hG.bLePow 2 g
  have b1Impl : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have b2Impl : (G (G^[3] g)).factorial ≤ G^[5] g := hG.factorialLeExp b1Impl
  have b3Impl : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have b4Impl : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.mulLeMax b3Impl b2Impl
  have pointSubmoduleLePow : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.bLePow 3 g, hL.le b1Impl (by norm_num), hG.mulLeMax a3 a4Impl, hL.le (hG.mulLeMax a3 ackBound_2) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.add_memInProof b4Impl pointSubmoduleLePow) (by norm_num)⟩

end LiftLangCondition_4

open LiftLangCondition_4 in
theorem errInProof_5 : LiftLangCondition_4 := by
  intro hPL hC G G' hL hS errInProof_14 analyticAtInProof_74 e err flatAlgebraMap g P T m k N f distCone hD hf rEqZero F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, hLeAddLeftIdentity_3, hc1, hc2Impl, hFInProof, hHvalid, hfac⟩ := subgroupIffMatrix hL g
  generalize G^[3] g = g₁ at hg1 hLeAddLeftIdentity_3 hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have hzAImpl : ∀ {l : ℕ}, l ≤ G' g → AlgOfSizeCondition l (P.x ∘ T) z := fun hl =>
    LiftCondition_4.liftCondition_20 (hl.trans (Nat.le_add_left _ _)) hz
  have hIteEqRightOfEqFalse : QuotOfSizeMatrixDetCondition g₁ P T m k f :=
    ⟨LiftLangCondition.boundedDegree_9 hg1 distCone.1, distCone.2.1.trans hg1, fun i => LiftLangCondition.quotOfSize hg1 (distCone.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : Place F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : Place F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : Place F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : Place F → ℝ := fun w => inrNormFinrank P (z.val ∘ P.x) w
  set B : Place F → ℝ := fun w => Real.log (w.bound (factorial (G g₁)))
  have hloc : ∀ w : Place F, ∃ u, OrthonormalCondition (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => analyticAtInProof_74 g₁ P T m k N f hIteEqRightOfEqFalse hD hf rEqZero F z w (hzAImpl hLeAddLeftIdentity_3)
  obtain ⟨-, hPowEqBy_16⟩ := errInProof_14 g P T m k N f distCone hD
  obtain ⟨hcf, hcs⟩ := hPowEqBy_16 F z (hzAImpl hFInProof)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have ha1Impl : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := placeEqLogHeight hPL (z.val ∘ f)
  have ha2Impl : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := placeEqLogHeight hPL (z.val ∘ P.x)
  have hSupportEqSupportGt : mt.support.Finite := supportGt_4 hC P _ (aevalIdentity_40 hG hS distCone.1 (hzAImpl hHvalid))
  have hSumEqFinrank_2 : ∑ᶠ w, mt w = finrank ℚ F * P.heightOneSpectrumValuation (z.val ∘ P.x) := sumEqFinrank_2 hC P _
  have hBf : B.support.Finite := placeGtLog_2 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine LiftCondition_4.logHeightNonneg hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, LiftLangCondition.pointEq z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have hSfLeMul : S.Finite := (((ha1Impl.1.union ha2Impl.1).union hcf).union hSupportEqSupportGt).union hBf
  have hz0Impl : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ hSfLeMul.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).1]
    exact ha1Impl.2
  have e2 : ∑ w ∈ hSfLeMul.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.1]
    exact ha2Impl.2
  have e3Impl : ∑ w ∈ hSfLeMul.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.2.1]
    exact hcs'
  have e4 : ∑ w ∈ hSfLeMul.toFinset, mt w = finrank ℚ F * P.heightOneSpectrumValuation (z.val ∘ P.x) := by
    rw [← sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.2.2.1]
    exact hSumEqFinrank_2
  have e5 : ∑ w ∈ hSfLeMul.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.valuationStrictBound_2 g).trans_le hFInProof
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hExpBound_9 : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set rangeInProof_4 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set algebraMapIdentity_3 := P.heightOneSpectrumValuation (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have valuationWithZero_4 : (∑ w ∈ hSfLeMul.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ hSfLeMul.toFinset, c w ≤ G g * (d + X) := e3Impl
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have hAStrictBound_2 : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have hDerivativeIdentity_3 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ hSfLeMul.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ hSfLeMul.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, e5] at hsum
    have differentiableOnEqExp : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have hFactorialIdentity_16 : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have hMulEqMulLeMulOfNonnegRight_21 : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans hExpBound_9) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left hFactorialIdentity_16 hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : rangeInProof_4 ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc rangeInProof_4 ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [hDerivativeIdentity_3]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have hM : (0 : ℝ) < m := by linarith
    rcases flatAlgebraMap (G' g) P T (LiftLangCondition.boundedDegree_9 ((hG.valuationStrictBound_2 g).le.trans hFInProof) distCone.1) hD F z
      (LiftCondition_4.liftCondition_20 (Nat.le_add_right _ _) hz) with hex | hfsImpl
    · exact Or.inl hex
    right
    set ℓ : Place F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with hHasDerivAtIdentity
    have hValueNonneg_25 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hz0Impl w hw
      simp only [hHasDerivAtIdentity, h1, h2, h3, h4]
      ring
    have hSupportEqSubset_2 : ℓ.support.Finite := hSfLeMul.subset fun w hw => by
      by_contra hn
      exact hw (hValueNonneg_25 w hn)
    have hbound : ∀ w : Place F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize (G' g) (P.x ∘ T) (u i)) ∧
        P.matrixDet u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) +
          Real.log (w.bound (factorial (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, hJImpl⟩, hw⟩ := hloc w
      refine ⟨u, fun i => LiftCondition_4.algOfSize hLeAddLeftIdentity_3 (hu i), hJImpl, ?_⟩
      have hB1 : 1 ≤ w.bound (factorial (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have htargetInProof : B w ≤ Real.log (w.bound (factorial (G' g))) :=
        Real.log_le_log (by linarith) (LiftCondition_4.boundBound_4 hPL w hLeAddLeftIdentity_3)
      have hMatrixBound_2 : Real.log (w.bound (factorial (G' g))) ≤ Real.log (w.bound (factorial (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans htargetInProof) hM1
      simp only [hHasDerivAtIdentity]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hfsImpl ℓ hSupportEqSubset_2 hbound
    rw [sumEqToFinset hSfLeMul hValueNonneg_25] at hl
    have hsplit : ∑ w ∈ hSfLeMul.toFinset, ℓ w =
        (rangeInProof_4 - k * X - (∑ w ∈ hSfLeMul.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * algebraMapIdentity_3 := by
      rw [← e1, ← e2, ← e4]
      simp only [hHasDerivAtIdentity, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have q1Impl : rangeInProof_4 - k * X - (∑ w ∈ hSfLeMul.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * algebraMapIdentity_3 + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hc2Impl
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := distCone.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have hPowEqLtTwoPowSelf : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have realInProof_58 : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have hMulEqMulLeMulOfNonnegRight_21 : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans hExpBound_9).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have hAddEqNNReal : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : rangeInProof_4 ≤ m * algebraMapIdentity_3 * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have hMulEqDivMulCancel_2 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc rangeInProof_4 ≤ m * algebraMapIdentity_3 * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * algebraMapIdentity_3 * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [hDerivativeIdentity_3, hMulEqDivMulCancel_2]
      _ = _ := by ring

end Arithmetic.DivisorialModels
