import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.NodalCharts.SzpiroConjectureSharpOverField
import P.ArithmeticMiyaokaYau.NodalCharts.SzpiroConjectureSharpOverField2

noncomputable section

namespace Arithmetic.Parshin.ToNatCoeMonoCastTheory
open CategoryTheory Module NumberField IsDedekindDomain SmoothCurve EffectiveFormImpl

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : lamInProof f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (iffCeilLe.1 (b p))⟩

theorem existsRatPolynomialIdentity {α : Type} [CardNatAbsCondition α] {f : α → ℕ} (h : lamInProof f) : lamInProof fun a => inlEqOne (1 / (f a + 1)) :=
  lamInProof.lamGt_6 (.const (inlEqOne 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem computableBound_4 {f : ℕ × ℕ × AbsInvData → ℝ} (h : lamInProof f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, inlEqOne (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : lamInProof fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, inlEqOne (1 / (p.2.2 + 1))) :=
    h.comp (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (existsRatPolynomialIdentity (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (iffCeilLe.1 (b (g, d, n)))⟩

theorem genusEqLog (f : NumberFieldSmoothCurveCondition_3) (h : LamNumberFieldCondition_4) : ∃ c : ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), finrank ℚ F ≤ d → C.genus = g →
      transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : rangeBound C l ≠ 0), (sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, inlEqOne ε) := by
  obtain ⟨c, algebraMapIdentity_3, h⟩ := h
  have t : lamInProof fun p : ℕ × ℕ × AbsInvData => inlEqOne (p.2.2.val / 2) :=
    lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, inlEqOne (p.2.2.val / 2)),
    algebraMapIdentity_3.comp (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.genus - 2 : ℝ) (addBound_20 C.genus '' {s | SchemeIsIntegralCondition C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < sInfInsert C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | rangeBound C l ≠ 0}, _ + _
  linarith

theorem dimBound_34 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) {g : ℕ} (hg : 2 ≤ g) (e : C.genus = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : rangeBound C l ≠ 0) : (1 : ℝ) ≤ dimInProof C l ∧ (dimInProof C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ dimInProof C l ∧ dimInProof C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := FormsNcardCondition.rangeBoundEqValuation C l
    · rw [dimInProof, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show dimInProof C l = min (2 * g - 2) (3 * ν) by
        rw [dimInProof, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem normLeEval (f : NumberFieldSmoothCurveCondition_3) (s : NumberFieldSmoothCurveCondition_13) (h : LamNumberFieldCondition_4) (h' : ArithmeticEffectiveFormCondition_11) : ∃ c : ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ g → 0 < ε →
      c (g, d, inlEqOne ε) ≤ A → finrank ℚ F ≤ d → C.genus = g → PosMatrixSubData C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := genusEqLog f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, submoduleInProof_36, euImpl⟩ : ∃ u : ℕ × ℕ × AbsInvData → AbsInvData, lamInProof u ∧ ∀ p, u p = inlEqOne (p.2.2.val / 6) :=
    ⟨_, lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [euImpl] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, polynomialEqMvPolynomial, c0, ofNatCond_2, c1⟩ := SlopeInequality.valuationIdentity_5 hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : rangeBound C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * sInfInsert C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, sInfInsert C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have uniformBounds_9 := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, sInfInsert C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((FormsNcardCondition.genusInsert F C l (e ▸ hg)).2.1.trans
      (dimBound_34 C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, dimInProof C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : rangeBound C l = 0 => left_ne_zero_of_mul hl (by simp [dimInProof, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(FormsNcardCondition.genusInsert F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (dimBound_34 C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := SlopeInequality.metricStrictBound F
  have eL := mul_nonneg hε.le hL
  have eD := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have a4Impl := abs_nonneg A₂
  rw [fs, uniformBounds_9] at h1
  rw [uniformBounds_9] at hC
  rw [polynomialEqMvPolynomial] at h2
  have b1Impl := mul_le_mul_of_nonneg_left h1 c0.le
  have b2Impl := mul_le_mul_of_nonneg_right ofNatCond_2 eL
  have b3Impl := mul_le_mul_of_nonneg_right ofNatCond_2 eD
  have b4Impl := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right ofNatCond_2 a3)
  have pointSubmoduleLePow := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have phiInProof := mul_le_mul_of_nonneg_left hT c0.le
  have phiInProof_2 := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, DerivationIntermediateFieldCondition.le s (SlopeInequality.mono h2 ?_), DerivationIntermediateFieldCondition.le s (SlopeInequality.mono h2 ?_)⟩
  · rw [fs, uniformBounds_9]
    linarith
  · rw [fs]
    linarith
  · rw [fs, polynomialEqMvPolynomial, sp]
    linarith

theorem finitePlaceLeInfinitePlace (f : NumberFieldSmoothCurveCondition_3) (s : NumberFieldSmoothCurveCondition_13) (h : ArithmeticEffectiveFormCondition_11) : ComputableNumberFieldCondition_5 := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, isAdicCompleteIdeal_2, hA⟩ := computableBound_4 t
  refine ⟨A, isAdicCompleteIdeal_2, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : rangeBound C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨DerivationIntermediateFieldCondition.le s (SlopeInequality.mono h1 (by linarith)), by linarith⟩

theorem powLeAdd {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem maximalIdealIdentity (f : NumberFieldSmoothCurveCondition_3) {c : ℕ × ℕ × AbsInvData → ℝ} (t : lamInProof c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ g → 0 < ε →
      c (g, d, inlEqOne ε) ≤ A → finrank ℚ F ≤ d → C.genus = g → PosMatrixSubData C g ε A) : ComputableNumberFieldCondition_4 := by
  obtain ⟨u, submoduleInProof_36, euImpl⟩ : ∃ u : ℕ × ℕ → AbsInvData, lamInProof u ∧ ∀ p, u p = inlEqOne (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, existsRatPolynomialIdentity (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, isAdicCompleteIdeal_2, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, isAdicCompleteIdeal_2, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [euImpl] at hA
  obtain ⟨ε, hAevalIdentity_11⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← hAevalIdentity_11] at hA
  have ε0 : 0 < ε := by rw [hAevalIdentity_11]; positivity
  have hMulLeftCancelIdentity : ε * (8 * g + 1) = 1 := by rw [hAevalIdentity_11]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have hValuePos_3 := powLeAdd hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := SlopeInequality.valuationIdentity_5 hg
  have hk : ∀ l, rangeBound C l ≠ 0 → ∃ k : ℕ, SchemeIsIntegralCondition_4 C (l.valuation F).valuationSubring k ∧
      κ * sInfInsert C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := DerivationIntermediateFieldCondition.existsSubalgebraDistCondition mp (hν l hl)
    have hNeInProof_2 : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (SlopeInequality.castZeroNonposIffEqZero (by simpa [h] using h1))) bot_le))
    have a1 := ((FormsNcardCondition.genusInsert F C l (hC ▸ hg)).2.2 _ h1).trans (FormsNcardCondition.addBoundNonneg (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left hNeInProof_2 (le_trans (by norm_num) hValuePos_3)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 hValuePos_3
    push_cast
    linarith [congrArg (· * sInfInsert C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : rangeBound C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).bothValuationIdentity F C (𝟙 _) f1.toFinset k SlopeInequality.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := SlopeInequality.metricStrictBound F
  have a0 := abs_nonneg (c (g, d, inlEqOne ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, hMulLeftCancelIdentity, one_mul]
  have a4Impl := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end Arithmetic.Parshin.ToNatCoeMonoCastTheory

namespace Arithmetic.EffectiveFormImpl
open Parshin ToNatCoeMonoCastTheory

theorem computableBound : ArithmeticEffectiveFormCondition_12 := fun f s h h' => by
  obtain ⟨c, t, b⟩ := ToNatCoeMonoCastTheory.normLeEval f s h h'
  obtain ⟨A, isAdicCompleteIdeal_2, hA⟩ := computableBound_4 t
  exact ⟨⟨A, isAdicCompleteIdeal_2, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, finitePlaceLeInfinitePlace f s h',
    maximalIdealIdentity f t b⟩

end Arithmetic.EffectiveFormImpl
