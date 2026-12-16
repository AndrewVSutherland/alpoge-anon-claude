import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.ConeFintypeDecEqLabelDataDone
import P.ArithmeticMiyaokaYau.GaloisStablePoints.FunPropMvPolynomial
import P.ArithmeticMiyaokaYau.GaloisStablePoints.FunPropClear2
import P.ArithmeticMiyaokaYau.GaloisStablePoints.LamConst

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial EffectiveFormImpl
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

theorem lamGtMin_2 {α : Type} [CardNatAbsCondition α] {f g : α → ℝ} (hf : lamInProof fun a => inlEqOne (f a)) (hg : lamInProof fun a => inlEqOne (g a)) :
    lamInProof fun a => inlEqOne (min (f a) (g a)) := (hf.evalEqZero hg).lamInProof_14 fun a => by
  rcases min_choice (f a) (g a) with h | h <;> rw [h]
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

theorem lamGtPow_2 {α : Type} [CardNatAbsCondition α] {f : α → ℝ} {g : α → ℕ} (hf : lamInProof f) (hg : lamInProof g) (h : ∀ a, 1 ≤ f a) :
    lamInProof fun a => f a ^ ((g a : ℝ) / 2) := (hf.lamGtPow hg).lamInProof_28 fun a => by
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h a) (half_le_self (Nat.cast_nonneg _))

theorem lamGtMin : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData =>
    inlEqOne (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))) := by
  have h1 := lamInProof.lamGt_17 fun p : ℕ × ℕ × ℕ × AbsInvData => p.1
  have h2 := lamInProof.lamGt_17 fun p : ℕ × ℕ × ℕ × AbsInvData => p.2.2.1
  have h3 : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => p.2.2.2.val⁻¹ := lamInProof.lamGt_9 (by fun_prop)
  have h4 : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => (p.1 : ℝ) := by fun_prop
  have h5 : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => (p.2.2.1 : ℝ) := by fun_prop
  refine lamGtMin_2 (lamInProof.lamGt_13 ?_ ?_) (lamInProof.lamGt_13 ?_ ?_) <;> simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact lamInProof.lamGtMul (by fun_prop) h2
  · exact ((lamInProof.const _).lamGtMul h3).lamGtMul h5
  · exact ((lamInProof.const _).lamGtMul h1).lamGtMul ((lamInProof.const _).lamGtMul h2)
  · exact ((lamInProof.const _).lamGtMul h4).lamGtMul ((lamInProof.const _).lamGtMul h5)

theorem maxMin_16 (hV : Val.ModelCondition) (hIP : LamAlgebraMapCondition_2) (hunitInProof_6 : LamENNRealCondition) : LamCondition_21 := by
  obtain ⟨c₁, t₁, hIP⟩ := hIP
  obtain ⟨c₂, t₂, hunitInProof_6⟩ := hunitInProof_6
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1)) 0 * ((p.1 : ℝ) ^ 2 *
    max (c₂ (inlEqOne (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))))) 0 + 1) ^ ((p.2.2.1 : ℝ) / 2),
    lamInProof.lamGtMul (by fun_prop) (lamGtPow_2 (lamInProof.lamGtAdd (lamInProof.lamGtMul (by fun_prop)
      ((t₂.comp lamGtMin).lamGtMax (.const _))) (.const _)) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)),
    fun N₀ N w δ hδ => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hIP N₀ N w
  by_cases hNBound_6 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨_, rfl, ?_⟩
    intro K _ _ _ X s b hB hdegImpl hN hw
    exfalso
    apply hNBound_6
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, inlInr⟩ := hNBound_6
  have hLogLeR : (0 : ℝ) < w := by exact_mod_cast hw0
  have realInProof_33 : (0 : ℝ) < N₀ := by exact_mod_cast inlInr
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have hd0Impl : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, e₂, hA₂⟩ := hunitInProof_6 d hd0Impl
  set A₁' := max A₁ 0 with maxInProof_125
  set A₂' := max A₂ 0 with maxInProof_123
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with hBdefImpl
  have hLeMaxRightIdentity_18 : 0 ≤ A₁' := le_max_right _ _
  have hLeMaxRightIdentity_19 : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), by rw [hBdefImpl, maxInProof_123, maxInProof_125, e₁, e₂], ?_⟩
  clear e₁ e₂
  intro K _ _ _ X s b hB hdegImpl hN hw σ r R φ hφ hEvalGtElim hLamMembership q hq
  have hfin : FiniteDimensional AlgebraicClosureCarrier⟮X.x⟯ K := (hV.cardIffValuationIdentity AlgebraicClosureCarrier K X s b hB).2.1
  have hs2Impl := hB.two
  have hrR : r ≤ R := by
    have hNeInProof : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (hLamMembership.2 ⟨0, by omega⟩ ⟨1, by omega⟩ hNeInProof).1.trans (hLamMembership.2 _ _ hNeInProof).2
  have hr : 0 < r := hLamMembership.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set PosLinMonLinData : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with hValueNonneg_47
  have hOfReal_2 : 0 ≤ PosLinMonLinData := by positivity
  have hptImpl : ∀ T : ℂ, ∀ χ : {χ : SmoothCurve.EmbeddingInProof K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : AlgebraicClosureCarrier) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (PosLinMonLinData * ∑ i, g i T) := by
    intro T χ
    have hvImpl : (fun a => ‖χ.1.1 (algebraMap AlgebraicClosureCarrier K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB hdegImpl hN hw χ.1.1 r R φ hφ (hvImpl ▸ hEvalGtElim) (hvImpl ▸ hLamMembership)
    have hρ : ‖χ.1.1 (X.x - algebraMap AlgebraicClosureCarrier K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨kInProof, hbdImpl⟩ := hi _ rfl
    rw [hρ] at kInProof hbdImpl
    have hsmImpl : ‖χ.1.1 ((q : AlgebraicClosureCarrier) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hsmImpl]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ PosLinMonLinData * g i T := by
          have hbd' := hbdImpl.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact swapExfalso.mvPolynomialEqAeval hw (norm_nonneg _) kInProof hr hR hLeMaxRightIdentity_18 (abs_nonneg _)
            hd0Impl.le (min_le_right _ _) hbd'
      _ ≤ PosLinMonLinData * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) hOfReal_2
  have hNatDegreeIdentity_18 : asIdealEqP X ≤ N₀ := by omega
  have hcountImpl : ∀ T : ℂ, (∑' χ : {χ : SmoothCurve.EmbeddingInProof K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : AlgebraicClosureCarrier) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (PosLinMonLinData * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : SmoothCurve.EmbeddingInProof K σ // χ.1 X.x = T},
          ENNReal.ofReal (PosLinMonLinData * ∑ i, g i T) := ENNReal.tsum_le_tsum (hptImpl T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := swapExfalso.finrankLeNcard σ X.x T
          have h2 : (finrank AlgebraicClosureCarrier⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast hNatDegreeIdentity_18
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (PosLinMonLinData * ∑ i, g i T) =
      ENNReal.ofReal PosLinMonLinData * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul hOfReal_2, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have measurableGtENNReal : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have hRealEqTrue : (N₀ : ℝ) * PosLinMonLinData * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have sqrtCard_3 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have hq0Impl : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have hpowImpl := Real.rpow_le_one hq0Impl hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        PosLinMonLinData * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have hdle : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le sqrtCard_3
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * PosLinMonLinData * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * PosLinMonLinData * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = PosLinMonLinData * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ PosLinMonLinData * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [hBdefImpl]
          linarith
      _ ≤ 1 := hsplit ▸ hpowImpl
  unfold SmoothCurve.embeddingInProof
  calc ∫⁻ T : ℂ, ∑' χ : {χ : SmoothCurve.EmbeddingInProof K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : AlgebraicClosureCarrier) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (PosLinMonLinData * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono hcountImpl
    _ = (N₀ : ENNReal) * ENNReal.ofReal PosLinMonLinData * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => measurableGtENNReal i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal PosLinMonLinData * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * PosLinMonLinData * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * PosLinMonLinData) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hRealEqTrue
    _ = 1 := ENNReal.ofReal_one

end Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.ConeFintypeDecEqLabelData

theorem maxMin_12 : LamConditionCondition_4 := fun g =>
  SubResPrimesWordData.maxMin_16 g.val (SubResPrimesWordData.funPropClear_2 g.val (SubResPrimesWordData.funPropMvPolynomial g.aevalEqAlgebraMap g.val valCondition) (finiteDimensionalIntermediateField_3 g.aevalEqAlgebraMap g.val) existsNeOfOneLtCardCardFin)
    SubResPrimesWordData.lamConst

end Arithmetic.EffectiveFormImpl
