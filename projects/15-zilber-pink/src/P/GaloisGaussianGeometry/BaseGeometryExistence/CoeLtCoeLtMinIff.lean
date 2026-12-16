module
public import P.FlatIntegralEstimates.SignTypeTables.RelBound

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

private theorem qIdentity_47 {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, hqyImpl⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, hqyImpl, q, rfl⟩

private theorem mLeLog {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α hZeroGe signType_3 γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : hZeroGe < α + ρ) (hb : signType_3 < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((hZeroGe + signType_3) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hAddEqDivLeIff : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ hValueNonneg_23.le
  have hLamBound_4 := mul_le_mul_of_nonneg_left hρ hValueNonneg_23.le
  have hτ : (hZeroGe + signType_3) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) hValueNonneg_23
  have key : (hZeroGe + signType_3) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((hZeroGe + signType_3) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem fullInProof_2 {X : matrixInProof_7} {D : primeSubmodule} (hA : SignTypeCondition_3 D) (hD : SubmoduleForAllDataCondition_2 X D) (hL : TightCondition X) : RationalAbcWithUnspecifiedConstant := by
  by_contra hNeInProof
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := hasSumGtIdeal_2 hNeInProof
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have hLtMaxOfLtRightIdentity : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hLtMaxOfLtRightIdentity.ne'))
  set ρ : ℝ := 1 / r₀
  have kInProof : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ hLtMaxOfLtRightIdentity (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.valuationSubringIdentity_7 (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (valuationSubringInProof.fin a).depth R₀
  obtain ⟨hZeroGe, valuationInProof_89, hMatrixQIdentity, matrixInProof_10, hqa⟩ := qIdentity_47 hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨signType_3, hInjectiveEqRingHom, hSignTypeQIdentity, rNeEval, hqb⟩ := qIdentity_47 (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have hByIdentity_748 : hZeroGe ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have hSignTypeEqBy_2 : signType_3 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have hSignTypeEqBy : 1 / 2 < signType_3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact hInjectiveEqRingHom
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, hkbImpl, hn, hT, hΛ, hθ, hph, hg, hSubMemIdeal_2, hCoeLtCoe, vecMulVecInProof, hCoeLtCoe_2, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) hZeroGe signType_3 hr1 hByIdentity_748 hSignTypeEqBy.le hSignTypeEqBy_2
  subst hr hka hkbImpl
  have hk : k.SignTypeAtomData := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt valuationInProof_89)),
      hByIdentity_748.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨hSignTypeEqBy, hSignTypeEqBy_2.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, hSubMemIdeal_2, vecMulVecInProof, hCoeLtCoe_2⟩
  let R := logBound_114 R₀ k.n
  have h : notInPrime R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (valuationSubringInProof.fin a).depth R < k.hZeroGe := valuationInProof_89
  obtain ⟨F, hF1Impl, hMap_2⟩ := h.valuationSubringBound_5 hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.hZeroGe ∧ k.hZeroGe < 2 ∧ ∃ q : ℚ, (k.hZeroGe : ℝ) = q := ⟨hk.hZeroGe.1, hByIdentity_748.trans_lt two, matrixInProof_10, hqa⟩
    have hB : 0 < k.signType_3 ∧ k.signType_3 < 2 ∧ ∃ q : ℚ, (k.signType_3 : ℝ) = q :=
      ⟨lt_trans (by norm_num) hSignTypeEqBy, hSignTypeEqBy_2.trans_lt two, rNeEval, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (valuationSubringInProof.fin (F.u f)).depth R * k.g (F.e f) :=
    mLeLog (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ hF1Impl (by rw [mul_one_div]; exact hMap_2) hρ
      (lt_min_iff.1 hMatrixQIdentity).1 (lt_min_iff.1 hSignTypeQIdentity).1 hΛ hCoeLtCoe
  obtain ⟨C₁, hTransLeIdentity, hC₁⟩ := relBound_55 h hk ha F hn W hγ
  obtain ⟨C₂, hValueNonneg_73, hC₂⟩ := relBound_56 h hk ha F hn W hTransLeIdentity
  set η := k.primrecGtUnpair_2 / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : IntegralIdentityLogCondition R k.τ 0 := by
    convert tendstoFilterGt R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (forAllData_5 h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.cartanMatrixPosDef
  have hexpImpl : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.filterPrimes, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.filterPrimes_2 _ (h.valuationSubringIdentity_7 fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [coeffEqSupport, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, hbig, finsuppSingle_53, hb, hc⟩ := (hs.and <| ((W.factorialBound.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (hexpImpl hbc fun i => (hpos i).2.1).and
    (hexpImpl (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans hbig)
  have hNLeP : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) finsuppSingle_53
  have iteratedDerivInProof_2 : k.DualDualConeConditionFreeRingData D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans hbig)).trans hNLeP)
      ((le_max_left _ _).trans hbig) finsuppSingle_53
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have hZModIdentity_6 : ∀ q ∈ k.mvPolynomialLeCard F, RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [finrankBoundEqZero_4 h hk F iteratedDerivInProof_2 p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr hZModIdentity_6 (hC₁ s _ hr hZModIdentity_6)
  have hgeImpl := finrankBoundBound_4 h iteratedDerivInProof_2 p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have hAddEqMulDivCancel : 2 * (1 + C₂) * η = k.primrecGtUnpair_2 := mul_div_cancel₀ _ (by positivity)
  have hMulIdentity_313 : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left hgeImpl hℓ.le, congrArg (· * ℓ) hAddEqMulDivCancel, mul_nonneg hValueNonneg_73 hMulIdentity_313.le]

end ArithmeticProofFramework.PrimePowerModules
