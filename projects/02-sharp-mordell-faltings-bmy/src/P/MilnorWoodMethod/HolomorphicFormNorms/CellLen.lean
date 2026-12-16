import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

open GenusImpl.MetricBallCondition
open GenusImpl.MetricBallCondition Set Cone GenusImpl
open scoped LaurentSeries

open Filter Topology Metric

namespace cellLen

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem evalIdentityIdentity_4 (M : CellData R g n) (ρ : R →+* R') : (M.map ρ).evalIdentity_2 = ρ ∘ M.evalIdentity_2 := by
  funext p
  cases p <;> rfl

theorem isForm_2 {S₀ : Finset ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsFormImpl S₀) (ρ : R →+* R')
    (hV : (C.map ρ).IsAdmissibleImpl) : (C.map ρ).IsFormImpl S₀ := by
  refine ⟨hV, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem isUnitSmall {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem isUnitSmall_3 {R : Type} [CommRing R] [Algebra ℚ R] (g : ℕ) :
    IsUnit (small g : R) := by
  have h := (isUnitSmall (K := ℚ) g).map (algebraMap ℚ R)
  rwa [map_natCast] at h

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem valuationIdentity_22 (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem factorizationStrictBound : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem valuationIff_25 (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (factorizationStrictBound O s) hs

theorem aEqB_55 (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((valuationIff_25 hs b a).1 h.ge) ((valuationIff_25 hs a b).1 h.le)

theorem addLePow_13 (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : ValuationCondition_26 O s a n) (hb : ValuationCondition_26 O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [valuationIdentity_22, valuationIdentity_22] at h1
  exact (valuationIff_25 hs n n').1 h1

theorem valuationIffAdd (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : ValuationCondition_26 O s a₀ n₀) (h₁ : ValuationCondition_26 O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have hvImpl : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, valuationIdentity_22, ← zpow_natCast, ← zpow_mul]
  rw [← valuationIff_25 hs (j * m + n₁) n₀, zpow_add₀ (factorizationStrictBound O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [hvImpl, hl', valuationIdentity_22] at hl
    exact hl.trans ((h₀.1 l).trans_eq (valuationIdentity_22 O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [hvImpl, hl, valuationIdentity_22]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [valuationIdentity_22] at h2
    exact mul_le_mul_right h2 _

theorem nDivisibility_5 (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : ValuationCondition_26 O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, valuationIdentity_22] at hl
    exact (zpow_ne_zero n (factorizationStrictBound O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, valuationIdentity_22, valuationIdentity_22, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← aEqB_55 hs hl]; ring⟩

theorem valuationIdentity_85 {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, valuationIdentity_22, valuationIdentity_22, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section FiniteDimensionalSubalgebraCondition

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem andMono_2 (h : LogCondition_2 σ φ a) (h' : LogCondition_2 σ φ' b) :
    LogCondition_2 σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem filterUpwardsLog (k : ℝ) (h : LogCondition_2 σ φ a) : LogCondition_2 σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem logLtB (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have hlt1 : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have hExpEqTransLe_2 : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem aEqB_23 (h : LogCondition_2 σ φ a) (h' : LogCondition_2 σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := andMono_2 h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, hs2Impl⟩ := (hc.and (logLtB (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end FiniteDimensionalSubalgebraCondition

end cellLen

open cellLen

theorem cellLen : ArithmeticGenusCondition_2 := by
  intro hG hGLeMul submoduleFrame_2 hLF hBallMembership hlocMon phiInProof_4 g n S₀ Q co cell hg hD R _ _ _ M len m k w X _ U ρ hM hm hR
    hU hmodImpl σ hσ
  obtain ⟨G⟩ := hG.cellsInProof
  obtain ⟨supportRenameOfInjective_2, hs1, hdisc, hpowImpl, hMeromorphicAtGt⟩ := hG.arithmeticCondition_7 G
  obtain ⟨ackBound_4, kInProof⟩ := hMeromorphicAtGt R (ρ ∘ σ) fun a => ((hG.orderInProof k X U hU).1 σ hσ).1 _ (hmodImpl a)
  have hsmImpl : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨hOneBound_28, hτ1, hByIdentity_72⟩ := hpowImpl (m * small g) hsmImpl
  have hC0Impl : (M.map ackBound_4).IsAdmissibleImpl :=
    (submoduleFrame_2 g n R G.K Unit ackBound_4 M hg (isUnitSmall_3 g) hM.2).1
  obtain ⟨inlInr_2, inlInr, mvPowerSeriesConstantCoeff_5, r, C', inlInProof_57, hLogIdentity_137⟩ := (hG.cellsInProof_6 g hg).2 G (M.map ackBound_4).toMvPolynomialPolynomialConstBallData hC0Impl.1
  have hcomapImpl : ((M.map ackBound_4).map mvPowerSeriesConstantCoeff_5).IsAdmissibleImpl :=
    (submoduleFrame_2 g n G.K G.K Unit mvPowerSeriesConstantCoeff_5 (M.map ackBound_4) hg (isUnitSmall g) hC0Impl).1
  obtain ⟨p, hp⟩ := hG.tableInProof_2.1 G.K (Fin r) g n ((M.map ackBound_4).map mvPowerSeriesConstantCoeff_5) C' hg (isUnitSmall g)
    hcomapImpl hLogIdentity_137
  set ρ' : R →+* G.K := hOneBound_28.comp (mvPowerSeriesConstantCoeff_5.comp ackBound_4) with hLamBound_4
  have hN : 0 < m * small g * inlInr_2 := Nat.mul_pos hsmImpl inlInr
  have tInProof_3 : G.StepSubmoduleSystemCondition (ρ ∘ σ) (m * small g * inlInr_2) ρ' := by
    intro a
    show G.ι (hOneBound_28 (mvPowerSeriesConstantCoeff_5 (ackBound_4 a))) = _
    rw [hτ1 _ _ (inlInProof_57 _ _ (kInProof a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have hAckBoundIdentity_4 := submoduleFrame_2 g n G.K G.K (Fin r) hOneBound_28 ((M.map ackBound_4).map mvPowerSeriesConstantCoeff_5) hg (isUnitSmall g) hcomapImpl
  have hV' : (M.map ρ').IsAdmissibleImpl := hAckBoundIdentity_4.1
  have toBlocksInProof_2 : (M.map ρ').CellDataCondition fun a => (⟨C' a, p a⟩ : CellData G.K g n).map hOneBound_28 := hAckBoundIdentity_4.2.2 _ hp
  have monicInProof_34 : (M.map ρ').IsFormImpl S₀ := ⟨isForm_2 hM.1 ρ' hV'.1, hV'⟩
  have hx : (M.map ρ').evalIdentity_2 ∘ co = ρ' ∘ (M.evalIdentity_2 ∘ co) := by
    rw [evalIdentityIdentity_4]; rfl
  obtain ⟨hEvalGtElim, hNeInProof, hAintInProof⟩ := hR G.K ρ'
  have hMvPolynomialIdentity_25 : Q.IsPointInProof ((M.map ρ').evalIdentity_2 ∘ co) := by rw [hx]; exact hEvalGtElim
  obtain ⟨hCell_5, -, -, -⟩ := hLF g n S₀ Q co cell hg hD G.K r (M.map ρ') _ monicInProof_34 hMvPolynomialIdentity_25 toBlocksInProof_2
  rw [hx] at hCell_5
  obtain ⟨e, hHTy, hS1, hS2⟩ := hBallMembership g n S₀ Q co cell hg hD G.K r (M.map ρ') _ monicInProof_34 hMvPolynomialIdentity_25 toBlocksInProof_2
    G.O G.s hs1 fun a q h => by
      simp only [evalIdentityIdentity_4, Function.comp_apply] at h ⊢
      exact valuationIdentity_85 hByIdentity_72 hdisc _ h
  rw [hx] at hHTy
  obtain ⟨n0, hL0Impl, hSqrtEqMulNonneg_3⟩ := hG.cellsInProof_2 G R X ρ σ _ len ρ' (w 0) hN tInProof_3 (hNeInProof 0)
  obtain ⟨n1, hL1Impl, hO1⟩ := hG.cellsInProof_2 G R X ρ σ _ len ρ' (w 1) hN tInProof_3 (hNeInProof 1)
  obtain ⟨n2Impl, hL2, hO2⟩ := hG.cellsInProof_2 G R X ρ σ _ len ρ' (w 2) hN tInProof_3 (hNeInProof 2)
  obtain ⟨toNNRealSubmodule, hL3, ofFunInProof_14⟩ := hG.cellsInProof_2 G R X ρ σ _ len ρ' (w 3) hN tInProof_3 (hNeInProof 3)
  have hRangeNotMem : ∀ {k : ℤ} {i : Fin 5}, ValuationCondition_26 G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := nDivisibility_5 (b := fun l => mvPowerSeriesConstantCoeff_5 (ackBound_4 (w i l))) hs1 hByIdentity_72 hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have hAlgebraMapMemO := ((hAintInProof G.O).2 hCell_5).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (hHTy j).symm.trans ((hAlgebraMapMemO _).trans (valuationIffAdd hs1 hL0Impl hL1Impl j m))
  have hk1Impl := (key (-e)).1 le_rfl
  have hk2Impl : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := hRangeNotMem hL0Impl
  obtain ⟨a1, rfl⟩ := hRangeNotMem hL1Impl
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply hk2Impl
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : LogCondition_2 σ ((m : ℝ)⁻¹ • (expBound ρ (w 0) - expBound ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * inlInr_2 : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * inlInr_2 : ℕ) : ℝ))) :=
    filterUpwardsLog _ (andMono_2 hSqrtEqMulNonneg_3 hO1)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, hDv, hDn, hIso, hBad, hCell_4⟩ := hlocMon g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      monicInProof_34 hMvPolynomialIdentity_25 toBlocksInProof_2 G.O G.ev (G.s ^ e) supportRenameOfInjective_2 hS1 hS2
    obtain ⟨M', hMod, h0⟩ := hGLeMul G g n _ e R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 tInProof_3 hDv hDn hIso
    refine ⟨_, e, M', hMod, by rw [h0]; exact hBad, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he hfinComp
      subst he
      have differentiableAtInProof_33 := hCell_4 (zpow_zero _) (h0 ▸ hfinComp)
      rw [hx] at differentiableAtInProof_33
      obtain ⟨l', hl'⟩ := ((hAintInProof G.O).2 hCell_5).2.1 differentiableAtInProof_33
      have h23 : n2Impl = toNNRealSubmodule :=
        le_antisymm (addLePow_13 hs1 hL3 hL2 (hAintInProof G.O).1) (addLePow_13 hs1 hL2 hL3 fun l => ⟨l', hl' l⟩)
      have h := andMono_2 hO2 ofFunInProof_14
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : n2Impl = toNNRealSubmodule := by
      have h := aEqB_23 (andMono_2 hO2 ofFunInProof_14) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have differentiableAtInProof_33 : Q.ValuationCondition ((M.map ρ').evalIdentity_2 ∘ co) G.O := by
      rw [hx]
      apply ((hAintInProof G.O).2 hCell_5).2.2
      obtain ⟨l', hl'⟩ := hL3.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, hDv, hDn, hIso, hfinComp⟩ := phiInProof_4 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      monicInProof_34 hMvPolynomialIdentity_25 toBlocksInProof_2 G.O G.ev supportRenameOfInjective_2 differentiableAtInProof_33
    have hSubsemiringDepEqBy_2 : (M.map ρ').subsemiringDep (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact hIso
    obtain ⟨M', hMod, h0⟩ := hGLeMul G g n _ 0 R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 tInProof_3 hDv hDn hSubsemiringDepEqBy_2
    exact ⟨_, M', hMod, by rw [h0]; exact hfinComp⟩

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
