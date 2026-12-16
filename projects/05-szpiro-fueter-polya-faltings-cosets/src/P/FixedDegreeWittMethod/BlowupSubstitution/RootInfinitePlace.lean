module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open Arithmetic.WittVectorMethod.Core NumberField

section FiniteDimensionalSubalgebraCondition
variable {L : Type} [Field L] [NumberField L] {w : PrImpl L} {q : ℕ}

theorem valueEqZero_1223 (hR : NumberFieldOverCondition_2) (hw : Over w q) : pMemIdeal w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem invNeZeroInvMulCancelEq (hR : NumberFieldOverCondition_2) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    pMemIdeal w q y⁻¹ = -pMemIdeal w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, valueEqZero_1223 hR hw] at h
  linarith

theorem powEqMul_115 (hR : NumberFieldOverCondition_2) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    pMemIdeal w q (y ^ n) = n * pMemIdeal w q y := by
  induction n with
  | zero => simp [valueEqZero_1223 hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem powEqMul_90 (hR : NumberFieldOverCondition_2) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    pMemIdeal w q (y ^ n) = n * pMemIdeal w q y := by
  cases n with
  | ofNat m => simp [powEqMul_115 hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, invNeZeroInvMulCancelEq hR hw (pow_ne_zero _ hy), powEqMul_115 hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem subIdentity_315 (hR : NumberFieldOverCondition_2) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    pMemIdeal w q (y / z) = pMemIdeal w q y - pMemIdeal w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), invNeZeroInvMulCancelEq hR hw hz]
  ring

end FiniteDimensionalSubalgebraCondition

open Classical in
theorem padicValRatEqValuation (hFI : NumberFieldIsGaloisCondition_11) (hOB : NumberFieldOverCondition_6) (padicValIntInProof_4 : NumberFieldOverCondition_2) (hRD : LamCondition_16)
    {Φ B : Type} {s A l c W D₀ Cc δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (primrecGtUnpair_2 : B → Φ) {β₀ : B} {w : PrImpl L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + Cc ≤ A) (hvImpl : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (hunImpl : ¬ (q : ℤ) ∣ E → ∀ i, ValuationSubringIdealCondition w (x (fr β₀ i))) :
    ∃ (f : icc_4 B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.addSubmonoidIffCoeff i + f.inlEqOne) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.addSubmonoidIffCoeff i)) ≤ 1) ∧
        (l : ℝ) * (pMemIdeal w q (x (primrecGtUnpair_2 β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          pMemIdeal w q (x (primrecGtUnpair_2 f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.minNatAbsInProof l c W)) - 1 -
            if f.2.1 = 0 then 0 else (Cc : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := padicValIntInProof_4 L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, pMemIdeal w q (x (inv a)) = -pMemIdeal w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, valueEqZero_1223 padicValIntInProof_4 hw] at h
    linarith
  have hbdImpl : ∀ a, |pMemIdeal w q (x a)| ≤ padicValInt q v := fun a =>
    hOB L w q v (x a) (x (inv a)) hw hvImpl (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hvImpl) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast hvImpl
  have hXDistinct : pMemIdeal w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast hvImpl), padicValRat.of_int]
    norm_cast
  have hPadicValIntIdentity : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have hcnImpl : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 hPadicValIntIdentity
  have hvalImpl : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ pMemIdeal w q y) := fun y hy => (h3 y hy).1
  have hValuationEqBy_65 : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → pMemIdeal w q (x (primrecGtUnpair_2 β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * pMemIdeal w q (x (primrecGtUnpair_2 β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have hU0Impl : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [subIdentity_315 padicValIntInProof_4 hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hU0Impl)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ hU0Impl), powEqMul_115 padicValIntInProof_4 hw (hx0 _),
      powEqMul_115 padicValIntInProof_4 hw hP0, powEqMul_115 padicValIntInProof_4 hw hU0Impl, hXDistinct, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [hvalImpl _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), hXDistinct]
    linarith [(abs_le.1 (hbdImpl y)).1]
  have hPv : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [hvalImpl _ hP0, hXDistinct]
    positivity
  by_cases sinInProof_4 : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, pMemIdeal w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (hunImpl sinInProof_4.2.1 i)
    choose e he using hint
    have residueEqZero_2 : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := hbdImpl (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have germInProof_15 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (residueEqZero_2 i)
      have hA' := sinInProof_4.1
      constructor <;> omega
    obtain ⟨f, hf1, hValueEqZero_42, hfe⟩ : ∃ f : icc_4 B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.addSubmonoidIffCoeff i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, germInProof_15 i⟩), rfl, rfl, fun _ => rfl⟩
    have hIccIdentity_7 : f.inlEqOne = 0 := by rw [icc_4.inlEqOne, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨hValueEqZero_42, by omega, by rw [hf1]; decide, fun _ => ⟨sinInProof_4.2.2, sinInProof_4.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst hValueEqZero_42
    intro u hu hku
    have hU0Impl : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : pMemIdeal w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, hPv, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [hvalImpl _ hU0Impl, hUo]
      norm_num
    · rw [hIccIdentity_7, hfe i, hvalImpl _ (mul_ne_zero (zpow_ne_zero _ hU0Impl) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ hU0Impl) (hx0 _), powEqMul_90 padicValIntInProof_4 hw hU0Impl, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, hvalImpl _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ hU0Impl)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ hU0Impl), powEqMul_90 padicValIntInProof_4 hw hU0Impl, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.addSubmonoidIffCoeff = 0
      · have hupImpl : f.minNatAbsInProof l c W = 0 := by rw [icc_4.minNatAbsInProof, ite_eq_left hf1, ite_eq_left hz]
        rw [hupImpl]
        push_cast
        linarith
      · have hNeInProof : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro hallImpl
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (hallImpl i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.addSubmonoidIffCoeff i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.addSubmonoidIffCoeff i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := residueEqZero_2 i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have hupImpl : f.minNatAbsInProof l c W ≤ l + c + s * padicValInt q v := by
          rw [icc_4.minNatAbsInProof, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have hLeRflIdentity_26 : (f.minNatAbsInProof l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast hupImpl
        rw [ite_eq_right hNeInProof]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have hAddIdentity_12 : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have hPowEqHB : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have hk2Impl : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have weierstrassCurve_31 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ pMemIdeal w q (x (fr β₀ i)) - e * k ∧
        pMemIdeal w q (x (fr β₀ i)) - e * k < k :=
      fun i => hRD _ _ _ W hW (hbdImpl _) (by exact_mod_cast hAddIdentity_12)
    choose e he1 he2Impl hExpIdentity_2 using weierstrassCurve_31
    have germInProof_15 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, hValueEqZero_42, hfe⟩ : ∃ f : icc_4 B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.addSubmonoidIffCoeff i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, germInProof_15 i⟩), rfl, rfl, fun _ => rfl⟩
    have rEqZero : f.2.1 ≠ 0 := by rw [hf1]; decide
    have hIccIdentity_7 : f.inlEqOne = 1 := by rw [icc_4.inlEqOne, ite_eq_right rEqZero]
    refine ⟨f, k, fun _ => ⟨hValueEqZero_42, hk2Impl, by rw [hf1]; decide, fun h => absurd h rEqZero, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact sinInProof_4 ⟨hc.1, hc.2.1, hc.2.2⟩
    subst hValueEqZero_42
    intro u hu hku
    have hU0Impl : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : pMemIdeal w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have hSubmoduleEqValuationSubring : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast hPowEqHB
    have hA' : (W : ℝ) + Cc ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, hPv, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [hvalImpl _ hU0Impl, hUo]
      positivity
    · rw [hIccIdentity_7, hfe i, hvalImpl _ (mul_ne_zero (zpow_ne_zero _ hU0Impl) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ hU0Impl) (hx0 _), powEqMul_90 padicValIntInProof_4 hw hU0Impl, hUo, hinv]
      push_cast
      linarith [hExpIdentity_2 i]
    · rw [hfe i, hvalImpl _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ hU0Impl)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ hU0Impl), powEqMul_90 padicValIntInProof_4 hw hU0Impl, hUo]
      push_cast
      linarith [he2Impl i]
    · have hupImpl : f.minNatAbsInProof l c W = W := by rw [icc_4.minNatAbsInProof, ite_eq_right rEqZero]
      rw [ite_eq_right rEqZero, ite_eq_right    rEqZero, hb u _ hu, hupImpl, hku]
      push_cast
      linarith

theorem sumBound_175 {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' EEImpl : ℝ)
    (htermImpl : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * EEImpl) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * EEImpl ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum htermImpl
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem rootInfinitePlace_2 : SideCondition_2 := by
  intro hFI hOB padicValIntInProof_4 hRD boundedDegree_139 hCF hfinComp
  unfold ModelNumberFieldCondition
  intro Φ B _ s A l c W D₀ Cc δ L _ _ _ x inv fr primrecGtUnpair_2 w β τ βi v E H hs hW hA hvImpl hE hvH hx hwq
  classical
  have hlpImpl : 0 ≤ intLogHeight v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := hlpImpl.trans hvH
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨hIntegralClosureEqAddMem, hEquivRefl_2, equivRefl, hIntegerIdentity_2, hByIdentity_150, hEquivRefl, hEquivRefl_3, heI, hIntegrableGt, hEquivRefl_4, hSupportMonomialIdentity, hMatroidIndepIffIdentity, hInfinitePlaceBound⟩ :=
    hfinComp Φ s W D₀ l L x inv (fr βi) (primrecGtUnpair_2 βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have hEquivReflEqBy : ∀ i, equivRefl i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨singleMembership, singleMembership_11, hSingleMembershipIcc, hSingleMembershipIcc_2⟩ : ∃ singleMembership : icc_4 B s A, singleMembership.1 = βi ∧ singleMembership.2.1 = 2 ∧ ∀ i, singleMembership.addSubmonoidIffCoeff i = equivRefl i :=
    ⟨(βi, 2, fun i => ⟨equivRefl i, hEquivReflEqBy i⟩), rfl, rfl, fun _ => rfl⟩
  have hHt's : singleMembership.2.1 ≠ 0 := by rw [hSingleMembershipIcc]; decide
  have key := fun q : Nat.Primes => padicValRatEqValuation hFI hOB padicValIntInProof_4 hRD (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr primrecGtUnpair_2 hs hW hA hvImpl (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls matrixInProof_58 hAevalIdentity_7 using key
  obtain ⟨Ps, mulNotMemNonunits, hPs, hsum, hum, hvalImpl⟩ :=
    boundedDegree_139 (icc_4 B s A) v cls matrixInProof_58 hvImpl fun q hq => (hAevalIdentity_7 q hq).2.1
  obtain ⟨U, hIccSingleMembership_2, hUo⟩ : ∃ U : icc_4 B s A → ℚ, U singleMembership = hIntegralClosureEqAddMem ∧ ∀ f, f ≠ singleMembership → U f = mulNotMemNonunits f :=
    ⟨fun f => if f = singleMembership then hIntegralClosureEqAddMem else mulNotMemNonunits f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, hIccSingleMembership, hXDistinct⟩ : ∃ P : icc_4 B s A → ℚ, P singleMembership = hEquivRefl_2 ∧ ∀ f, f ≠ singleMembership → P f = v :=
    ⟨fun f => if f = singleMembership then hEquivRefl_2 else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have hNeInProof : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ singleMembership := fun q hq h =>
    (hAevalIdentity_7 q hq).2.2.1 (by rw [h]; exact hSingleMembershipIcc)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((hAevalIdentity_7 q ((hPs q).1 hq)).2.2.2.2.2 (mulNotMemNonunits (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, hvalImpl q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, singleMembership, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = singleMembership
      · rw [hf, hIccSingleMembership_2]
        exact ⟨hIntegerIdentity_2, hEquivRefl⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ mulNotMemNonunits f := (hum f).1
        have hFinrankIdentity : Height.logHeight₁ ((mulNotMemNonunits f : ℕ) : ℚ) = Real.log (mulNotMemNonunits f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [hFinrankIdentity]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = singleMembership
      · rw [hf, hIccSingleMembership]
        exact ⟨hByIdentity_150, hEquivRefl_3⟩
      · rw [hXDistinct f hf]
        have hFinrankIdentity : Height.logHeight₁ ((v : ℤ) : ℚ) = intLogHeight v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast hvImpl, ?_⟩
        rw [hFinrankIdentity]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (hNeInProof q hqv), hXDistinct _ (hNeInProof q hqv)]
    exact ⟨(hAevalIdentity_7 q hqv).1, (hloc q hq).1, (hAevalIdentity_7 q hqv).2.2.2.1⟩
  · rw [hIccSingleMembership_2, hIccSingleMembership, singleMembership_11]
    refine ⟨hIntegrableGt, hEquivRefl_4, hSupportMonomialIdentity, fun i => ?_⟩
    have hSingleMembershipEqIcc_2 : singleMembership.inlEqOne = 1 := by rw [icc_4.inlEqOne, ite_eq_right hHt's]
    rw [hSingleMembershipIcc_2 i, hSingleMembershipEqIcc_2, Nat.cast_one]
    exact hMatroidIndepIffIdentity i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra hqPImpl
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => hqPImpl ((hPs q).2 h)
      have hR := padicValIntInProof_4 L (w q) q (hwq q).1
      have h0 : ∀ a, pMemIdeal (w q) q (x a) = 0 := fun a => by
        have hb := hOB L (w q) q v (x a) (x (inv a)) (hwq q).1 hvImpl (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have hSingleMembershipEqIcc : singleMembership.minNatAbsInProof l c W = W := by rw [icc_4.minNatAbsInProof, ite_eq_right hHt's]
    rw [hIccSingleMembership_2, hIccSingleMembership, singleMembership_11, hSingleMembershipEqIcc]
    refine sumBound_175 Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ hvH ?_ hInfinitePlaceBound
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (hNeInProof q hqv), hXDistinct _ (hNeInProof q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have hA0Impl : 0 < A := by omega
      have hcrImpl := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) hvImpl hE hA0Impl (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (hAevalIdentity_7 q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have hAr : (0 : ℝ) < A := by exact_mod_cast hA0Impl
      have hNeDistinct_14 : (A : ℝ) ≠ 0 := hAr.ne'
      have hdivImpl : (A : ℝ) * (intLogHeight v / A) = intLogHeight v := by field_simp
      have hm := mul_le_mul_of_nonneg_left hcrImpl hAr.le
      rw [mul_add, mul_add, hdivImpl] at hm
      linarith
    · positivity

end Arithmetic.WittVectorMethod.BlowupSubstitution
