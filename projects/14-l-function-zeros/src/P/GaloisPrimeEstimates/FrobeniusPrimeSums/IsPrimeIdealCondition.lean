module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.AtTopPos
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.HouseIdentity
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PowBound
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PowLeLog

@[expose] public section

namespace ZeroFreeHalfPlane

open Filter NumberField ValFrameCondition


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def IsPrimeIdealCondition (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ identityFrobeniusPrimes L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ identityFrobeniusPrimes L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem idealLeFinrank_2 {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          IsPrimeIdealCondition L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with hSubEqD
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, expSym, hcg, hExpSymNonneg, hgen⟩ := idealIdentity_57 L
  set m₀ : ℕ := Nat.factorial ⌈expSym⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! hgenInProof hgenInProof_2 flipCondition_13 hgen' using hgen
  have hNeInProof : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ hNeInProof
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have hq0Impl : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * expSym / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, hIcoInclusion⟩ := atTopPos L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) expSym with hC
  have submoduleMatrix_21 : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hLeMaxRightIdentity_28 : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hIntegrableGtMul : expSym ≤ C := le_max_right _ _
  have hC0Impl : 0 < C := lt_of_lt_of_le hExpSymNonneg hIntegrableGtMul
  refine ⟨B + 1, C, m₀, hC0Impl, hm, ?_⟩
  filter_upwards [hIcoInclusion, powLeLog_16 hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx differentiableOnEqExp hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, hKeys_2, hKeys, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have hValueNonneg_2 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have hLtOfLtOfLeIdentity_15 : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hKeys_2
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈expSym * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ identityFrobeniusPrimes L) with hT
  have hTm : ∀ P ∈ T, P ∈ identityFrobeniusPrimes L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (flipCondition_13 P), infinitePlaceInProof_29 s ((flipCondition_13 P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hkeyImpl
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (elimInrDep_7 (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with rangeInProof_126
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have hgPImpl := hgen' P hPs
    have hh : house ((flipCondition_13 P : 𝓞 L) : L) ≤ expSym * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [ZeroFreeHalfPlane.houseIffNorm (by positivity)]
      intro σ
      refine (hgPImpl.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have prodMulDistribHprod := infinitePlaceMembership (R := expSym * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [rangeInProof_126, hkeyImpl]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨prodMulDistribHprod, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) hValueNonneg_2]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [rangeInProof_126, Finset.card_product, Finset.card_product, Finset.card_univ, cardFinrank_2,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact powBoundInProof_655 hd hm hExpSymNonneg.le hValueNonneg_2 hζ1 hLtOfLtOfLeIdentity_15
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have hb0Impl : 0 < b := by rw [hb]; positivity
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc hLtOfLtOfLeIdentity_15]
  have hKeysEqBy : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ hTne.choose_spec⟩ hKeysEqBy
  set F := T.filter (fun P => key P = y) with hF
  have hBall : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' hBall with hAlgebraMapEqAeval
  have edgeInProof_8 : Y ∈ F := F.min'_mem hBall
  have logInProof_158 : Y ∈ T := (Finset.mem_filter.mp edgeInProof_8).1
  have hKeyIdentity : key Y = y := (Finset.mem_filter.mp edgeInProof_8).2
  obtain ⟨hYLeS, hHq, hOneIdentity_12⟩ := hTm Y logInProof_158
  obtain ⟨hHgen, logInProof_151, hHgen_9, -, hHgen_4, hYBound_2⟩ := hgen' Y hYLeS
  have hYLeP : Y.Prime := hYLeS.1
  have hPowIdentity_831 : x ^ A ≤ Y := hKeys_2.trans hHq
  have hMBound_7 : m₀ < Y := by exact_mod_cast hxm.trans_le hPowIdentity_831
  refine ⟨Y, F.erase Y, hgenInProof Y, flipCondition_13 Y, hgenInProof, hPowIdentity_831, ?_, hMBound_7,
    ⟨hHgen.1, logInProof_151, hYLeS, hDvdMul hHgen_9 hHgen_4, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := hOneIdentity_12
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := hYBound_2 φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (flipCondition_13 Y : L)‖ := mul_le_mul hLeMaxRightIdentity_28 h1 (by positivity) hC0Impl.le
    · exact h2.trans (mul_le_mul_of_nonneg_right hIntegrableGtMul (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨hPY, overInProof_24⟩ := hP
    have hPdimT : P ∈ T := (Finset.mem_filter.mp overInProof_24).1
    have coreInProof : key P = y := (Finset.mem_filter.mp overInProof_24).2
    obtain ⟨hPs, hHq_2, hP2⟩ := hTm P hPdimT
    obtain ⟨hHgen_6, hnPImpl, hHgen_7, -, hHgen_8, -⟩ := hgen' P hPs
    have hPp : P.Prime := hPs.1
    have hYBound : Y < P := lt_of_le_of_ne (F.min'_le P overInProof_24) (Ne.symm hPY)
    have hMStrictBound_2 : m₀ < P := hMBound_7.trans hYBound
    have hkkImpl := coreInProof.trans hKeyIdentity.symm
    simp only [hkeyImpl, Prod.mk.injEq] at hkkImpl
    obtain ⟨hq1Impl, hq2Impl, hq3⟩ := hkkImpl
    refine ⟨hPs, hYBound, ?_, hHgen_6,
      hNotMem hPp hYLeP hm hMStrictBound_2 hPY hHgen_6 hnPImpl hHgen.1 logInProof_151 hHgen_9 hHgen_4, ?_⟩
    · have hMulIdentity_416 : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have e3Impl : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ hMulIdentity_416, add_mul, div_mul_cancel₀ _ hMulIdentity_416.ne', one_mul] at e3Impl
      nlinarith
    · have hh : house (((flipCondition_13 P - flipCondition_13 Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := houseLeMul hs0 hq2Impl
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, derivationInProof_133⟩ := houseIdentity_9 hm hq1Impl hh
      refine ⟨w, derivationInProof_133.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact idealSpanMem hHgen_7
      · rw [← hw]
        exact powNotMem_3 hPp hm hMStrictBound_2 hHgen_6 hHgen_7 hHgen_8
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ edgeInProof_8
    have hLLeY : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast hYLeP.pos) hOneIdentity_12
    have hl := differentiableOnEqExp Y₀ ζ hKeys_2 hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ hC0Impl]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left submoduleMatrix_21 (by linarith)
    linarith

end ZeroFreeHalfPlane
