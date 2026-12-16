import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.DerivIdealSheafIteratePowLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

namespace RadicalIdemRadicalMonoTheory

open ModularRelationBounds

theorem lift {y k k' a : ℕ} (ha : a ≤ iteratedTower k y) (h : k ≤ k') : a ≤ iteratedTower k' y :=
  ha.trans (monotoneNatOfLeSuccAddBoundLe h y)

theorem mulLeMax {y k a b : ℕ} (hy : ContainsSpecialLinearImpl y) (ha : a ≤ iteratedTower k y) (hb : b ≤ iteratedTower k y) : a * b ≤ iteratedTower (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem add_memInProof {y k a b : ℕ} (hy : ContainsSpecialLinearImpl y) (ha : a ≤ iteratedTower k y) (hb : b ≤ iteratedTower k y) : a + b ≤ iteratedTower (k + 1) y := by
  have ht : 65536 ≤ iteratedTower k y := hy.mapDomainEqDegree k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem derivIdealSheafIterate_pow_le {y k a b : ℕ} (hy : ContainsSpecialLinearImpl y) (ha : a ≤ iteratedTower k y) (hb : b ≤ iteratedTower k y) : a ^ b ≤ iteratedTower (k + 2) y :=
  powLeAdd_3 hy (c := 1) (by norm_num) (ha.trans (addBound_253 k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : ContainsSpecialLinearImpl y) (hc : c ≤ 65536) (k : ℕ) : c ≤ iteratedTower k y :=
  le_trans (le_trans hc hy) (xBound k y)

theorem powLePowRightLeTransLe {y B : ℕ} (hy : ContainsSpecialLinearImpl y) (hB : B ≤ y) : zilberPinkHeightsIdentity B ≤ iteratedTower 2 y := by
  have h1 : 10 ^ 58 ≤ iteratedTower 1 y := by
    rw [addEqPow, depEqZero]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ iteratedTower 1 y := add_memInProof hy hB (small hy (by norm_num) 0)
  unfold zilberPinkHeightsIdentity
  exact mulLeMax hy h1 h2

theorem monotoneInProof_65 (n h : ℕ) : Monotone (isUnitIffEval n h) := fun a b hab => by
  unfold isUnitIffEval; exact succPowLePowRightLe _ (by omega)

theorem sqrtBound_5 (n h : ℕ) (x : ℕ) : x ≤ isUnitIffEval n h x := by
  unfold isUnitIffEval; exact le_trans (by omega) (xBound _ _)

theorem monotoneInProof_88 {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (rangeEqD ν A B D n) := fun a b hab => by
  unfold rangeEqD
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem mulLeAdd_71 {n A B D y : ℕ} (hy : ContainsSpecialLinearImpl y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    rangeEqD (isUnitIffEval n (4 * zilberPinkHeightsIdentity B)) A B D n y ≤ iteratedTower (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ iteratedTower k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ iteratedTower k y := fun k => xBound k y
  have hk := powLePowRightLeTransLe hy hB
  have h1 : ex n ≤ iteratedTower 3 y := by unfold ex; exact succPowLePowRightLe 3 (by omega)
  have h2 : n + 1 ≤ iteratedTower 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ iteratedTower 5 y := derivIdealSheafIterate_pow_le hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ iteratedTower 7 y := derivIdealSheafIterate_pow_le hy (hy0 5) hE
  have ha1Impl : 8 * y ^ ex n ^ (n + 1) ≤ iteratedTower 8 y := mulLeMax hy (h0 8 (by norm_num) 7) hz
  have ha2Impl : 4 * zilberPinkHeightsIdentity B ≤ iteratedTower 8 y := lift (mulLeMax hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have ha3Impl : 6 * n ≤ iteratedTower 9 y := lift (mulLeMax hy (h0 6 (by norm_num) 0) (by rw [depEqZero]; omega)) (by norm_num)
  have hargImpl : 8 * y ^ ex n ^ (n + 1) + 4 * zilberPinkHeightsIdentity B + 6 * n + 16 ≤ iteratedTower 11 y :=
    add_memInProof hy (add_memInProof hy (add_memInProof hy ha1Impl ha2Impl) ha3Impl) (h0 16 (by norm_num) 10)
  have hnuImpl : isUnitIffEval n (4 * zilberPinkHeightsIdentity B) (y ^ ex n ^ (n + 1)) ≤ iteratedTower (4 * n + 30) y := by
    unfold isUnitIffEval
    calc iteratedTower (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * zilberPinkHeightsIdentity B + 6 * n + 16)
        ≤ iteratedTower (4 * n + 19) (iteratedTower 11 y) := succPowLePowRightLe _ hargImpl
      _ = iteratedTower (4 * n + 30) y := by rw [addIdentity_19]
  have hAD : 4 * A * D ≤ iteratedTower (4 * n + 30) y :=
    lift (mulLeMax hy (mulLeMax hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * isUnitIffEval n (4 * zilberPinkHeightsIdentity B) (y ^ ex n ^ (n + 1)) ≤ iteratedTower (4 * n + 31) y := mulLeMax hy hAD hnuImpl
  have h2p : 2 ^ (n + 10) ≤ iteratedTower 2 y := by
    refine le_trans ?_ (addBound_253 1 y)
    rw [addEqPow, depEqZero]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : zilberPinkHeightsIdentity B * 2 ^ (n + 10) ≤ iteratedTower (4 * n + 31) y := lift (mulLeMax hy hk h2p) (by omega)
  have := derivIdealSheafIterate_pow_le hy hV hex
  unfold rangeEqD
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem powLeMul_15 {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ iteratedTower c y) :
    ∀ j, f^[j] M ≤ iteratedTower (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, depEqZero]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (iteratedTower (j * c) M) := hf (powLeMul_15 hf hM j)
      _ ≤ iteratedTower c (iteratedTower (j * c) M) := hM _ (xBound _ _)
      _ = iteratedTower ((j + 1) * c) M := by rw [addIdentity_19]; congr 1; ring

theorem unfoldRadical {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : MvPolynomialEvalCondition_9 K δ p)
    (hδ : δ ≤ δ') : MvPolynomialEvalCondition_9 K δ' p := by
  unfold MvPolynomialEvalCondition_9 at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem unfoldInProof_3 {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : FormsNcardCondition K ω p)
    (hω : ω ≤ ω') : FormsNcardCondition K ω' p := by
  unfold FormsNcardCondition at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx hvImpl => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold MvPolynomialEvalCondition_10 at a
    obtain ⟨G, hG, h0, hd, hvImpl, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, hvImpl, hc⟩
  · have hb := b i x hx hvImpl
    unfold DiscriminantCondition_3 at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, e3Impl, e4⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, e3Impl, e4.trans (by exact_mod_cast hω)⟩

end RadicalIdemRadicalMonoTheory

open ModularRelationBounds RadicalIdemRadicalMonoTheory

theorem restrictScalarsSuccLeOfLtMap : submoduleBinaryPolynomial → IntermediateFieldIdealCondition_2 → IntermediateFieldIntermediateField := by
  intro hAevalEqPow hopt A B hA habc n δ D r t K₀ p ht hfd hfr hCutEqMin
  have hFG : IntermediateFieldAdjoinCondition D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ zilberPinkHeightsIdentity B := Nat.succ_le_of_lt (by unfold zilberPinkHeightsIdentity; positivity)
  have hyp : OrderReductionHypotheses A B (isUnitIffEval n (4 * zilberPinkHeightsIdentity B)) n :=
    ⟨hA, habc, monotoneInProof_65 n _, sqrtBound_5 n _, hAevalEqPow n _ (by omega)⟩
  have hEval_5 : MvPolynomialEvalCondition_9 ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := unfoldRadical hCutEqMin (by omega)
  have hf := hopt A B (isUnitIffEval n (4 * zilberPinkHeightsIdentity B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) hEval_5
  refine unfoldInProof_3 hf ?_
  have expInProof_148 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold submoduleInProof
  rw [expInProof_148]
  calc (rangeEqD (isUnitIffEval n (4 * zilberPinkHeightsIdentity B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ iteratedTower ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        powLeMul_15 (monotoneInProof_88 (monotoneInProof_65 n _) A B D n)
          (fun y hy => mulLeAdd_71 (show ContainsSpecialLinearImpl y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ iteratedTower ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := monotoneNatOfLeSuccAddBoundLe (by nlinarith) _

end ModularOptimalSubvarieties
