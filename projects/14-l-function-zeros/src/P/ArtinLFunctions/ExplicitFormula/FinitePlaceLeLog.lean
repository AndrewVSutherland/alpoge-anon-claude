module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import P.ArtinLFunctions.ExplicitFormula.PolynomialEvalEval
public import P.ArtinLFunctions.ExplicitFormula.CardLeSqrt
public import P.ArtinLFunctions.ExplicitFormula.NormBound
public import P.ArtinLFunctions.ExplicitFormula.LogDerivLeMul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ConeSpaceCondition

theorem logDerivIdentity_2 {n : ℕ} (ρ : Fin n → ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : Differentiable ℂ g) (hz : (∏ i, (z - ρ i)) * g z ≠ 0) :
    logDeriv (fun w => (∏ i, (w - ρ i)) * g w) z = ∑ i, (z - ρ i)⁻¹ + logDeriv g z := by
  have hP : ∏ i, (z - ρ i) ≠ 0 := left_ne_zero_of_mul hz
  have hgzImpl : g z ≠ 0 := right_ne_zero_of_mul hz
  have hi : ∀ i, z - ρ i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have hfunImpl : (fun w => ∏ i, (w - ρ i)) = ∏ i ∈ Finset.univ, fun w => w - ρ i := by
    funext w; rw [Finset.prod_apply]
  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _
  rw [logDeriv_mul z hP hgzImpl (by fun_prop) (hg z), hfunImpl,
    logDeriv_prod (fun i _ => hi i) (fun i _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [logDeriv_apply]

theorem integralBound_32 (a γ t : ℝ) (ha : 0 < a) :
    ∫ u in t..t + 1, a / (a ^ 2 + (u - γ) ^ 2) ≤ Real.pi := by
  have hpos : ∀ u : ℝ, 0 < a ^ 2 + (u - γ) ^ 2 := fun u => by positivity
  have hderiv : ∀ u, HasDerivAt (fun u => Real.arctan ((u - γ) / a))
      (a / (a ^ 2 + (u - γ) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u => (u - γ) / a) (1 / a) u :=
      ((hasDerivAt_id' u).sub_const γ).div_const a
    convert h1.arctan using 1
    field_simp
  have hcont : Continuous fun u : ℝ => a / (a ^ 2 + (u - γ) ^ 2) :=
    continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((t + 1 - γ) / a),
    Real.neg_pi_div_two_lt_arctan ((t - γ) / a)]

theorem powerSeriesEqMvPolynomial (D : MatrixInProof_3 sh) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : D.idx) (c : ℂ), c.re = 2 →
    ∃ (n : ℕ) (ρ : Fin n → ℂ), (n : ℝ) ≤ L * Real.log (2 + |c.im|) ∧ (∀ i, (ρ i).re ≤ 1 / 2) ∧
      ∀ z, ‖z - c‖ ≤ 13 / 8 → D.fn k z ≠ 0 →
        ‖logDeriv (D.fn k) z - ∑ i, (z - ρ i)⁻¹‖ ≤ L * Real.log (2 + |c.im|) := by
  obtain ⟨K, hK⟩ := MemSphereIffNormDiffContOnClTheory.logDerivLeMul
  set C := D.C with hCdef
  set B := D.B with hBdefImpl
  set a := Real.log (C ^ 2 + 2) + |B| * Real.log 3 with hAEqAdd_2
  set hLNonneg := a / Real.log 2 + |B| with maxInProof_120
  set hCardEqCardImageLe_5 := 1 + Real.log 14 / Real.log (15 / 14) with logInProof_191
  set L := (1 / Real.log (15 / 14) + |K| * hCardEqCardImageLe_5) * hLNonneg with hLdef
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have realInProof_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hLogEqLogNonneg_132 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have hLogEqLogPos_10 : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg C]))
    (mul_nonneg (abs_nonneg B) realInProof_36)
  have hAddNonnegIdentity_2 : 0 ≤ hLNonneg := add_nonneg (div_nonneg ha0 hl2Impl.le) (abs_nonneg B)
  have hAddNonnegIdentity_4 : 0 ≤ hCardEqCardImageLe_5 := add_nonneg zero_le_one (div_nonneg hLogEqLogNonneg_132 hLogEqLogPos_10.le)
  have hMulNonnegIdentity_7 : 0 ≤ L := mul_nonneg (add_nonneg (div_nonneg zero_le_one hLogEqLogPos_10.le)
    (mul_nonneg (abs_nonneg K) hAddNonnegIdentity_4)) hAddNonnegIdentity_2
  refine ⟨L, hMulNonnegIdentity_7, fun k c hc => ?_⟩
  set x := |c.im| with hxdef
  have hx0 : 0 ≤ x := abs_nonneg _
  have hfc : D.fn k c ≠ 0 := D.hValueNeZero_4 k c (by rw [hc]; norm_num)
  have hceq : c = 2 + (c.im : ℂ) * I := by apply Complex.ext <;> simp [hc]
  have hlowImpl : 1 / C ≤ ‖D.fn k c‖ := by
    have h := D.lower k c.im
    rwa [← hceq] at h
  have hCPos : 0 < C := by
    by_contra hC
    push_neg at hC
    have h := D.rankLePow k c (by rw [hc]; norm_num)
    have h1 : C * (1 + ‖c‖) ^ B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    exact hfc (norm_le_zero_iff.mp (h.trans h1))
  set Y := (5 + x) ^ |B| with hAlgebraMapEqAeval
  have hHahnSeriesIdentity : 1 ≤ Y := Real.one_le_rpow (by linarith) (abs_nonneg B)
  set M := C ^ 2 * Y + 2 with hMdefImpl
  have hM2 : 2 ≤ M := by nlinarith [sq_nonneg C]
  have hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖D.fn k z‖ ≤ M * ‖D.fn k c‖ := by
    intro z hz
    have hreImpl : 0 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
      rw [sub_re, hc] at h1
      linarith [(abs_le.mp h1).1]
    have hcnImpl : ‖c‖ ≤ 2 + x := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc] at h
      norm_num at h
      linarith
    have hznImpl : ‖z‖ ≤ 4 + x := by
      have h := norm_add_le (z - c) c
      rw [sub_add_cancel] at h
      linarith
    have hgr := D.rankLePow k z hreImpl
    have hpowImpl : (1 + ‖z‖) ^ B ≤ Y := by
      calc (1 + ‖z‖) ^ B ≤ (1 + ‖z‖) ^ |B| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_abs_self B)
        _ ≤ Y := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg B)
    have hAddEqAbsNonneg : ‖D.fn k z‖ ≤ C * Y := hgr.trans (mul_le_mul_of_nonneg_left hpowImpl hCPos.le)
    calc ‖D.fn k z‖ ≤ C * Y := hAddEqAbsNonneg
      _ = C ^ 2 * Y * (1 / C) := by field_simp
      _ ≤ C ^ 2 * Y * ‖D.fn k c‖ := mul_le_mul_of_nonneg_left hlowImpl (by positivity)
      _ ≤ M * ‖D.fn k c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hLogIdentity_35 : Real.log (5 + x) ≤ Real.log 3 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hLogIdentity_3 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have hLogLeLx : 0 ≤ Real.log (2 + x) := hl2Impl.le.trans hLogIdentity_3
  have hMeasureLeAdd : Real.log M ≤ hLNonneg * Real.log (2 + x) := by
    have hMle : M ≤ (C ^ 2 + 2) * Y := by nlinarith [sq_nonneg C]
    have hMap_12 := mul_le_mul_of_nonneg_left hLogIdentity_35 (abs_nonneg B)
    have haaImpl : a ≤ a / Real.log 2 * Real.log (2 + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2Impl]
      exact mul_le_mul_of_nonneg_left hLogIdentity_3 ha0
    calc Real.log M ≤ Real.log ((C ^ 2 + 2) * Y) := Real.log_le_log (by linarith) hMle
      _ = Real.log (C ^ 2 + 2) + |B| * Real.log (5 + x) := by
          rw [Real.log_mul (by positivity) (by positivity), hAlgebraMapEqAeval, Real.log_rpow (by linarith)]
      _ ≤ a + |B| * Real.log (2 + x) := by rw [hAEqAdd_2]; linarith
      _ ≤ hLNonneg * Real.log (2 + x) := by rw [maxInProof_120, add_mul]; linarith
  have hLogEqLogNonneg_32 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨n, ρ, g, hρ, hg, hg0, hfg⟩ := MemSphereIffNormDiffContOnClTheory.aevalAevalEqEvalEval (D.fn k) c (D.polynomialEqEval_2 k) hfc
  have hn := MemSphereIffNormDiffContOnClTheory.cardLeSqrt_2 (D.fn k) g c n ρ M hg hρ hfg hfc hM
  have hq := MemSphereIffNormDiffContOnClTheory.normBoundInProof_92 (D.fn k) g c n ρ M hg hρ hfg hfc hM
  set A := Real.log M + n * Real.log 14 with hAEqAdd
  have hA0Impl : 0 ≤ A := add_nonneg hLogEqLogNonneg_32 (mul_nonneg (Nat.cast_nonneg n) hLogEqLogNonneg_132)
  have hexpImpl : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖ := by
    intro z hz
    calc ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := hq z hz
      _ = Real.exp A * ‖g c‖ := by
          rw [hAEqAdd, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
  have hBC := hK g c A hg hg0 hA0Impl hexpImpl
  have hn' : (n : ℝ) ≤ Real.log M / Real.log (15 / 14) := by
    rw [le_div_iff₀ hLogEqLogPos_10]; exact hn
  have hOneLeLog : L * Real.log (2 + x) = hLNonneg * Real.log (2 + x) / Real.log (15 / 14) +
      |K| * (hCardEqCardImageLe_5 * (hLNonneg * Real.log (2 + x))) := by
    rw [hLdef]; ring
  have hrestImpl : 0 ≤ |K| * (hCardEqCardImageLe_5 * (hLNonneg * Real.log (2 + x))) := by positivity
  have hOneBound_24 : 0 ≤ hLNonneg * Real.log (2 + x) / Real.log (15 / 14) := by positivity
  have hA : A ≤ hCardEqCardImageLe_5 * (hLNonneg * Real.log (2 + x)) := by
    have h1 : (n : ℝ) * Real.log 14 ≤ Real.log M / Real.log (15 / 14) * Real.log 14 :=
      mul_le_mul_of_nonneg_right hn' hLogEqLogNonneg_132
    calc A = Real.log M + n * Real.log 14 := rfl
      _ ≤ Real.log M + Real.log M / Real.log (15 / 14) * Real.log 14 := by linarith
      _ = hCardEqCardImageLe_5 * Real.log M := by rw [logInProof_191]; ring
      _ ≤ hCardEqCardImageLe_5 * (hLNonneg * Real.log (2 + x)) := mul_le_mul_of_nonneg_left hMeasureLeAdd hAddNonnegIdentity_4
  refine ⟨n, ρ, ?_, ?_, ?_⟩
  · have h1 : Real.log M / Real.log (15 / 14) ≤ hLNonneg * Real.log (2 + x) / Real.log (15 / 14) := by
      gcongr
    linarith
  · intro i
    by_contra h
    push_neg at h
    exact D.hValueNeZero_4 k (ρ i) h (by
      rw [hfg]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) _)
  · intro z hz hfz
    have hfunImpl : D.fn k = fun w => (∏ i, (w - ρ i)) * g w := funext hfg
    have hz' : (∏ i, (z - ρ i)) * g z ≠ 0 := by rw [← hfg]; exact hfz
    rw [hfunImpl, logDerivIdentity_2 ρ g z hg hz', add_sub_cancel_left]
    calc ‖logDeriv g z‖ ≤ K * A := hBC z hz
      _ ≤ |K| * A := mul_le_mul_of_nonneg_right (le_abs_self K) hA0Impl
      _ ≤ |K| * (hCardEqCardImageLe_5 * (hLNonneg * Real.log (2 + x))) := mul_le_mul_of_nonneg_left hA (abs_nonneg K)
      _ ≤ L * Real.log (2 + x) := by linarith

end ConeSpaceCondition

theorem MatrixInProof_3.finitePlaceLeLog (D : MatrixInProof_3 sh) : ∃ C : ℝ,
    (∀ (k : D.idx) (δ t : ℝ), 0 < δ → δ ≤ 1 →
      ∫ s in t..t + 1, |D.expBound k δ s| ≤ C * Real.log (2 + |t|)) ∧
    ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C * Real.log (2 + |s.im|) / δ := by
  obtain ⟨L, hL0Impl, hL⟩ := ConeSpaceCondition.powerSeriesEqMvPolynomial D
  have hpi := Real.pi_pos
  refine ⟨2 * (Real.pi + 1) * L, ?_, ?_⟩
  · intro k δ t hδ hδ1
    set c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * I with hCEqAdd
    have hSeparable : c.re = 2 := by simp [c]
    have hInvZpow : c.im = t + 1 / 2 := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c hSeparable
    rw [hInvZpow] at hn hE
    set logLeNatAbs := Real.log (2 + |t + 1 / 2|) with logInProof_202
    have hValueNonneg_53 : 0 ≤ logLeNatAbs := Real.log_nonneg (by linarith [abs_nonneg (t + 1 / 2)])
    have hLogEqBy_38 : logLeNatAbs ≤ 2 * Real.log (2 + |t|) := by
      have ht := abs_add_le t (1 / 2)
      have ht0Impl := abs_nonneg t
      rw [logInProof_202, ← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith [abs_nonneg (t + 1 / 2)])
      rw [show (2 + |t|) ^ (2 : ℝ) = (2 + |t|) ^ (2 : ℕ) by norm_cast]
      norm_num at ht ⊢
      nlinarith
    set P : Fin n → ℝ → ℝ := fun i u =>
      (1 / 2 + δ - (ρ i).re) / ((1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2) with hPdef
    have hai : ∀ i, 0 < 1 / 2 + δ - (ρ i).re := fun i => by linarith [hρ i]
    have hProdEqProdNonneg : ∀ i u, 0 ≤ P i u := fun i u => div_nonneg (hai i).le (by positivity)
    have hcont : ∀ i, Continuous (P i) := fun i => by
      have hpos : ∀ u : ℝ, 0 < (1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2 :=
        fun u => by have := hai i; positivity
      exact continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
    have hptImpl : ∀ u ∈ Set.Icc t (t + 1), |D.expBound k δ u| ≤ ∑ i, P i u + L * logLeNatAbs := by
      intro u hu
      set s : ℂ := 1 / 2 + δ + u * I with hsdef
      have hr : (s - c).re = δ - 3 / 2 := by simp [s, c]; ring
      have hi : (s - c).im = u - t - 1 / 2 := by simp [s, c]; ring
      have hscImpl : ‖s - c‖ ≤ 13 / 8 := by
        have hsq : ‖s - c‖ ^ 2 ≤ (13 / 8) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
          nlinarith [hu.1, hu.2]
        nlinarith [norm_nonneg (s - c)]
      have hfsImpl : D.fn k s ≠ 0 := D.hValueNeZero_4 k s (by simp [s]; linarith)
      have hEImpl := hE s hscImpl hfsImpl
      have hreImpl : ∀ i, ((s - ρ i)⁻¹).re = P i u := by
        intro i
        have h1 : (s - ρ i).re = 1 / 2 + δ - (ρ i).re := by simp [s]
        have h2 : (s - ρ i).im = u - (ρ i).im := by simp [s]
        rw [Complex.inv_re, Complex.normSq_apply, h1, h2, hPdef]
        ring
      have hw : D.expBound k δ u = (∑ i, (s - ρ i)⁻¹).re +
          (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re := by
        rw [MatrixInProof_3.expBound, ← Complex.add_re, add_sub_cancel]
      rw [hw, Complex.re_sum]
      simp only [hreImpl]
      calc |∑ i, P i u + (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re|
          ≤ |∑ i, P i u| + |(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re| := abs_add_le _ _
        _ ≤ ∑ i, P i u + L * logLeNatAbs := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hProdEqProdNonneg i u)]
          exact add_le_add le_rfl ((Complex.abs_re_le_norm _).trans hEImpl)
    have hIntervalIntegrableIdentity_3 : IntervalIntegrable (fun u => ∑ i, P i u) volume t (t + 1) :=
      (continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable _ _
    have hIsIntegralIdentity_12 : ∀ i, ∫ u in t..t + 1, P i u ≤ Real.pi := fun i =>
      ConeSpaceCondition.integralBound_32 _ _ t (hai i)
    calc ∫ s in t..t + 1, |D.expBound k δ s| ≤ ‖∫ s in t..t + 1, |D.expBound k δ s|‖ :=
          Real.le_norm_self _
      _ ≤ ∫ u in t..t + 1, (∑ i, P i u + L * logLeNatAbs) := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · exact Filter.Eventually.of_forall fun u hu => by
              rw [Real.norm_eq_abs, abs_abs]; exact hptImpl u ⟨hu.1.le, hu.2⟩
          · exact hIntervalIntegrableIdentity_3.add intervalIntegrable_const
      _ = (∑ i, ∫ u in t..t + 1, P i u) + L * logLeNatAbs := by
          rw [intervalIntegral.integral_add hIntervalIntegrableIdentity_3 intervalIntegrable_const,
            intervalIntegral.integral_finset_sum fun i _ => (hcont i).intervalIntegrable _ _,
            intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ (∑ _i : Fin n, Real.pi) + L * logLeNatAbs := by
          gcongr with i
          exact hIsIntegralIdentity_12 i
      _ = n * Real.pi + L * logLeNatAbs := by simp
      _ ≤ (Real.pi + 1) * (L * logLeNatAbs) := by nlinarith
      _ ≤ (Real.pi + 1) * (L * (2 * Real.log (2 + |t|))) := by gcongr
      _ = 2 * (Real.pi + 1) * L * Real.log (2 + |t|) := by ring
  · intro k δ s hδ hδ1 hs1 hs2Impl
    set c : ℂ := 2 + (s.im : ℂ) * I with hCEqAdd
    have hSeparable : c.re = 2 := by simp [c]
    have hInvZpow : c.im = s.im := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c hSeparable
    rw [hInvZpow] at hn hE
    have hscImpl : ‖s - c‖ ≤ 13 / 8 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - c)
      have hr : (s - c).re = s.re - 2 := by simp [c]
      have hi : (s - c).im = 0 := by simp [c]
      rw [hr, hi, abs_zero, add_zero] at h
      have : |s.re - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hfsImpl : D.fn k s ≠ 0 := D.hValueNeZero_4 k s (by linarith)
    have hEImpl := hE s hscImpl hfsImpl
    have hsum : ‖∑ i, (s - ρ i)⁻¹‖ ≤ n / δ := by
      calc ‖∑ i, (s - ρ i)⁻¹‖ ≤ ∑ i, ‖(s - ρ i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 1 / δ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv, one_div]
            apply inv_anti₀ hδ
            calc δ ≤ (s - ρ i).re := by rw [sub_re]; linarith [hρ i]
              _ ≤ ‖s - ρ i‖ := Complex.re_le_norm _
        _ = n / δ := by simp [div_eq_mul_inv]
    set logLeNatAbs := Real.log (2 + |s.im|) with logInProof_202
    have hlg : 0 ≤ logLeNatAbs := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hMulEqMulNonneg_84 : 0 ≤ L * logLeNatAbs := mul_nonneg hL0Impl hlg
    calc ‖logDeriv (D.fn k) s‖
        = ‖(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹) + ∑ i, (s - ρ i)⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ L * logLeNatAbs + n / δ := (norm_add_le _ _).trans (add_le_add hEImpl hsum)
      _ ≤ L * logLeNatAbs / δ + L * logLeNatAbs / δ := by
          gcongr
          exact le_div_self hMulEqMulNonneg_84 hδ hδ1
      _ = 2 * (L * logLeNatAbs) / δ := by ring
      _ ≤ 2 * (Real.pi + 1) * L * logLeNatAbs / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi.le hMulEqMulNonneg_84])
            (inv_nonneg.mpr hδ.le)

end ArtinLSeries
