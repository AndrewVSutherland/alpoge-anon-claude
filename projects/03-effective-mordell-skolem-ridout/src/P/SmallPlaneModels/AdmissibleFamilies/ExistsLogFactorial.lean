module
public import P.SmallPlaneModels.AdmissibleFamilies.MulIdentity
public import P.SmallPlaneModels.AdmissibleFamilies.InlConditionLamCondition
public import P.SmallPlaneModels.SectionLatticeNorms.MatrixEqValuation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) {f : BranchCarrier s.σ.g → X.K}

theorem existsTendstoGtComputableGt_2 (hT : LogConditionLeafData) {Q : ℝ} {lam : BranchCarrier s.σ.g → ℝ}
    (hf : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1)
      ((C.matrixCard hT).norm s.logInProof_14 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer 4) 4, ∃ c : Fin (branchInProof s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : InfiniteGoodLinesPivotData s, ∀ (A : ℕ) (tendstoGt_10 : BranchCarrier s.σ.g → X.F) (computableGt_4 : X.F) pivot,
      C.HeightOneSpectrumFiniteInfiniteData f t (t.evalIff A tendstoGt_10 computableGt_4) ((s.σ.irredInProof * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.irredInProof * s.β.d) *
        r ^ (s.σ.irredInProof * s.β.d - 1)) pivot l := by
  classical
  have hSubsetAdjoinIdentity_2 : ∀ i, f i ∈ X.bijectiveKer i.1.1 := fun i => FrameFrameHeightOneSpectrumTrivData.sMemE ((hf i.1).mem i.2)
  have hat : (C.matrixCard hT).heightOneSpectrum_8 l = inrInProof_6 (C.finitePlace_5 l) := by
    simp [PairHeightOneSpectrumRangeLaData.matrixCard, hl]
  have hb := hf (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, hvImpl⟩ := FrameFrameHeightOneSpectrumTrivData.matrixEqValuation_2 (C.matrixCardBijectiveKer hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, hgood, hLineIdentity, hLogBound_36, hidx, hInjectiveEqBy⟩ := InfiniteGoodLinesPivotData.prodIdentity_34 (s := s) false false
    (L := inrInProof_6 (C.finitePlace_5 l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.mulLeLog_3.1
  refine ⟨t, fun A tendstoGt_10 computableGt_4 pivot => ?_⟩
  have hscImpl : ∀ a, t.evalIff A tendstoGt_10 computableGt_4 (s.inlTwoLe a) = 1 := fun a => by simp [InfiniteGoodLinesPivotData.evalIff, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [hLineIdentity] at hη
    rcases c' with i' | _ | _
    · simp only [InfiniteGoodLinesPivotData.evalIff, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (FrameFrameHeightOneSpectrumTrivData.tailGtIff.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [InfiniteGoodLinesPivotData.evalIff, hgood, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [InfiniteGoodLinesPivotData.evalIff, one_smul]
      exact C.fieldIdentityMembership hη
  obtain ⟨N, hN1, hNM⟩ := C.mulIdentity_424 hSubsetAdjoinIdentity_2 t (sc := t.evalIff A tendstoGt_10 computableGt_4) (fun a => by rw [hscImpl]; exact one_ne_zero) (M := M) (by
    have hmat : (Matrix.of fun e a => ((C.fieldIdentity (t.line e)).aevalIdentityTrace
        ((C.fieldIdentity (t.line e)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.evalIff A tendstoGt_10 computableGt_4 c • C.jumpInProof f (t.line e) c) ^ (t.eeInProof e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.matrixCard hT).frame (c e)).modularFormInProof_2 4 (fun a => f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [hInjectiveEqBy X.K (fun c => t.evalIff A tendstoGt_10 computableGt_4 c • C.jumpInProof f (t.line e) c) e]
      simp only [hscImpl, one_smul, hidx, hLogBound_36, Frame.modularFormInProof_2]
      rfl
    rw [hmat]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [hscImpl, one_mul] at h
  rw [hscImpl, mul_one, h]
  exact hvImpl pivot j

private theorem valuationLeOne_3 (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem HeightOneSpectrumFiniteInfiniteData.pivotInProof {t : InfiniteGoodLinesPivotData s} {sc : BranchCarrierCarrier s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (branchInProof s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.HeightOneSpectrumFiniteInfiniteData f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.HeightOneSpectrumFiniteInfiniteData f t sc (w * z) pivot l := by
  obtain ⟨N, hN, hvImpl⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (hvImpl j)⟩

private theorem existsTendstoGtComputableGt_3 {J : ℝ} (he : X.SubmoduleReductionData J e) (hT : LogConditionLeafData) {Q : ℝ}
    {lam : BranchCarrier s.σ.g → ℝ}
    (hf : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1)
      ((C.matrixCard hT).norm s.logInProof_14 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer 4) 4, ∃ c : Fin (branchInProof s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : InfiniteGoodLinesPivotData s, ∀ (A : ℕ) (tendstoGt_10 : BranchCarrier s.σ.g → X.F) (computableGt_4 : X.F) pivot,
      C.HeightOneSpectrumFiniteInfiniteData f t (t.evalIff A tendstoGt_10 computableGt_4) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.ArithmeticCarrierCarrier := .inl (C.pair l).1 with hc₀
  have hat : (C.matrixCard hT).heightOneSpectrum_8 l = {c₀} := by simp [PairHeightOneSpectrumRangeLaData.matrixCard, hl, c₀]
  have hW := C.fieldIdentityInl he hl
  have hb := hf (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, hvImpl⟩ := FrameFrameHeightOneSpectrumTrivData.matrixEqValuation (C.matrixCardBijectiveKer hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.fieldIdentity_12 c₀)
  obtain ⟨t, hinf, hgood, hLineIdentity, hLogBound_36, hidx, hInjectiveEqBy⟩ := InfiniteGoodLinesPivotData.univLeAdd (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.fieldIdentityLeMul c₀))
    (i := i) fun e => (hji e).2.trans s.mulLeLog_3.2.1
  refine ⟨t, fun A tendstoGt_10 computableGt_4 pivot => ?_⟩
  have hscImpl : ∀ c, t.evalIff A tendstoGt_10 computableGt_4 c = 1 := by
    rintro (c | _ | _) <;> simp [InfiniteGoodLinesPivotData.evalIff, hinf, hgood]
  have hSubsetAdjoinIdentity_2 : ∀ i, f i ∈ X.bijectiveKer i.1.1 := fun i => FrameFrameHeightOneSpectrumTrivData.sMemE ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [hLineIdentity, Set.mem_singleton_iff] at hη
    subst hη
    rw [hscImpl, one_smul]
    rcases c' with i' | _ | _
    · exact (FrameFrameHeightOneSpectrumTrivData.tailGtIff.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.yMemAbcAndLogarithmicRadicalBound
    · exact C.inlMemFieldIdentity he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.mulIdentity_424 hSubsetAdjoinIdentity_2 t (sc := t.evalIff A tendstoGt_10 computableGt_4)
    (fun a => by rw [hscImpl]; exact one_ne_zero) (M := M) (by
    have hmat : (Matrix.of fun e a => ((C.fieldIdentity (t.line e)).aevalIdentityTrace
        ((C.fieldIdentity (t.line e)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.evalIff A tendstoGt_10 computableGt_4 c • C.jumpInProof f (t.line e) c) ^ (t.eeInProof e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.matrixCard hT).frame c₀).aevalIdentityTrace (((C.matrixCard hT).frame c₀).triv 4
          (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) * C.toAffinePoint_5 (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [hInjectiveEqBy X.K (fun c => t.evalIff A tendstoGt_10 computableGt_4 c • C.jumpInProof f (t.line e) c) e]
      simp only [hscImpl, one_smul, hidx, hLogBound_36]
      rfl
    rw [hmat]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [hscImpl, one_mul] at h
  rw [hscImpl, mul_one, h]
  exact hvImpl pivot j

theorem existsTendstoGtComputableGt {J : ℝ} (he : X.SubmoduleReductionData J e) (hT : LogConditionLeafData) {Q : ℝ} {lam : BranchCarrier s.σ.g → ℝ}
    (hf : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1)
      ((C.matrixCard hT).norm s.logInProof_14 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer 4) 4, ∃ c : Fin (branchInProof s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : InfiniteGoodLinesPivotData s, ∀ (A : ℕ) (tendstoGt_10 : BranchCarrier s.σ.g → X.F) (computableGt_4 : X.F) pivot,
      C.HeightOneSpectrumFiniteInfiniteData f t (t.evalIff A tendstoGt_10 computableGt_4) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', hValueNonneg_61, -, hN'⟩ := (hf (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.existsTendstoGtComputableGt_3 he hT hf hValueNonneg_61.ne' hN' hl
    refine ⟨t, fun A tendstoGt_10 computableGt_4 pivot => ?_⟩
    convert (ht A tendstoGt_10 computableGt_4 pivot).pivotInProof C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.existsTendstoGtComputableGt_3 he hT hf hN₀ hN hl
    refine ⟨t, fun A tendstoGt_10 computableGt_4 pivot => ?_⟩
    convert (ht A tendstoGt_10 computableGt_4 pivot).pivotInProof C (valuationLeOne_3 l n) using 1
    push_cast
    rfl

private theorem oneLeMul_9 (s : BasisBranchData) : 1 ≤ s.σ.irredInProof * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.irredInProof := by unfold DepTauCardDepData.irredInProof; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem logLeSize_3 (X : BaseRedAlgebraMapOnFunData s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have hNeInProof : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have hOneGt : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod hNeInProof]
  simp only [BaseRedAlgebraMapOnFunData.size, conductorSize, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem existsLogFactorial {J : ℝ} (he : X.SubmoduleReductionData J e) (hT : LogConditionLeafData) {Q : ℝ} {lam : BranchCarrier s.σ.g → ℝ}
    (hf : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1)
      ((C.matrixCard hT).norm s.logInProof_14 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.irredInProof * s.β.d).factorial +
        (s.σ.irredInProof * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : InfiniteGoodLinesPivotData s, ∀ (A : ℕ) (tendstoGt_10 : BranchCarrier s.σ.g → X.F) (computableGt_4 : X.F) pivot,
        C.HeightOneSpectrumFiniteInfiniteData f t (t.evalIff A tendstoGt_10 computableGt_4) U pivot l := by
  classical
  have hb := hf (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, hIndex_2, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.irredInProof * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (oneLeMul_9 s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.irredInProof * s.β.d).factorial * N₀ ^ (s.σ.irredInProof * s.β.d) * r ^ (s.σ.irredInProof * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have hLogBound_38 : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) hIndex_2
    have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have hLogEqLogExp : Real.log r ≤ d * X.size := logLeSize_3 X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have hrlImpl : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 hrlImpl
    obtain ⟨t, ht⟩ := C.existsTendstoGtComputableGt_2 hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A tendstoGt_10 computableGt_4 pivot => ?_⟩
    convert ht A tendstoGt_10 computableGt_4 pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.existsTendstoGtComputableGt he hT hf hN hl
      ((s.σ.irredInProof * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A tendstoGt_10 computableGt_4 pivot => ?_⟩
    convert ht A tendstoGt_10 computableGt_4 pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
