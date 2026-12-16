module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.ResidueConePoints.TransvectionCones.ZModLeMul
public import P.RationalPointApproximation.RationalPointSteps.ToExtExt
public import P.GaloisPrimeEstimates.PrimeDigitElements.DistLeMul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monoInProof_29 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e e' δ δ' : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (he : e ≤ e') (hδ : δ ≤ δ') : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e' δ' := by
  obtain ⟨g, hg0, hgeImpl, hm⟩ := h
  exact ⟨g, hg0, hgeImpl.trans he, TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm hδ fun P _ hP => hP.trans (by linarith)⟩

open Classical in
theorem enter {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n N k M r : ℕ}
    (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hOneBound_55 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (asIdealInProof_4 : ∀ P ∈ ω.S, r < (P : ℕ)) {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] (hValueNonneg_42 : q₃ = q₂ * m) (hbig : ContainsSpecialLinearImpl ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hq₂ : w.MatrixPosCardBitsData ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂)
    (finiteIndexInProof_34 : MatrixPosCardBitsData ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₃)
    (hK : MeasurableConditionCardCondition ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1)
    {B₁ e₁ : ℝ} (hB : B₁ ≤ G) (he : e₁ ≤ 1)
    (hQ : w.derivationInProof.SrcCompatAevalIffTgtData ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1) (fun _ => q₃) B₁ e₁)
    (v : ℤ) (hvImpl : 1 ≤ v ∧ v ≤ 3) :
    CondSuccCondition w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • artinLSeries (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
      (S ^ 5) (B₁ + S ^ 31) (e₁ + 1 / S) (S⁻¹ ^ 11) := by
  intro Z hZImpl
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  haveI : NeZero m := ⟨fun h0 => by
    have h4 : (0 : ℝ) < 4 ^ r * S ^ 30 := by positivity
    rw [h0] at hm
    push_cast at hm
    linarith⟩
  obtain ⟨U₀, hU₀, hI⟩ := isRatLeSqrt ((Fin N × Fin k × Fin M) × Fin (r + 1) → expIdentity w.D m) hZImpl.1
  have hZU : IsUniformLocal (pairVariables (fun o ν => Z ν o) fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => U₀ o ν) := by
    have hZ' : IsUniformLocal (fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => Z ν o) :=
      ⟨hZImpl.1, fun c => (hZImpl.2 c).trans (by congr!)⟩
    have h2 := ExportDependsOnTheory.submoduleIndep (ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hU₀ hZ' hI) (Equiv.prodComm _ _)
    exact ⟨h2.1, fun c => (h2.2 c).trans (by congr!)⟩
  obtain ⟨evalFinrankIdentity, topInProof_63, hoff⟩ := hU₀.rangeIdentity hI
  have realInProof_91 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0]
  have hLamBound_3 : ∀ P ∈ ω.S, ∀ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) μ,
      (c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1) 0 μ ≤ S.toNNReal := fun P hP ν μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]
    exact (hK.1 P hP).2 ν 0 μ
  have hX := BijectiveChooseEqZeroOfLtTheory.submoduleZModGt_15 w hValueNonneg_42 v Z (fun ν o => U₀ o ν) hZU
  obtain ⟨y, hy, aevalInProof_80⟩ := zModGtDerivation hreg.2.1 (hQ _ hX)
  have hat : ∀ P, P ∈ ω.S → ∃ E' : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      ZeroFreeHalfPlane.SubmoduleCondition_2 (rankLeMinpoly S) E' (fun ν => ArithmeticProofFramework.ResidueGeometry.lieLeNorm (BijectiveChooseEqZeroOfLtTheory.submoduleZMod_71 w q₂ m q₃ v Z (fun ν o => U₀ o ν) ν)) ∧
      ∀ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
        w.ScCondition P n (rankLeMinpoly S) E (fun ν => w.submoduleInProof_5 1 (Z ν)) →
        dist (ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) evalFinrankIdentity S.toNNReal
            (w.derivationInProof.lNeCard P n (fun ν => c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1) E'))
          (resInProof_7 w P n (fun β i => c₀ • artinLSeries (n := k) f h η r β i)
            (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := fun P hP =>
    BijectiveChooseEqZeroOfLtTheory.zModLeMul_3 hreg (fun β i => c₀ • artinLSeries (n := k) f h η r β i) hK hcard hValueNonneg_42 hbig hm finiteIndexInProof_34 v hvImpl Z
      (fun ν o => U₀ o ν) hZU evalFinrankIdentity topInProof_63 hoff S.toNNReal realInProof_91 hLamBound_3 hP
  choose! E' hZModConditionEqBy submoduleZMod_142 using hat
  have hc := aevalInProof_80 E' hZModConditionEqBy
  have hBtop : radius (evalFinrankIdentity.top w.W) ^ 2 ≤ S ^ 2 := by
    rw [topInProof_63.top, radius_sq_entropyFiltration_eq_entropy topInProof_63.detLog]
    refine (ZeroFreeHalfPlane.logBound_3 topInProof_63.detLog).trans ?_
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hd : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D ≤ S := by
      rw [← ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.cardIdentity_22 w]
      simpa [Fintype.card_prod, Nat.cast_mul] using hcard
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hLogNonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
    rcases isEmpty_or_nonempty ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) with hE | hN
    · have hc0 := Fintype.card_eq_zero (α := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D)
      have h0 : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D = 0 := by
        simp only [Fintype.card_prod] at hc0 ⊢
        have hCoeffEqPosOfNeZero : ((Fintype.card (Fin N) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D) : ℕ) : ℝ) = 0 := by exact_mod_cast hc0
        push_cast at hCoeffEqPosOfNeZero ⊢
        linarith [hCoeffEqPosOfNeZero, show ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D)) = (Fintype.card (Fin N) : ℝ) *
            (Fintype.card (Fin k) * Fintype.card (Fin M) * Fintype.card (Fin (r + 1))) * Fintype.card w.D by ring]
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S ^ 2 := by rw [h0, zero_mul]; positivity
    · obtain ⟨α⟩ := hN
      have hq := (finiteIndexInProof_34 α).1
      have hmqImpl : (m : ℝ) ≤ q₃ := by
        rw [hValueNonneg_42]
        push_cast
        have : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
        nlinarith
      have differentiableOnEqExp : Real.log m ≤ S := (Real.log_le_log (by linarith) hmqImpl).trans hq
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S * S := mul_le_mul hd differentiableOnEqExp hLogNonneg hS0
        _ = S ^ 2 := by ring
  have pointsInProof_16 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨y', hy', hc'⟩ := PrimeAlgebraicNumbersPadicAlgClMul.toExtLeMatrix hreg hy pointsInProof_16 hB hc evalFinrankIdentity hBtop realInProof_91
  refine ⟨y', ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩, fun E hE => ?_⟩
  · have ltTransPolynomialIdentityLt : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hPowEqPowLePowRight_2 : 2 * S ^ 4 ≤ S ^ 5 := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 4]
    linarith
  · have hPowEqPowLePowRight_63 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have algebraMapInProof_147 := PrimeAlgebraicNumbersPadicAlgClMul.move hc' (η := 1 / (2 * S)) (by positivity) fun P hP => submoduleZMod_142 P hP (E P) (hE P hP)
    refine monoInProof_29 algebraMapInProof_147 ?_ ?_
    · have : 1 / (2 * S) ≤ 1 / S := by gcongr; linarith
      linarith
    · have hi0Impl : (0 : ℝ) ≤ S⁻¹ := inv_nonneg.mpr hS0
      have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := pow_le_pow_of_le_one hi0Impl hi1 (show 11 ≤ 12 by norm_num)
      linarith

end ArtinLSeries.GaloisConjugateShifts
