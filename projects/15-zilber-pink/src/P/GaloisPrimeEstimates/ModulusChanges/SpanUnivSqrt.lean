module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ModulusChanges.DistEqCone
public import P.BoxTileEstimates.RationalApproximation.LogBound
public import P.GaloisPrimeEstimates.ModulusChanges.PowBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

set_option maxHeartbeats 800000 in
theorem spanUnivSqrt {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (unitInProof_2 : w.SrcCompatAevalIffTgtData sc.ω S sc.n s β q B e') (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, MeasurableCondition sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ rankLeMinpoly S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (heImpl : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) (hc : w.algebraMapInProof ≤ sc.T)
    (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : IsUniformLocal (fun o α => X α o)) :
    w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have hNpos : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have he0 : 0 < sc.e := sc.valuePos
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 := hEBound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hEBound (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.maxBound
  have hMulBound_25 : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.maxBound
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.hPowBound_2
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have rangeConst : w.algebraMapInProof ≤ sc.G := hc.trans sc.maxBound
  have hDLeCard : (Fintype.card w.D : ℝ) ≤ sc.G := hdc.trans rangeConst
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  have hHyx_2 : ∀ α, IsUniformLocal (X α) := fun α => (iffCardSubmoduleIndep.mp hX).1 α
  have hIn : w.subalgebraInProof sc.ω := (J (Classical.arbitrary σ)).subalgebraInProof_10
  obtain ⟨y, f, hy, rEqZero, hfm, hfy⟩ := unitInProof_2 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (rEqZero P)) hfm
  set I : ℝ := N * sc.G + w.algebraMapInProof * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) with hIdef
  have hI : sc.e * I ≤ sc.G ^ 7 := AbsLeSqrtNegAbsLeTheory.exceptionalLeLogHeight hG he0 he1 hN1 hMulBound_25 hc0 rangeConst
  have hI0 : 0 ≤ I := by
    have hq : 1 ≤ 2 * (N * (sc.G + 2)) / sc.e := by
      rw [le_div_iff₀ he0]; nlinarith
    have := Real.log_nonneg hq
    positivity
  obtain ⟨hSpanUnivIdentity, hcomm⟩ := w.spanGtDist Finset.univ (N := N) le_rfl hNpos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => ((J α).topInProof_2 _ (hHyx_2 α)).eNNRealLeBall) (fun α _ => (J α).approx _ (hHyx_2 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (AbsLeSqrtNegAbsLeTheory.powBoundInProof_217 hG he0 he1 hN1 hMulBound_25 sc.hPowBound (by linarith) hDLeCard hI0 hI)
  simp only [one_smul] at hSpanUnivIdentity hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hz1Impl : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.naturalInProof P₀ hP₀
    have differentiableOnEqExp : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := TotalDegreeRegularCondition.unfoldLeDivIffLe sc.ω rEqZero (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (hHyx_2 α))
  have parInProof_21 : sc.ω.EvalGtNcardCondition (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.polynomialIdentity P y) (w.polynomialIdentity P (w.spanUniv_2 J X)) ≤ η := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, hCardEqStep⟩, hcP⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hIn (Finset.mem_coe.mpr hP)
    have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hY0Impl : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) hPY
    have hSumMemRange : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      have h2 := (J α).hat
      have h3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (pow_nonneg hY0Impl _) hd1Impl
      linarith
    have hq0Impl : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := hSumMemRange α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [hq0Impl α, sc.valuePos_2]
      exact_mod_cast h'
    obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := zModLePow_2 w (β := β) hX hSp (n := sc.n) hm
    have hPeriodicIdentity : ∀ α, eventProbability (fun o => E α o ≠ w.fractionRingAlgebraMap P sc.n (lieLeNorm (w.linearIndependentMemSubmodule β) (X α o))) ≤ sc.τ := fun α => by
      refine (hValuePos_60 α).trans ?_
      rw [div_le_iff₀ (hq0Impl α)]
      push_cast
      nlinarith [hSumMemRange α, sc.valuePos_2, hq0Impl α]
    have hZModIdentity_10 : w.SubmoduleCondition_2 P sc.n (rankLeMinpoly S) E (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) :=
      ⟨squarefreeInProof_10, fun α => (hPeriodicIdentity α).trans hτ⟩
    have hIs : ∀ α, w.DigitsCondition P sc.n sc.τ (E α) (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) :=
      fun α => ⟨(iffCardSubmoduleIndep.mp squarefreeInProof_10).1 α, hPeriodicIdentity α⟩
    have h1 : dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P sc.n (s P) E) ≤ f P := hfy P hP E hZModIdentity_10
    have h2 : dist (w.derivationInProof.lNeCard P sc.n (s P) E) (w.derivationInProof.lNeCard P sc.n a E) ≤ r₁ := by
      have hsq := w.distEqCone_2 naturalInProof_35 (hst P hP) (fun α => (J α).of_applyInProof) squarefreeInProof_10
      have hdist : dist (w.derivationInProof.lNeCard P sc.n (s P) E) (w.derivationInProof.lNeCard P sc.n a E) =
          Real.sqrt (∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.coneLeLog_2 _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.derivationInProof.lNeCard P sc.n a E) (boxSum Finset.univ fun α => w.polynomialIdentity P ((J α).Y (X α))) ≤
        N * sc.e := by
      calc dist (w.derivationInProof.lNeCard P sc.n a E) (boxSum Finset.univ fun α => w.polynomialIdentity P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.derivationInProof.coneImpl P sc.n (a α) (E α)) (w.polynomialIdentity P ((J α).Y (X α))) :=
            distBound_7 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            exact (dist_comm _ _).trans_le (hCardEqStep α (Finset.mem_univ α) (E α) (hIs α))
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (boxSum Finset.univ fun α => w.polynomialIdentity P ((J α).Y (X α))) (w.polynomialIdentity P (w.spanUniv_2 J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact hcP
    have h2' : @dist ((w.A.res P).M.F) _ (w.derivationInProof.lNeCard P sc.n (s P) E) (w.derivationInProof.lNeCard P sc.n a E) ≤ r₁ := h2
    have h3Impl : @dist ((w.A.res P).M.F) _ (w.derivationInProof.lNeCard P sc.n a E)
        (boxSum Finset.univ fun α => w.polynomialIdentity P ((J α).Y (X α))) ≤ N * sc.e := h3
    have htriImpl := dist_triangle4 (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P sc.n (s P) E) (w.derivationInProof.lNeCard P sc.n a E)
      (boxSum Finset.univ fun α => w.polynomialIdentity P ((J α).Y (X α)))
    have hDistTriangleIdentity_3 := dist_triangle (w.polynomialIdentity P y) (boxSum Finset.univ fun α => w.polynomialIdentity P ((J α).Y (X α)))
      (w.polynomialIdentity P (w.spanUniv_2 J X))
    rw [hη]
    linarith
  have hSumEqSumConst : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hExpBound_9 : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hValuationIdentity := AbsLeSqrtNegAbsLeTheory.powBoundInProof_421 hG he0 he1 hN1 hMulBound_25 sc.hPowBound hB (by linarith) hDLeCard hc0 rangeConst hI0 hI
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (Fintype.card w.D : ℝ) * (B + I + w.algebraMapInProof * (2 * (N * (sc.G + 2)) + 1) *
        (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [hSumEqSumConst]; linarith
  have hx : w.IsHomogeneousSubalgebraCondition y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have frameInProof_2 : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by
    have h : sc.G + 2 ≤ N * (sc.G + 2) := le_mul_of_one_le_left (by linarith) hN1
    linarith only [hR, h, he1, he0, hG]
  have hPowIdentity_53 : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.distLeSqrt hx hSpanUnivIdentity (by positivity) frameInProof_2 hPowIdentity_53 hK sc.ω hIn parInProof_21 hε
  have hSqrt_2 : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hSqrt_2] at key
  have hLeMinIdentity_2 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.spanUniv_2 J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.spanUniv_2 J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have hMulEqLeMulOfOneLeLeft_5 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        addLeSqrt hLeMinIdentity_2 (min_le_left _ _) (min_le_right _ _) hN1 hz1Impl he0 he1 hNe he'0 heImpl

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
