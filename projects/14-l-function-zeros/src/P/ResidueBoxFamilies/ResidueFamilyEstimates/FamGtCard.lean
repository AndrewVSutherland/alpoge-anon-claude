module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MulBound
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUnivSqrt
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.BinEntropyNonnegBinEntropyStrictTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations RpowLeRpowOfExponentGeBinEntropyTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}


theorem distLeAdd_29 (hT : TendstoNhdsCondition sc) {Q : ℕ} [NeZero Q] (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q a) {B B' : MixedSampleSpace → ZMod Q} {Δ : Type} [Fintype Δ] {β : MixedSampleSpace → Δ}
    (κ : Δ → ℤ) (hB : IsUniformLocal B) (hB' : IsUniformLocal B') (hβ : Loc β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ))
    (hκ : ∀ o, lieLeNorm B o - lieLeNorm B' o = κ (β o)) : dist (J.Y B) (J.Y B') ≤ 4 * √(H β) + oneInProof sc 1 := by
  have he := sc.valuePos
  have he1 := sc.oneDivLeOneDivOfLeLe
  have inlInProof_57 := sc.valuePos_2
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hCardLeG := HinnerInvEqOneDivTheory.powBoundInProof_220 (sc := sc)
  have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hMulBound_29 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left coefficientNormMvPolynomial inlInProof_57.le) hCardLeG
  have hBijectiveKerEqSpanEq : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by nlinarith
  have hCardEqBy := HinnerInvEqOneDivTheory.mulBoundInProof_129 (sc := sc)
  have hErrBound := HinnerInvEqOneDivTheory.mulBoundInProof_42 hT
  have hTe : 1000 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have hH0 : 0 ≤ H β := valueNonneg_20 β
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 (sc.τ / 10) E (lieLeNorm B) →
      ZModCondition_2 (sc.τ / 10) E' (lieLeNorm B') →
      dist (w.coneImpl P sc.n a E) (w.coneImpl P sc.n a E') ≤ 4 * √(H β) + 4 * binEntropyBound (sc.τ / 5) sc.T := by
    intro P hP E E' hE hEImpl
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnPImpl : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.existsComputableEffectiveCase P hP).2) (Nat.cast_nonneg _)).trans sc.hLogLeT
    set f : Δ → ZMod ((P : ℕ) ^ sc.n) := fun c => ((κ c : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hf
    have hD : Loc fun o => E o - E' o :=
      (hE.valuationIdentity_2.1.evalEqZero hEImpl.valuationIdentity_2.1).comp fun x : ZMod ((P : ℕ) ^ sc.n) × ZMod ((P : ℕ) ^ sc.n) => x.1 - x.2
    have hpr : eventProbability (fun o => E o - E' o ≠ f (β o)) ≤ sc.τ / 5 := by
      refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E o ≠ submoduleInProof_2 _ (lieLeNorm B) o)
        (C := fun o => E' o ≠ submoduleInProof_2 _ (lieLeNorm B') o) ?_).trans ?_
      · intro o h1 h2 h3
        push_neg at h1 h2
        apply h3
        rw [h1, h2]
        simp only [submoduleInProof_2, hf]
        rw [← Int.cast_sub, hκ o]
      · linarith [hE.2, hEImpl.2]
    have hValueNeZero : 0 ≤ eventProbability (fun o => E o - E' o ≠ f (β o)) := ExportDependsOnTheory.valueNonneg_6 _
    have hNormLeX := binEntropyBound_5 hD hβ f
    have hb : Real.binEntropy (eventProbability fun o => E o - E' o ≠ f (β o)) ≤ Real.binEntropy (sc.τ / 5) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hValueNeZero, by linarith⟩ ⟨by positivity, by linarith⟩ hpr
    have hLogNonneg : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (eventProbability fun o => E o - E' o ≠ f (β o)) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤
        sc.τ / 5 * sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]; exact mul_le_mul hpr hnPImpl hLogNonneg (by positivity)
    have hPowEqBinEntropy : binEntropyBound (sc.τ / 5) sc.T ^ 2 = Real.binEntropy (sc.τ / 5) + sc.τ / 5 * sc.T := by
      unfold binEntropyBound
      have := Real.binEntropy_nonneg (p := sc.τ / 5) (by positivity) (by linarith)
      rw [Real.sq_sqrt (by positivity)]
    have hTotalDegreeEqBy : H (fun o => E o - E' o) ≤ H β + binEntropyBound (sc.τ / 5) sc.T ^ 2 := by rw [hPowEqBinEntropy]; linarith
    have rEqZero : 0 ≤ binEntropyBound (sc.τ / 5) sc.T := Real.sqrt_nonneg _
    have hsq : √(H fun o => E o - E' o) ≤ √(H β) + binEntropyBound (sc.τ / 5) sc.T := by
      calc √(H fun o => E o - E' o) ≤ √((√(H β) + binEntropyBound (sc.τ / 5) sc.T) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt hH0, Real.sqrt_nonneg (H β)]
        _ = √(H β) + binEntropyBound (sc.τ / 5) sc.T := Real.sqrt_sq (by positivity)
    have hm := distLeMul_53 (w := w) P J.of_applyInProof J.le_one hE.valuationIdentity_2 hEImpl.valuationIdentity_2
    linarith
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names B hB) (J.names B' hB')
  have hQ : sc.ω.EvalGtNcardCondition (sc.e + sc.e) fun P => dist (w.A.reduceFiltration P (J.Y B)) (w.A.reduceFiltration P (J.Y B')) ≤
      2 * sc.e + (4 * √(H β) + 4 * binEntropyBound (sc.τ / 5) sc.T) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_2 w hB P hP
    obtain ⟨E', hEImpl⟩ := J.existsSubmoduleZMod_2 w hB' P hP
    have d1 := hPQ.1 E (ZModCondition_2.mono hE (by linarith))
    have d2 := hPQ.2 E' (ZModCondition_2.mono hEImpl (by linarith))
    rw [dist_comm] at d2
    have := dist_triangle4 (w.A.reduceFiltration P (J.Y B)) (w.coneImpl P sc.n a E) (w.coneImpl P sc.n a E')
      (w.A.reduceFiltration P (J.Y B'))
    linarith [hcone P hP E E' hE hEImpl]
  have := w.distLeAdd_5 sc (J.approx B hB) (J.approx B' hB') (by linarith) hQ
  linarith

theorem powBoundInProof_1178 (hT : TendstoNhdsCondition sc) : 10 * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T := by
  have hPowEqLeTrans_2 : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hPowEqLeTrans_2
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hTuImpl : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hCoeffIdentity_3 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [hTuImpl] at hPowEqLeTrans_2
    exact (not_le.2 hlt) hPowEqLeTrans_2
  have hu3 : u ^ 3 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 10 * u ≤ u ^ 2 := by nlinarith
  have h2 : 100 * u ≤ u ^ 3 := by nlinarith
  rw [hTuImpl]
  calc 10 * (2 * u) ≤ 100 * u := by linarith
    _ ≤ u ^ 3 := h2
    _ ≤ u ^ 1000 := hu3

set_option maxHeartbeats 800000 in
theorem famGtCard (hT : TendstoNhdsCondition sc) {σ : Type} [Fintype σ] [DecidableEq σ]
    (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α))
    {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    distLeAdd (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) S 8 (oneInProof sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have hk0Impl : 0 ≤ toFunToLex τ S := Real.sqrt_nonneg _
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hUnfoldIdentity_2 : 0 ≤ oneInProof sc 1 := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  show dist (boxSum Finset.univ fun α => (J α).Y fun o => X o α)
    (boxSum Finset.univ fun α => (J α).Y fun o => X' o α) ≤ oneInProof sc 1 * √(Fintype.card σ) + 8 * toFunToLex τ S
  rcases isEmpty_or_nonempty σ with valuationCondition_93 | hOrderOfIdentity
  · have hfunImpl : (fun α => (J α).Y fun o => X o α) = fun α => (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [hfunImpl, dist_self]; positivity
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← hXIdentity_2] at hσ ⊢
  have hNpos : 0 < N := hXIdentity_2 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have he0 : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hG : 100 ≤ sc.G := hTBound_2.trans sc.maxBound
  have h10Impl : 10 * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T := powBoundInProof_1178 hT
  have hScEqRpowNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have cardInProof_125 : (N : ℝ) ≤ sc.T := by linarith
  have hMulBound_25 : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.maxBound]
  have hCoreEqBy := sc.valuePos_2
  have hCardLeG := HinnerInvEqOneDivTheory.powBoundInProof_220 (sc := sc)
  have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hMulBound_29 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left coefficientNormMvPolynomial hCoreEqBy.le) hCardLeG
  have hBijectiveKerEqSpanEq : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have tendstoAtTop_25 : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) hCoreEqBy.le
    linarith
  have hMulBoundIdentity := HinnerInvEqOneDivTheory.mulBoundInProof_42 hT
  have hLogEqBy_7 : oneInProof sc 1 ≤ 1 := by
    unfold oneInProof; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hMulEqMulLeMulOfNonnegRight_8 : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right cardInProof_125 he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := fun α => volumeIco (X := fun α o => X o α) hX α
  have hHXIdentity_2 : ∀ α, IsUniformLocal fun o => X' o α := fun α => volumeIco (X := fun α o => X' o α) hX' α
  have hΛ := logBound_53 hG he0 he1 hN1 hMulBound_25 sc.hPowBound
  obtain ⟨hA, hC⟩ := w.spanGtDist Finset.univ (N := N) (hXIdentity_2 ▸ le_rfl) hNpos
    (fun α => (J α).Y fun o => X o α) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hHyx_2 α))
    (fun α _ => (J α).approx _ (hHyx_2 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.spanGtDist Finset.univ (N := N) (hXIdentity_2 ▸ le_rfl) hNpos
    (fun α => (J α).Y fun o => X' o α) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hHXIdentity_2 α))
    (fun α _ => (J α).approx _ (hHXIdentity_2 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  simp only [one_smul] at hA hC hA' hC'
  have hM := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (hHyx_2 α)
  have hM' := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (hHXIdentity_2 α)
  obtain ⟨β, hAddIdentity_9⟩ : ∃ β : MixedSampleSpace → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [hAddIdentity_9]
    exact (hX.1.evalEqZero hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have hMulEqBy_47 : √(H β) ≤ 2 * toFunToLex τ S := by
    rw [hAddIdentity_9]; exact mulBoundInProof_102 hX.1 hX'.1 inlInProof_57 hτ1 hpr hS
  have parInProof_21 : sc.ω.EvalGtNcardCondition (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y fun o => X o α))
        (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * toFunToLex τ S + 2 * sc.e) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM hC)
      (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hq0Impl : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hSumMemRange : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [hSumMemRange α, hq0Impl α]
      exact_mod_cast h'
    have hCardEqBy_12 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (hq0Impl α)]; push_cast; nlinarith [hSumMemRange α]
    obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := zModLePow_2 (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', hInfinitePlaceIdentity, hSubmoduleBound_2⟩ := zModLePow_2 (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have hPeriodicIdentity : ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 _ (lieLeNorm fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (hValuePos_60 α).trans (hCardEqBy_12 α)
    have hSubmoduleIdentity_42 : ∀ α, eventProbability (fun o => E' α o ≠ submoduleInProof_2 _ (lieLeNorm fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (hSubmoduleBound_2 α).trans (hCardEqBy_12 α)
    have h3 : dist (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y fun o => X o α))
        (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (w.A.reduceFiltration P ((J α).Y fun o => X o α)) (w.coneImpl P sc.n (a α) (E α)) :=
            distBound_7 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ =>
            hn α (Finset.mem_univ α) (E α) ⟨volumeIco squarefreeInProof_10 α, (hPeriodicIdentity α).trans (by linarith)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hXIdentity_2]
    have h3Impl : dist (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y fun o => X' o α))
        (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (w.A.reduceFiltration P ((J α).Y fun o => X' o α)) (w.coneImpl P sc.n (a α) (E' α)) :=
            distBound_7 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ =>
            hn' α (Finset.mem_univ α) (E' α) ⟨volumeIco hInfinitePlaceIdentity α, (hSubmoduleIdentity_42 α).trans (by linarith)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hXIdentity_2]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hagreeImpl : ∀ o, (∀ α, E α o = submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm fun o => X o α) o) →
        (∀ α, E' α o = submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, hAddIdentity_9, hf]
      split_ifs with h
      · simp [submoduleInProof_2, lieLeNorm, h]
      · simp [submoduleInProof_2, lieLeNorm]
    have hπ : eventProbability (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ eventProbability fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm fun o => X o α) o ∨ E' α o ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm fun o => X' o α) o :=
            AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => by
              by_contra hcon
              push_neg at hcon
              exact ho (hagreeImpl o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), eventProbability fun o =>
              E α o ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm fun o => X o α) o ∨ E' α o ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm fun o => X' o α) o :=
            ZeroFreeHalfPlane.sumBound_3 _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (hPeriodicIdentity α) (hSubmoduleIdentity_42 α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hXIdentity_2]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (squarefreeInProof_10.1.evalEqZero hInfinitePlaceIdentity.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have hNormLeX := binEntropyBound_5 hD hβ f
    have hValueNeZero := ExportDependsOnTheory.valueNonneg_6 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnPImpl : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.existsComputableEffectiveCase P hP).2) (Nat.cast_nonneg _)).trans sc.hLogLeT
    have hLogNonneg : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, hXIdentity_2]
    have hNormEqPadicAlgCl : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right cardInProof_125 hCoreEqBy.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have hSpanEqBy : (eventProbability fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left hnPImpl (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul cardInProof_125 cardInProof_125 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have finsuppSingle_53 := HinnerInvEqOneDivTheory.binEntropyLePow_2 (sc := sc) hValueNeZero (hπ.trans hNormEqPadicAlgCl) hSpanEqBy
    have hH0 : 0 ≤ H β := valueNonneg_20 β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * toFunToLex τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt hH0, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * toFunToLex τ S + 2 * sc.e := by linarith
    have hmodImpl := distLeMul_31 (w := w) P naturalInProof_35 (fun α => (J α).of_applyInProof) (fun α => (J α).le_one) squarefreeInProof_10 hInfinitePlaceIdentity
    rw [dist_comm] at h3Impl hc'
    have t1 := dist_triangle4 (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y fun o => X o α))
      (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y fun o => X o α))
      (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α))
      (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y fun o => X o α))
      (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E' α))
      (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y fun o => X' o α))
      (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hXIdentity_2]
  have hBLtP := HinnerInvEqOneDivTheory.logBound_130 hG he0 he1 hN1 hMulBound_25 sc.hPowBound
  have hValuationIdentity := logBound_102 hG he0 he1 hN1 hMulBound_25 sc.hPowBound hBLtP
  have frameInProof_2 : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.distLeSqrt hA hA' (by positivity : (0 : ℝ) < sc.e / 64) frameInProof_2 frameInProof_2 hK sc.ω parInProof_21
    (by rw [hsum]; linarith)
  have hSqrt_2 : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hSqrt_2] at key
  have hByIdentity_140 : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have hMulEqLeMulOfOneLeRight_5 : oneInProof sc 1 ≤ oneInProof sc 1 * √(N : ℝ) := le_mul_of_one_le_right hUnfoldIdentity_2 hByIdentity_140
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith

end ArtinLSeries.ResidueFamilyEstimates.BinEntropyNonnegBinEntropyStrictTheory
