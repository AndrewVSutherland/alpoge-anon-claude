module
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MulBound
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUnivSqrt
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.RpowNonnegRpowSubOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.ResidueFamilyEstimates.RpowLeRpowOfExponentGeBinEntropyTheory in
set_option maxHeartbeats 800000 in
private theorem famGt_14 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (logInProof_177 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α))
    (c : σ → ℝ≥0) (algebraMapInProof_149 : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    distLeAdd (FamImpl.productSubmodules fun α => FamImpl.smul (c α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) S 8 (ResidueFamilyEstimates.oneInProof sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have hk0Impl : 0 ≤ toFunToLex τ S := Real.sqrt_nonneg _
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hUnfoldIdentity_2 : 0 ≤ oneInProof sc 1 := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  show dist (boxSum Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (boxSum Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ oneInProof sc 1 * √(Fintype.card σ) + 8 * toFunToLex τ S
  rcases isEmpty_or_nonempty σ with valuationCondition_93 | hOrderOfIdentity
  · have hfunImpl : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [hfunImpl, dist_self]; positivity
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← hXIdentity_2] at hσ ⊢
  have hNpos : 0 < N := hXIdentity_2 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have he0 : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hG : 100 ≤ sc.G := hTBound_2.trans sc.maxBound
  have h10Impl := HinnerInvEqOneDivTheory.powBoundInProof_133 hT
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
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hHyx_2 α))
    (fun α _ => (J α).approx _ (hHyx_2 α)) (fun α _ => algebraMapInProof_149 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.spanGtDist Finset.univ (N := N) (hXIdentity_2 ▸ le_rfl) hNpos
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hHXIdentity_2 α))
    (fun α _ => (J α).approx _ (hHXIdentity_2 α)) (fun α _ => algebraMapInProof_149 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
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
      fun P => dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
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
    have h3 : dist (boxSum Finset.univ fun α => c α • w.A.reduceFiltration P ((J α).Y fun o => X o α))
        (boxSum Finset.univ fun α => c α • w.coneImpl P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.reduceFiltration P ((J α).Y fun o => X o α)) (c α • w.coneImpl P sc.n (a α) (E α)) :=
            distBound_7 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [RadialMetricAction.distIdentity]
            exact (mul_le_of_le_one_left dist_nonneg (algebraMapInProof_149 α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨volumeIco squarefreeInProof_10 α, (hPeriodicIdentity α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hXIdentity_2]
    have h3Impl : dist (boxSum Finset.univ fun α => c α • w.A.reduceFiltration P ((J α).Y fun o => X' o α))
        (boxSum Finset.univ fun α => c α • w.coneImpl P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.reduceFiltration P ((J α).Y fun o => X' o α)) (c α • w.coneImpl P sc.n (a α) (E' α)) :=
            distBound_7 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [RadialMetricAction.distIdentity]
            exact (mul_le_of_le_one_left dist_nonneg (algebraMapInProof_149 α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨volumeIco hInfinitePlaceIdentity α, (hSubmoduleIdentity_42 α).trans (by linarith)⟩)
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
              push Not at hcon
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
    have hcone : ∀ F : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), (IsUniformLocal fun o α => F α o) →
        (boxSum Finset.univ fun α => c α • w.coneImpl P sc.n (a α) (F α)) =
          boxSum Finset.univ fun α => w.coneImpl P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.coneIdentity_14 P (J α).of_applyInProof (c α) (volumeIco (X := F) hF α)).symm
    have hmodImpl := distLeMul_31 (w := w) P naturalInProof_35 (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).of_applyInProof.smul (c α)) (fun α m μ => mul_le_one' (algebraMapInProof_149 α) ((J α).le_one m μ)) squarefreeInProof_10 hInfinitePlaceIdentity
    rw [← hcone E squarefreeInProof_10, ← hcone E' hInfinitePlaceIdentity] at hmodImpl
    rw [dist_comm] at h3Impl hc'
    have t1 := dist_triangle4 (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (boxSum Finset.univ fun α => c α • w.A.reduceFiltration P ((J α).Y fun o => X o α))
      (boxSum Finset.univ fun α => c α • w.coneImpl P sc.n (a α) (E α))
      (boxSum Finset.univ fun α => c α • w.coneImpl P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (boxSum Finset.univ fun α => c α • w.coneImpl P sc.n (a α) (E' α))
      (boxSum Finset.univ fun α => c α • w.A.reduceFiltration P ((J α).Y fun o => X' o α))
      (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y fun o => X' o α))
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


theorem matrixFamZMod {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    distLeAdd (ShiftedCoefficientFamilies.famZMod ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * ResidueFamilyEstimates.oneInProof sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have hCLeSetoidSmul : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (hCLeSetoidSmul α) bot_le
  have hcKImpl : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := hCLeSetoidSmul α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := FamilyOperations.smulInProof K (famGt_14 hT hσ hLogLePow_11 J c hc1 hS)
  have hY : ∀ Z, (ShiftedCoefficientFamilies.famZMod ρ₀ J).Y Z =
      ((FamImpl.productSubmodules fun α => FamImpl.smul (c α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).smul K).Y Z := by
    intro Z
    show (boxSum Finset.univ fun α => _) = K • boxSum Finset.univ fun α => c α • _
    rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]
    congr 1; funext α
    rw [smul_smul, hcKImpl]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end ArtinLSeries.FullImpl.RpowNonnegRpowSubOneTheory
