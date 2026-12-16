module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.BoxTileEstimates.ShearedBoxEstimates.SpanIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.LogLePow
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.LeDivSelfInvLeCommTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
open ArtinLSeries.BoxTileEstimates.TsubTsubLeInrApplyTheory

open Classical in
theorem boxGtPow (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : MixedSampleSpace → Box Q, IsUniformLocal B →
      w.IsHomogeneousSubalgebraCondition ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.EvalGtNcardCondition (sc.T ^ c₁)⁻¹ fun P => ∀ (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => B o α) →
          dist (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y B))
            ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
              (fun π => spanRange (w.sys P naturalInProof_35) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                spanRange (w.sys P naturalInProof_35) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.valuePos
  have hEBound : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have hMaxEqPowLePowRight : (0 : ℝ) < sc.T ^ c := by positivity
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hR.2.2.2.1
  have logInProof_149 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hPowEqLeTrans_51 : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ hT0Impl.le logInProof_149 c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨inlInr_2, hInlInrCard⟩ : ∃ inlInr_2 : ℕ, inlInr_2 = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hInlInrEqCard : (inlInr_2 : ℝ) = Fintype.card σ + 1 := by rw [hInlInrCard]; push_cast; ring
  have hSwapApplyDef : (1 : ℝ) ≤ inlInr_2 := by rw [hInlInrEqCard]; linarith
  have hInlInrIdentity_5 : (inlInr_2 : ℝ) ≤ 2 * sc.T := by rw [hInlInrEqCard]; linarith
  have hPolynomialEqZero_2 : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hPowEqLeTrans_51
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := addLeLog_14 c₁ hT hPolynomialEqZero_2 hSwapApplyDef hInlInrIdentity_5
  have hPowIdentity_70 : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    hEBound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hValueNonneg_51 : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have hOneBound_35 : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hG1Impl : 1 ≤ sc.G := by linarith [sc.maxBound]
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; exact coefficientNormInProof)
  have logSc : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := toNNRealSubmodule.trans ((pow_le_pow_left₀ (by linarith) logSc 20).trans sc.hPowBound)
  have hsum := w.spanGtDist Finset.univ (N := inlInr_2) (by rw [Finset.card_univ, hInlInrCard]; omega)
    (by rw [hInlInrCard]; omega)
    (fun α => (J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (inlInr_2 : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (submoduleConditionGt_5 e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (submoduleConditionGt_5 e u hB α)
      exact ⟨y, hy, hd.trans hPowIdentity_70⟩)
    (fun _ _ => le_rfl) hG1Impl (by linarith) hValueNonneg_51 hOneBound_35 hValueNonneg_51 rfl hΛ
  simp only [one_smul] at hsum
  have hY : (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y B =
      boxSum Finset.univ fun α => (J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hsum.1 n1 n2Impl ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [hMdefImpl]; exact le_self_pow₀ coefficientNormInProof (by omega)
  have hM0Impl : 0 < M := by linarith
  have hMc : M ^ 4 ≤ sc.T ^ c := by
    rw [hMdefImpl, ← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hOneLeMul_6 : sc.e ≤ (M ^ 4)⁻¹ := hEBound.trans (inv_anti₀ (by positivity) hMc)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ hT0Impl (by norm_num)]; norm_num; linarith
  have hLogLePow_14 : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hT0Impl hM1
  have varsX_2 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ hM0Impl (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', matrixInProof_983⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have hLe_54 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]; linarith [sc.addLeLog, (div_le_one hT0Impl).mpr (show (1:ℝ) ≤ sc.T from coefficientNormInProof)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.hPowBound_2]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (hMc.trans (pow_le_pow_left₀ hT0Impl.le logInProof_149 c))
  have isSymmInProof_33 : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [matrixInProof_983]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.valuePos_2, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [matrixInProof_983]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have hPY : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.existsComputableEffectiveCase P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [hPY P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.existsComputableEffectiveCase P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.hLogLeT
  have hW : ∀ α, ∃ J' : w.NeZeroSubmoduleZModDigitsData sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * toFunToLex (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w (J α).toNeZeroSubmoduleZModDigitsData (J α).of_applyInProof (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose realInProof_100 hValuePos_35 using hW
  obtain ⟨κ, hLogIdentity_6⟩ : ∃ κ : ℝ, κ = sc.e + 4 * toFunToLex (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨SubgroupSubgroupOfCarrier, hNatDegreeEqLeAntisymm⟩ : ∃ SubgroupSubgroupOfCarrier : σ → Nat.Primes → Prop, SubgroupSubgroupOfCarrier = fun (α : σ) (P : Nat.Primes) => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      ZModCondition_2 τ' E (lieLeNorm fun o => e.mvPolynomialDvdAeval u (B o) α) →
        dist (w.A.reduceFiltration P ((J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α)) (w.coneImpl P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have hMatrixBound_9 : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.EvalGtNcardCondition sc.e (SubgroupSubgroupOfCarrier α) := by
    intro α _
    have h := (realInProof_100 α).names _ (submoduleConditionGt_5 e u hB α)
    rw [hValuePos_35 α] at h
    rw [hNatDegreeEqLeAntisymm, hLogIdentity_6]
    exact h
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e) SubgroupSubgroupOfCarrier hMatrixBound_9) hsum.2
  have hSmoothHypersurfacesEqIdx : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := hEBound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le hT0Impl.le
    have h3 := logLePow_12 c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl (le_trans le_rfl hSmoothHypersurfacesEqIdx) ?_
  rintro P - ⟨hnm, hcmImpl⟩ naturalInProof_35 _ E hE
  have hMatrixBound : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.tilesInProof π
    rwa [mul_one] at this
  obtain ⟨hSupportSupLeMul, hValuePos_60⟩ := zModGtElim (m := (P : ℕ) ^ sc.n) e hK sc.valuePos_2.le hu hMatrixBound hB hE
  obtain ⟨E', hEImpl⟩ : ∃ E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.mvPolynomialDvdAeval (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have hZModConditionEqMono : IsUniformLocal fun o α => E' α o := by rw [hEImpl]; exact hSupportSupLeMul
  have hd1Impl : ∀ α, dist (w.A.reduceFiltration P ((J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α))
      (w.coneImpl P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [hNatDegreeEqLeAntisymm] at h
    refine h (E' α) ⟨artinLSeriesGt hZModConditionEqMono α, ?_⟩
    rw [hEImpl]
    exact (hValuePos_60 α).trans isSymmInProof_33
  have hc : ∀ α, w.coneImpl P sc.n (st α) (E' α) =
      (w.core P).evalEqZero_2 (spanRange (w.sys P naturalInProof_35) sc.n (st α) (E' α)) := by
    intro α
    simp [PairMemDomUpperData.coneImpl, naturalInProof_35]
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := (w.sys P naturalInProof_35).matrixEqZero_5 hZModConditionEqMono
  have hSpanRangeIdentity_10 : ∀ α, spanRange (w.sys P naturalInProof_35) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.coneSpanRange _ (J α).of_applyInProof)
  have hupImpl : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [hEImpl]
    funext ω
    exact zMod_185 e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [hEImpl]
    funext ω
    exact e.boxSurjectiveEq u _ _ (notInjective e π)
  have hidImpl : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [hEImpl]
    funext ω
    exact e.boxSurjectiveEq u _ _ (notInr e i)
  have hEqImpl : (w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
        (fun π => spanRange (w.sys P naturalInProof_35) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          spanRange (w.sys P naturalInProof_35) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      boxSum Finset.univ fun α => w.coneImpl P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← spanIdentity_10, spanIdentity_128 coneInProof_45 e _ hSpanRangeIdentity_10]
    simp only [hupImpl, hlo, hidImpl]
  rw [hEqImpl, hY]
  have h2 : dist (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α))
      (boxSum Finset.univ fun α => w.coneImpl P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (distBound_28 _ _ _).trans (Finset.sum_le_sum fun α _ => hd1Impl α)
  have hk := powBoundInProof_466 hT hM1
  have hk0Impl : 0 ≤ toFunToLex (2 * τ') sc.T := Real.sqrt_nonneg _
  have hValueNonneg_22 : 0 ≤ κ := by rw [hLogIdentity_6]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : toFunToLex (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [matrixInProof_983]; exact hk
    rw [hLogIdentity_6]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hMdefImpl]
    exact mul_le_mul hcard hκ hValueNonneg_22 hT0Impl.le
  have h4 := logLePow_12 c₁ hT
  have htriImpl := dist_triangle (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α))
    (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y fun o => e.mvPolynomialDvdAeval u (B o) α))
    (boxSum Finset.univ fun α => w.coneImpl P sc.n (st α) (E' α))
  linarith

end ArtinLSeries.BoxTileEstimates.LeDivSelfInvLeCommTheory
