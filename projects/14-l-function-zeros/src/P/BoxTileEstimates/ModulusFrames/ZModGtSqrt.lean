module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.ZModGtSpanUniv
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeasurableSetIocIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem coefficientNormLeTrans_5 {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {S z : ℝ}
    (h : SubmoduleSubmoduleConditionCondition c' sc g S z) : SubmoduleSubmoduleConditionCondition c sc g S z := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.hOneLeZ.trans h.mulLeDim)
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) h.logBound.2.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨ParWidthFactorialBoundTestData.mono hcc h.logBound, h.hOneLeZ, h.mulLeDim, le_trans (pow_le_pow_right₀ hS1 hcc) h.hPowBound_19, h.addBound_6,
    h.hLogLeT, h.monotoneLe_2, h.expBound_4, h.hLe_3, le_trans (pow_le_pow_right₀ hBaseIdentity_4 hcc) h.hPowBound_5⟩

private theorem spanIdentity_146 (w : PairMemDomUpperData) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).firstMoment = 0 ∧ IsFixedByStabilizer (Z k) (u k)) :
    boxSum Finset.univ u = boxSum Finset.univ fun i => boxSum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hZImpl (x := u) fun k => ⟨matrixCondition_4 w.A.prod (hu k).1, (hu k).2⟩
  exact spanIdentity_35 hK u hmem

private theorem mulIdentityMulZeroEq (A : ArithmeticGaussianGeometry) : SmulBoxSpanDisjointUnionRightData {x : A.M.F | x.firstMoment = 0} :=
  ⟨L2Filtration.valueEqZero_6, fun c u hu => by
    show (c • u).firstMoment = 0
    rw [L2Filtration.mulIdentity_2, show u.firstMoment = 0 from hu, mul_zero], fun u hu v hvImpl => by
    show (u ⊞₂ v).firstMoment = 0
    rw [L2Filtration.addIdentity, show u.firstMoment = 0 from hu, show v.firstMoment = 0 from hvImpl, add_zero]⟩

private theorem logPos_50 {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (cardInProof_125 : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have inlInr : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have hSLeMul : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have hPowEqLeTrans_106 : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have hPowEqPowPos_41 : 0 < S ^ c₁ := pow_pos hS0 _
  have hPowEqOneLePow_103 : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have hPowEqBy_629 : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have hT2Impl : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ hT2Impl, pow_two, ← mul_assoc, inv_mul_cancel₀ hT0Impl.ne', one_mul]
      exact cardInProof_125
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ hPowEqPowPos_41 hPowEqLeTrans_106
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le hSLeMul _
    have differentiableOnEqExp : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul cardInProof_125 (hPowEqBy_629.trans hSc) (by positivity) hT0Impl.le
        nlinarith [pow_pos hT0Impl 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have hpowImpl : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have hkeyImpl : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos hT0Impl (c₂ + 4)]
      have h6Impl : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
      linarith
    have filterInProof_54 : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg inlInr.le filterInProof_54)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have h8Impl : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left hPowEqBy_629 inlInr.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul h8Impl hkeyImpl h (by positivity)
            · nlinarith [mul_pos inlInr (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem zModGtSqrt (hH : NeZeroMeasurableConditionCondition) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ),
    SubmoduleSubmoduleConditionCondition c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.LamCondition (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
      w.IsHomogeneousSubalgebraCondition (w.spanUniv_7 N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := ArtinLSeries.zModGtSpanUniv_2 hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 cardInProof_125 X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have hM0Impl : SubmoduleSubmoduleConditionCondition c₀ sc g S z := coefficientNormLeTrans_5 hc0 hM
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hSBound_3 : (100 : ℝ) ≤ S := hM.hOneLeZ.trans hM.mulLeDim
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hCStrictBound : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.logBound.2.2.2.1
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hCStrictBound
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hq0Impl : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have hpowImpl : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ hBaseIdentity_4 hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hpowImpl hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let castAddInProof : (MixedSampleSpace → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.spanUniv_2 J fun α ω => E ω α
  have hBj : Eqv castAddInProof := by
    intro g' E hE
    show g' • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (volumeIco (X := fun α ω => E ω α) hE α)]
    rfl
  have castAddInProof_8 : ∀ E, IsUniformLocal E → (castAddInProof E).firstMoment = 0 := fun E hE =>
    (mulIdentityMulZeroEq w.A).spanInProof fun α _ => (J α).mean _ (volumeIco (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, IsUniformLocal E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (castAddInProof E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z hM0Impl σ hσ a ha q hq0Impl hqz J (fun α ω => E ω α) hE
  have hXLeExp : ∀ k, IsUniformLocal (X k) := (iffCardSubmoduleIndep.mp hX).1
  have hXI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  let eqvInProof_20 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let elimInProof_4 : Fin N → MixedSampleSpace → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : IsUniformLocal fun ω i => elimInProof_4 i ω := hX.comp (uniqueApplySymmApply eqvInProof_20)
  have hElimIdentity_10 : ∀ i, IsUniformLocal (elimInProof_4 i) := (iffCardSubmoduleIndep.mp hXs).1
  obtain ⟨grImpl, I, hId, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint (iffCardSubmoduleIndep.mp hXs).2
  let submoduleZMod_132 : Fin N → MixedSampleSpace → ∀ α : σ, ZMod (q α) := fun i => moveVar grImpl (elimInProof_4 i)
  let submoduleInProof_680 : Fin N → MixedSampleSpace → Unit := fun _ _ => ()
  let evalIdentity_158 : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have hLocIdentity_49 : IsUniformLocal fun ω i => submoduleZMod_132 i ω := hXs.locInProof grImpl
  have hU : IsUniformLocal fun ω i => (submoduleZMod_132 i ω, submoduleInProof_680 i ω) := hLocIdentity_49.comp (uniqueApplySymmApply evalIdentity_158)
  have hIn : ∀ i, DependsOn (pairVariables (submoduleZMod_132 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex) := fun i ω ω' h =>
    Prod.ext (hDepPos_3 i h) rfl
  obtain ⟨y, hyR, -, distInProof_13, -⟩ := matrixEqZero_30 w castAddInProof hBj castAddInProof_8 hy₀ hN1 submoduleZMod_132 submoduleInProof_680 hU I hIn hId
  have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J X = boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i) :=
    spanIdentity_146 w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (hXLeExp k), (J k.1).fix _ (hXLeExp k)⟩)
  have hg : (boxSum Finset.univ fun i => castAddInProof (submoduleZMod_132 i)) = grImpl • boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i) := by
    rw [spanIdentity_2]
    congr 1
    funext i
    exact (hBj grImpl (elimInProof_4 i) (hElimIdentity_10 i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.hPowBound_19
  obtain ⟨hValueNonneg, hδ1, hdist, hrange, carrierInProof_15⟩ :=
    logPos_50 (N := N) (c₁ := c₁) (c₂ := c₂) hTBound_2 hSBound_3 hST hCStrictBound hcc hN1 cardInProof_125
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, hvImpl, hValuationPolynomial, -⟩ := isRatLeSuppLog_2 w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) hValueNonneg hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at hvImpl hValuationPolynomial
  refine ⟨grImpl⁻¹ • v, (IsRat.g w.bGt hvImpl grImpl⁻¹).mono hrange carrierInProof_15, ?_⟩
  rw [hArtinLSeriesIdentity_3]
  calc dist (grImpl⁻¹ • v) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i))
      = dist v (grImpl • boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) := by
        rw [← dist_smul grImpl, smul_inv_smul]
    _ = dist v (boxSum Finset.univ fun i => castAddInProof (submoduleZMod_132 i)) := by rw [hg]
    _ ≤ dist v (boxSum Finset.univ y) + dist (boxSum Finset.univ y) (boxSum Finset.univ fun i => castAddInProof (submoduleZMod_132 i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (hValuationPolynomial.trans hdist) distInProof_13
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end ArtinLSeries.MeasurableSetIocIndicatorTheory

end
