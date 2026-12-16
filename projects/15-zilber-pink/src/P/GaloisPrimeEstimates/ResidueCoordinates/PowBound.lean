module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.ResidueCoordinates.Quantitative
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModGt2
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModEqX
public import P.GaloisPrimeEstimates.ResidueCoordinates.SpanUnivBound
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.ResidueVariableParts.RangeIndicator
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

private theorem labIdentity_19 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)
    (lab : L ≃ₐ[ℚ] L) {q q' : ℕ} (U : MixedSampleSpace → expIdentity w.D q) (Y : MixedSampleSpace → expIdentity w.D q') (π : 𝓞 L) :
    w.submoduleSubfieldZMod lab U (fun o => -(π * w.submoduleInProof_5 lab Y o)) =
      fun ω => U ω - expIdentity_2 (w.linearIndependentMemSubmodule lab) q (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Y ω)) := by
  funext ω j
  simp [expIdentity_3, expIdentity_2, sub_eq_add_neg]

private theorem oneBound_40 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
  linarith [(sc.existsComputableEffectiveCase P hP).2]

private theorem mulBoundInProof_112 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c sc g) : sc.T ≤ g.β * sc.T := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hR.2.2.2.1
  nlinarith

private theorem powLeQ0 {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have logInProof_149 : 1 ≤ g.β * sc.T := coefficientNormInProof.trans (mulBoundInProof_112 hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (oneBound_40 sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hcc) hY).trans hq

private theorem unfoldSqrtLeSqrtLe_2 {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    binEntropyBound x T ≤ binEntropyBound y T := by
  unfold binEntropyBound
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem binEntropyLeMul_3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := binEntropyLePow h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem mulLePow_16 {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    binEntropyBound τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hPowEqInvPow : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [hPowEqInvPow] at hτ
  have hExpBound_10 : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have logNumberField_3 : u ^ 2 * T ≤ 1 / 60 := by
    have memComplSingletonIff_6 : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [memComplSingletonIff_6]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have submoduleDep_17 : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := binEntropyLeMul_3 h0 hτ1
    linarith
  have hlinImpl : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold binEntropyBound
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem powLeMul_11 {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (hk0Impl : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (mvPowerSeriesConstantCoeff_4 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have hA0Impl : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have germInProof_15 : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have frameInProof_9 : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have hDBound_2 : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have h6Impl : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h6Impl
      _ = 1e-12 := by norm_num
  have hs2Impl : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left hT0Impl.le]; nlinarith
  have hLogLeZ_2 : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left hT0Impl.le]
    nlinarith [mul_le_mul_of_nonneg_left hz hk0Impl, mul_le_mul_of_nonneg_right hk hT0Impl.le]
  have logInProof_149 : 0 ≤ β * T := by positivity
  have hMulEqMulNonneg_21 : 0 ≤ k * (β * T) := mul_nonneg hk0Impl logInProof_149
  have mulIdentity_8 : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs hk0Impl
  have hMulEqMulNonneg_19 : 0 ≤ k * s₀ := mul_nonneg hk0Impl hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have hinImpl : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul hs2Impl (by linarith) (by linarith) hT0Impl.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right germInProof_15 (by positivity)
      nlinarith
    have hLogEqAddNonneg : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul mulIdentity_8 hinImpl hLogEqAddNonneg hMulEqMulNonneg_21
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have hinImpl : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul mulIdentity_8 (by linarith) (by linarith) hMulEqMulNonneg_21
    have existsCongr : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [existsCongr]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) hk0Impl
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) hLogLeZ_2 (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk germInProof_15 he0 hT0Impl.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul mulIdentity_8 a1 (by positivity) hMulEqMulNonneg_21
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul mulIdentity_8 (by linarith) (by linarith) hMulEqMulNonneg_21
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have hbrImpl : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have h6Impl : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have hSubmoduleIdentity_15 : 0 ≤ k * β := mul_nonneg hk0Impl hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left hbrImpl hSubmoduleIdentity_15
    _ = k * β / (2 * T) := by ring

theorem powBoundInProof_128 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : NeZeroMeasurableConditionCondition L)
    (hS : PrimesCardCondition_3 L) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (lab : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : valuationSubringInProof L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (valuationSubringInProof_6 : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ valuationSubringInProof_6) →
      0 ≤ valuationSubringInProof_6 → valuationSubringInProof_6 ≤ g.β * sc.T →
    ∀ (carrierInProof_19 : σ → Type) [∀ α, Fintype (carrierInProof_19 α)] [∀ α, Nonempty (carrierInProof_19 α)] [∀ α, DecidableEq (carrierInProof_19 α)],
      (∀ α, Real.log (Fintype.card (carrierInProof_19 α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (MixedSampleSpace → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, IsUniformLocal G → IsPolarToInvariants (r G)) ∧
      ∀ (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (Rx : ∀ α, MixedSampleSpace → carrierInProof_19 α) (G : MixedSampleSpace → Θ),
        IsUniformLocal (pairVariables (pairVariables (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.surjectiveIffValuation p).b (w.spanUniv_2 J X) ((w.surjectiveIffValuation p).isUnitIffEval ((boxSum Finset.univ fun α =>
              (s α).toNNReal • entropyFiltration w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (X α) ω), elimInProof_10 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          radius ((boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.W
                  (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (X α) ω), elimInProof_10 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * valuationSubringInProof_6 * Real.sqrt (Fintype.card σ * z) ∧
          radius (r G) ≤ 10 * valuationSubringInProof_6 * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, hSqrtLeLeft_2⟩ := zModGt_14 L hS
  obtain ⟨cH, hZModIdentity_10⟩ := mulIdentity_158 L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR lab σ _ _ hcard S hf hi xInProof_13 q _ z hq hqz hzT J Ω hOneBound_33 hScIdentity_9 hAevalIdentity_12 p hP π hValueEqZero_34 hValueNeZero numberFieldHouse_2 numberFieldHouse_5
    𝔫 hRingHomIdentity_2 hIdealBound valuationSubringInProof_127 s valuationSubringInProof_6 hs hOneLeSM hSqrtEqSqrtNonneg_2 hSqrtIdentity_9 carrierInProof_19 _ _ _ hValuationEqOne_3
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have nhdsInProof : w.RpowNonnegCondition cH sc g := PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) hR
  have hW : w.algebraMapInProof ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.algebraMapInProof ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hW
  have logInProof_150 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hqz α).trans hzT
  have hMvPolynomialDivisibility : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => powLeQ0 (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := hZModIdentity_10 w sc g nhdsInProof lab σ hcard S hf hi xInProof_13 q hMvPolynomialDivisibility logInProof_150 J p hP s hs
  set s₀ : ℝ≥0 := valuationSubringInProof_6.toNNReal with valuationSubringToNNReal
  have hCoeToNNRealIdentity : (s₀ : ℝ) = valuationSubringInProof_6 := Real.coe_toNNReal _ hSqrtEqSqrtNonneg_2
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [hCoeToNNRealIdentity]; exact hOneLeSM α
  have realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T := by rw [hCoeToNNRealIdentity]; exact hSqrtIdentity_9
  have hspec := eqvSubmodule_2 ST s₀
  refine ⟨ST.RedData, inferInstance, inferInstance, spanUnivLab ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : IsUniformLocal (pairVariables (pairVariables (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη : ∀ (U : ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → expIdentity w.D (ST.D α * ST.h ^ 2)),
      IsUniformLocal (fun ω α => (U α ω, Yv α ω)) →
      dist ((w.surjectiveIffValuation p).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv))
        ((w.surjectiveIffValuation p).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv α ω))) ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv)) ≤ Fintype.card σ * g.β / sc.T ^ 3 := by
    intro U Yv hUY
    have h := hSqrtLeLeft_2 w sc g lab S hi q J p s ST xInProof_13 hf hP hcard hs π hValueEqZero_34 hValueNeZero numberFieldHouse_2 numberFieldHouse_5 U Yv hUY
    have e : (fun α => w.submoduleSubfieldZMod lab (U α) fun o => -(π * w.submoduleInProof_5 lab (Yv α) o)) =
        fun α ω => U α ω - expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv α ω)) :=
      funext fun α => labIdentity_19 w lab (U α) (Yv α) π
    rw [e] at h
    exact h
  obtain ⟨Y₀, X'', hUe, hXe, polynomialPadicAlgCl_2⟩ :=
    zModEqX ST xInProof_13 hf hP hcard hs hs₀ realInProof_68 hqz hzT hW π hValueEqZero_34 hValueNeZero numberFieldHouse_2 numberFieldHouse_5 hη _ _ G hU'
  have hIdealIdentity_40 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ coefficientNormInProof (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (valuationSubringInProof_127 α)
  have hPowLeD : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    have h1 := hAevalIdentity_12 α
    have h2 := ST.hPowBound_32 α
    have h3 : sc.T ^ (cH + 12 * cS + 316) =
        sc.T ^ (12 * cS + 265) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 265) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ coefficientNormInProof (by omega)
    have hValuePos_34 : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 50 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 265) * ((Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 265) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 50 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) hValuePos_34
    nlinarith
  have hend := spanUnivBound ST hc xInProof_13 hf hP hcard hs hs₀ realInProof_68 hqz hzT π hValueEqZero_34 hValueNeZero numberFieldHouse_2 numberFieldHouse_5 𝔫 hRingHomIdentity_2 hIdealBound Ω hOneBound_33
    hIdealIdentity_40 hPowLeD hValuationEqOne_3 _ _ G Y₀ X'' hUe hXe
  have hnorm := spanLeCard_4 ST xInProof_13 hf hP hcard hs hs₀ realInProof_68 hqz hzT 𝔫 Ω hOneBound_33 hValuationEqOne_3 _ _ G hU'
  refine ⟨?_, by rw [← hCoeToNNRealIdentity]; exact hnorm.1, by rw [← hCoeToNNRealIdentity]; exact hnorm.2⟩
  have hSphereMembership : ∀ α, (S α).mvPolynomialInProof_4 (hi α) (s α) (p.1.P : ℕ) = s α * (rangeIoi sc.n (S α).of_applyInProof
      (rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold DepTauCardDepData.mvPolynomialInProof_4
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.hValuePos (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.hValuePos (by linarith)) h1
      exact ToAlgEquivApplyToLinearEquivApplyTheory.mvPolynomialEqIco (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have mvPowerSeriesConstantCoeff_4 : 0 ≤ quantitativeInProof_6 ST := Real.sqrt_nonneg _
  have hValuePosIdentity_5 : 0 ≤ ST.scInProof.τ := ST.scInProof.valuePos_2.le
  have hPowEqInvPow : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have hPowEqBy_137 : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hΦ : quantitativeInProof_6 ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold quantitativeInProof_6
    rw [ST.hMulIdentity.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc binEntropyBound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scInProof.τ) (2 * sc.T) ≤ binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          unfoldSqrtLeSqrtLe_2 (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := mulLePow_16 hT (by positivity) le_rfl
  have hF := mulLePow_16 hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have hErrBound := powLeMul_11 hT g.hValuePos (Nat.cast_nonneg _) hcard hzT s₀.2 realInProof_68 ST.e'' mvPowerSeriesConstantCoeff_4 hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) =
      ∑ α, s α * (rangeIoi sc.n (S α).of_applyInProof (rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) -
          Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [hSphereMembership]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ hend
  have key : ∀ (A B E1Impl E2 E3 SubPairwiseCondition FullCondition R : ℝ), A - E1Impl - E2 - E3 ≤ B → E1Impl + E2 + E3 + SubPairwiseCondition + FullCondition ≤ R →
      A - R ≤ B - SubPairwiseCondition - FullCondition := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ polynomialPadicAlgCl_2 hErrBound

end ZeroFreeHalfPlane.Field.QuantitativeImpl
