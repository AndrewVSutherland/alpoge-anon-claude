module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RedData
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ECardPiTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem addBound_19 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem xLeZ (w : PairMemDomUpperData L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  nlinarith


theorem oneLeLog_11 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.hPowLeH
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have coefficientNormMvPolynomial : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have hPowEqLeTrans_15 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.hPowBound_13 α
    have hprodImpl : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem rangeIoiLeLog_2 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    rangeIoi ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.scInProof.e * ST.scInProof.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hspec := measurableConditionLeOne sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.scInProof.n = sc.n := ST.hMulIdentity.2.1
  have hg : rangeIoi ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.scInProof.n * (g.K * g.η) := rangeIoiLeMul_2 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.hMulLeLog α
  have he : 100 * ST.scInProof.e * ST.scInProof.T ≤ 1 := by
    rw [ST.e'', ST.hMulIdentity.2.2.2.2]
    have coefficientNormMvPolynomial : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact coefficientNormMvPolynomial
  have := oneLeLog_11 ST α
  linarith

theorem spanUnivLeCard_3 (w : PairMemDomUpperData L) {sc₁ : UltrafilterTendstoAtTopRepData} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (idealInProof_4 : ∀ α, w.AtTopMeasureCondition sc₁ lab (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, rangeIoi sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (qq α)) (hY : IsUniformLocal fun ω α => Y α ω) :
    radius (w.spanUniv_6 idealInProof_4 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := PairMemDomUpperData.spanUnivLeSum w idealInProof_4 hs hY
  have hsum : ∑ α, (rangeIoi sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (rangeIoi sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : radius (w.spanUniv_6 idealInProof_4 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc radius (w.spanUniv_6 idealInProof_4 s' Y) = √(radius (w.spanUniv_6 idealInProof_4 s' Y) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem cardBound_56 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : MixedSampleSpace → ST.RedData} (hG : Loc G) :
    radius (entropyFiltration w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hpos : ∀ α, (0 : ℝ) < (ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have hU0Impl : (0 : ℝ) < ST.hLogBound_2 α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have listHeightLog : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have hPowEqInvPow : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have hPowEqLeTrans_15 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have coefficientNormMvPolynomial : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have listHeightLog : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have hU0Impl : (0 : ℝ) ≤ ST.hLogBound_2 α := Nat.cast_nonneg _
    have hLogLeU : (ST.hLogBound_2 α : ℝ) ≤ q α := by nlinarith [ST.hPowBound_20 α]
    have hLogHeightEqBy_2 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.hPowBound_13 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.RedData : ℝ) =
      ∏ α, ((ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [LabNeZeroOfApplyScData.RedData, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.RedData) := logBound_3 hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : radius (entropyFiltration w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [radius_sq_entropyFiltration_eq_entropy hG]; exact hH
  calc radius (entropyFiltration w.W G) = √(radius (entropyFiltration w.W G) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem spanLeCard_5 (w : PairMemDomUpperData L) {z : ℝ} {carrierInProof_19 : σ → Type} [∀ α, Fintype (carrierInProof_19 α)]
    [∀ α, Nonempty (carrierInProof_19 α)] [∀ α, DecidableEq (carrierInProof_19 α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hvImpl : ∀ α, Real.log (Fintype.card (carrierInProof_19 α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, expIdentity w.D (q α) × carrierInProof_19 α → Γ α) (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α))
    (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α) (hU : IsUniformLocal (pairVariables X Rx)) :
    radius (boxSum Finset.univ fun α => s' α • entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, MixedSampleSpace → expIdentity w.D (q α) × carrierInProof_19 α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α)) ≃ (∀ α, expIdentity w.D (q α) × carrierInProof_19 α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hZu : IsUniformLocal fun ω α => Z α ω := ExportDependsOnTheory.submoduleIndep hU e
  have hI : MutuallyIndependent Z := (iffCardSubmoduleIndep.mp hZu).2
  have hL : ∀ α, Loc (Z α) := fun α => ((iffCardSubmoduleIndep.mp hZu).1 α).1
  have hfunImpl : ∀ α, IsDeterminedBy (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have hLF : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.rootSharpMordellConjecture (hL α) (hfunImpl α)
  have hC := w.toSubmoduleMaskElimMaskData.toExt.isClosedMatrixCondition
  have hc : ∀ α, IsPolarToInvariants (s' α • entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      IsFixedByStabilizer (Z α) (s' α • entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (matrixCondition (hLF α)), (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hLF α)).mono (hfunImpl α))⟩
  obtain ⟨-, hn, -⟩ := zMod_8 (h := w.toSubmoduleMaskElimMaskData) hI hc hc
  have hper : ∀ α, radius (s' α • entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have expInProof_149 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := logIdentityCardBoundLe (hL α) (hfunImpl α)
    have hH2 : H (Z α) ≤ Real.log (Fintype.card (expIdentity w.D (q α) × carrierInProof_19 α)) := logBound_3 (hL α)
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hv0Impl : (0 : ℝ) < Fintype.card (carrierInProof_19 α) := by exact_mod_cast Fintype.card_pos
    have hc2Impl : Real.log (Fintype.card (expIdentity w.D (q α) × carrierInProof_19 α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (carrierInProof_19 α)) := by
      rw [Fintype.card_prod, w.cardIdentity_3, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos hq0Impl _).ne' hv0Impl.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have hs2Impl : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have cardFinset : radius (entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [radius_sq_entropyFiltration_eq_entropy (hLF α)]; linarith [hq α, hvImpl α]
    rw [valuationIdentity_3, mul_pow]
    have h0 : 0 ≤ radius (entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * radius (entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * radius (entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right hs2Impl h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left cardFinset (sq_nonneg _)
  have h2 : radius (boxSum Finset.univ fun α => s' α • entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(radius (boxSum Finset.univ fun α => s' α • entropyFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ECardPiTheory
