module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.Quantitative
public import P.RationalPointApproximation.RationalPointSteps.DistLeMatrix
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZMod
public import P.GaloisPrimeEstimates.ParameterInequalities.CardNeZero
public import P.GaloisPrimeEstimates.ParameterInequalities.NumberFieldIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixNonneg
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LeDivSelfAddPosOfPosOfNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

theorem rangeLeAdd {X Y Λ G M : ℝ} (hClosedBallMembership : 0 ≤ X) (hY0Impl : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (hYbEqLam : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have hValueNonneg_23 : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) hValueNonneg_23
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero hValueNonneg_23 h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem matrixLePow_20 {T β matrixInProof_19 e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (hMatrixNonneg_3 : 0 ≤ matrixInProof_19)
    (hMatrixLePow_3 : matrixInProof_19 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + matrixInProof_19 * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, hMatrixNonneg, -, hε, -, -, h1, -⟩ :=
    _root_.ZeroFreeHalfPlane.LeOfPowLePowLeftInvAntiTheory.matrixNonneg_3 (hi := β * T ^ 2) hc hT hβ hMatrixNonneg_3 hMatrixLePow_3 he0 he le_rfl hk
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have filterInProof_54 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hk0Impl : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ hk0Impl (by positivity)]
    have hLe_16 : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (hLe_16.trans hk) filterInProof_54.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

open Classical in
theorem divisorsImageNonneg {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : BinaryForms.Data w.W.M k} {R B : ℝ}
    (hI : MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D) :
    0 ≤ divisorsImage.matrixInProof_19 ∧ 0 ≤ divisorsImage.matrixInProof_19 * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + divisorsImage.matrixInProof_19 * sc.G + (B + divisorsImage.matrixInProof_19 * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + divisorsImage.matrixInProof_19 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, hPowBound_72, -, hLatticeEqBy_2, -⟩, -⟩ := hAddLeFoldl
  have hT := hI.hT
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowIdentity_34 : 200 ≤ c := by omega
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hMatrixNonneg_3 : 0 ≤ divisorsImage.matrixInProof_19 := g.hValuePos.le.trans divisorsImage.hMatrixBound_3
  have hG : sc.T ≤ sc.G := sc.maxBound
  have hG0Impl : 0 ≤ sc.G := by linarith
  have pointInProof_17 : 0 ≤ divisorsImage.matrixInProof_19 * sc.G := mul_nonneg hMatrixNonneg_3 hG0Impl
  have hR0Impl : 0 ≤ R := le_trans (by positivity) hI.hMatrixLeR
  have hk3 := hI.hk
  have hB0 : 0 ≤ B := (w.heightNonneg (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have hPowEqLeCeil_2 : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have realInProof_83 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ coefficientNormInProof
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMBound_11 : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans hLatticeEqBy_2
  have symplecticGroupInProof_18 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hPowIdentity_212 : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hT0Impl.le symplecticGroupInProof_18 187).trans (hMBound_11 187 (by omega))
  have he0 := sc.valuePos
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans ((div_le_one hT0Impl).mpr coefficientNormInProof)
  refine ⟨hMatrixNonneg_3, pointInProof_17, hR0Impl, hB0, hPowEqLeCeil_2, _root_.ZeroFreeHalfPlane.LeOfPowLePowLeftInvAntiTheory.powBoundInProof_267 hT (Nat.cast_nonneg k) realInProof_83 hPowIdentity_212, ?_,
    matrixLePow_20 hPowIdentity_34 hT hPowBound_72 hMatrixNonneg_3 divisorsImage.hMatrixLePow he0 he hPowEqLeCeil_2⟩
  have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hClosedBallMembership : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have hLogEqAddNonneg : 0 ≤ 2 * (divisorsImage.matrixInProof_19 * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have hY0Impl : 0 ≤ ((k : ℝ) + 2) * (2 * (divisorsImage.matrixInProof_19 * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) hLogEqAddNonneg
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (hMBound_11 10 (by omega))
  have hPowEqPowLePowRight : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hG0Impl (le_div_self hG0Impl he0 he1) 20).trans sc.hPowBound
  have hYbEqLam : 2 * (((k : ℝ) + 2) * (2 * (divisorsImage.matrixInProof_19 * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have hk2Impl : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ coefficientNormInProof
      linarith
    have hinImpl : 2 * (divisorsImage.matrixInProof_19 * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : divisorsImage.matrixInProof_19 * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right divisorsImage.hMatrixLePow hG0Impl
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have memComplSingletonIff_4 : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ hAddBound_15 (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos hT0Impl 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (divisorsImage.matrixInProof_19 * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hk2Impl hinImpl hLogEqAddNonneg (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left memComplSingletonIff_4 hG0Impl
  have hENNRealGt := rangeLeAdd hClosedBallMembership hY0Impl hI.hΛ h4 hPowEqPowLePowRight (hMBound_11 1280 (by omega)) hYbEqLam
  have hsum : ((k : ℝ) + 2) * (R + divisorsImage.matrixInProof_19 * sc.G + (B + divisorsImage.matrixInProof_19 * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (divisorsImage.matrixInProof_19 * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact hENNRealGt

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LeDivSelfAddPosOfPosOfNonnegTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

open Classical in
theorem divisorsImageBound_3 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : BinaryForms.Data w.W.M k} {R B : ℝ}
    (hI : MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D) :
    ∀ u : 𝓞 L, (∀ v, divisorsImage.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : MixedSampleSpace → 𝓞 L, Loc V₀ → eventProbability (fun o => V₀ o ≠ divisorsImage.V none o + u * divisorsImage.V (some (.inr divisorsImage.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.saturatedFiltration.fiber ((((divisorsImage.τ • u : 𝓞 L)) : L), 1)).shiftByNegFirstMoment) (divisorsImage.matrixInProof_19.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu logNumberField_4 V₀ locInl hInrDistinct x hx
  obtain ⟨hMatrixNonneg_3, pointInProof_17, hR0Impl, hB0, hPowEqLeCeil_2, hSmoothHypersurfacesEqIdx, hΛ, hnum⟩ := LeDivSelfAddPosOfPosOfNonnegTheory.divisorsImageNonneg hc hAddLeFoldl divisorsImage hk hI
  have hT := hI.hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTT : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hValueNonneg_23 : 0 < sc.ω.Λ := sc.ω.hValuePos_5
  obtain ⟨hx0, hxA, hAevalEqRange⟩ := PairMemDomUpperData.zModLeMatrix_4 w sc divisorsImage.of_applyInProof hx hMatrixNonneg_3
  have hMem_21 : (divisorsImage.matrixInProof_19.toNNReal • divisorsImage.a) = divisorsImage.b := by
    funext i m μ
    rfl
  have hAevalIdentity_68 : sc.ω.EvalGtNcardCondition (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => divisorsImage.V (some γ)) →
      dist (w.polynomialIdentity P (divisorsImage.matrixInProof_19.toNNReal • x)) (w.derivationInProof.lNeCard P sc.n divisorsImage.b E') ≤ divisorsImage.matrixInProof_19 * sc.e := by
    rw [← hMem_21]
    exact hAevalEqRange
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 hd0Impl
    linarith only [h2, h3, h4, hPowEqLeCeil_2]
  have hvImpl : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.EvalGtNcardCondition (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.fractionRingAlgebraMap P 1 (divisorsImage.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have hNeInProof : divisorsImage.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((divisorsImage.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((divisorsImage.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((divisorsImage.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((divisorsImage.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, IsGaloisHouseTheory.numberFieldIdentity, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have listHeightLog := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((divisorsImage.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((divisorsImage.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, listHeightLog, ha0, mul_nonneg listHeightLog ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [listHeightLog] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add logNumberField_4 (hI.differentiableOnEqExp v)
        _ = 2 * sc.T ^ 2 := by ring
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (cardNeZero_3 w hI.hω hNeInProof (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.zModIdentity_29 (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.fractionRingAlgebraMap P 1 (divisorsImage.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) hvImpl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hallImpl
  have mulIdentity_8 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hValueNonneg_23.le
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, hk0Impl, mul_nonneg hk0Impl (sq_nonneg sc.T), sq_nonneg sc.T]
  have hPowIdentity_280 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hValueNonneg_23.le)
  have hInjectiveGt : sc.ω.EvalGtNcardCondition ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.fractionRingAlgebraMap P 1 (divisorsImage.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hI.hInjectiveGt hallImpl) (by linarith only [mulIdentity_8]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have hlab := fun v => TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (hI.hlab v) hPowIdentity_280 fun P _ hP => hP
  have hSLeUniv := quantitativeInProof_15 w (T := sc.T ^ 2) (matrixInProof_20 := g.β * sc.T ^ 2)
    (e := divisorsImage.matrixInProof_19 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + divisorsImage.matrixInProof_19 * sc.G) (B := B + divisorsImage.matrixInProof_19 * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (realInProof_108 := 1 / 10) (one_le_pow₀ coefficientNormInProof) (fun P hP => (hI.hn P hP).trans hTT)
    divisorsImage.j divisorsImage.τ (hI.hcard.trans hTT) divisorsImage.b hI.hb (le_trans (by norm_num) hI.hMatrixBound_4) hI.hMatrixBound_2 hI.hsupp hI.realInProof_4 hI.hint
    hI.hk hI.hMatrixBound hI.heq divisorsImage.V hI.hV hI.hω (hI.hAlgebraMapLeT.trans hTT) hI.submoduleZMod_7 cN hI.hc hI.differentiableOnEqExp u hu logNumberField_4 hInjectiveGt D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) pointInProof_17) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) pointInProof_17) hlab locInl hInrDistinct (by linarith only [sc.valuePos_2]) hx0
    (PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hxA (le_add_of_nonneg_left hR0Impl) (le_add_of_nonneg_left hB0) le_rfl) hAevalIdentity_68 hSmoothHypersurfacesEqIdx
    (by linarith only [sc.valuePos_2]) (le_trans (mul_le_mul_of_nonneg_left hI.hLe_10 (by positivity)) hI.hCardBound_5) hΛ
  exact hSLeUniv.trans hnum

open Classical in
theorem divisorsImageLePow_2 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : BinaryForms.Data w.W.M k} {R B : ℝ}
    (hI : MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D) :
    ∀ x : w.W.M.F,
    w.SubmoduleZModCondition sc (divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ)) divisorsImage.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.saturatedFiltration.fiber (1, 0)).shiftByNegFirstMoment) (divisorsImage.matrixInProof_19.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨hMatrixNonneg_3, pointInProof_17, hR0Impl, hB0, -, hSmoothHypersurfacesEqIdx, hΛ, hnum⟩ := LeDivSelfAddPosOfPosOfNonnegTheory.divisorsImageNonneg hc hAddLeFoldl divisorsImage hk hI
  have hT := hI.hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTT : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hValueNonneg_23 : 0 < sc.ω.Λ := sc.ω.hValuePos_5
  obtain ⟨hx0, hxA, hAevalEqRange⟩ := PairMemDomUpperData.zModLeMatrix_4 w sc (fun i => divisorsImage.of_applyInProof _) hx hMatrixNonneg_3
  have hMem_21 : (divisorsImage.matrixInProof_19.toNNReal •
      (divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ))) =
      divisorsImage.b ∘ Equiv.swap (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) := by
    have hMulMemAdjoin : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, divisorsImage.τ)
        (some (Sum.inr divisorsImage.j), divisorsImage.τ) = Equiv.swap (none, divisorsImage.τ) (some (Sum.inr divisorsImage.j), divisorsImage.τ) := by
      convert rfl
    rw [hMulMemAdjoin]
    funext i m μ
    rfl
  have hAevalIdentity_68 : sc.ω.EvalGtNcardCondition (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E' divisorsImage.V →
      dist (w.polynomialIdentity P (divisorsImage.matrixInProof_19.toNNReal • x))
        (w.derivationInProof.lNeCard P sc.n (divisorsImage.b ∘ Equiv.swap (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ)) E') ≤ divisorsImage.matrixInProof_19 * sc.e := by
    rw [← hMem_21]
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hAevalEqRange le_rfl fun P _ hP E' hEImpl => hP E' ⟨hEImpl.1, fun α τ' => ?_⟩
    exact (hEImpl.2 α τ').trans (by linarith only [sc.valuePos_2])
  have hPowIdentity_280 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hValueNonneg_23.le)
  have hInjectiveGt := TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hI.hInjectiveGt hPowIdentity_280 fun P _ hP => hP
  have hlab := fun v => TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (hI.hlab v) hPowIdentity_280 fun P _ hP => hP
  have hSLeUniv := distLeMatrix_12 w (T := sc.T ^ 2) (matrixInProof_20 := g.β * sc.T ^ 2)
    (e := divisorsImage.matrixInProof_19 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + divisorsImage.matrixInProof_19 * sc.G) (B := B + divisorsImage.matrixInProof_19 * sc.G)
    (realInProof_108 := 1 / 10) (one_le_pow₀ coefficientNormInProof) (fun P hP => (hI.hn P hP).trans hTT)
    divisorsImage.j divisorsImage.τ (hI.hcard.trans hTT) divisorsImage.b hI.hb (le_trans (by norm_num) hI.hMatrixBound_4) hI.hMatrixBound_2 hI.hsupp hI.realInProof_4 hI.hint
    hI.hk hI.hMatrixBound hI.heq divisorsImage.V hI.hV hI.hω (hI.hAlgebraMapLeT.trans hTT) hI.submoduleZMod_7 cN hI.hc hI.differentiableOnEqExp hInjectiveGt D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) pointInProof_17) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) pointInProof_17) hlab hx0
    (PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hxA (le_add_of_nonneg_left hR0Impl) (le_add_of_nonneg_left hB0) le_rfl) hAevalIdentity_68 hSmoothHypersurfacesEqIdx
    (by linarith only [sc.valuePos_2]) (le_trans (mul_le_mul_of_nonneg_left hI.hLe_10 (by positivity)) hI.hCardBound_5) hΛ
  exact hSLeUniv.trans hnum

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
