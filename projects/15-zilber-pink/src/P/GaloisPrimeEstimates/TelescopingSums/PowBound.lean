module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.AbsLeOfSqLeSqScTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eqvGtFoldr (w : PairMemDomUpperData L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (MixedSampleSpace → expIdentity w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [valueEqZero_4]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem eqvGtPderivIdentity (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.MulSemiringActionCarrier sc q a) : Eqv fun E => w.pderivIdentity J E := by
  unfold PairMemDomUpperData.pderivIdentity boxSum
  exact eqvGtFoldr w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem matrixIdentity_310 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.MulSemiringActionCarrier sc q a) {X X' : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') {Γ : Type} (f : expIdentity w.D q → Γ) :
    conePairing (w.pderivIdentity J X) (entropyFiltration w.W (f ∘ X)) = conePairing (w.pderivIdentity J X') (entropyFiltration w.W (f ∘ X')) :=
  Eqv.lowIdentity (x := fun E => w.pderivIdentity J E) (y := fun E : MixedSampleSpace → expIdentity w.D q => entropyFiltration w.W (f ∘ E)) (eqvGtPderivIdentity w J)
    (fun g E hE => locIdentity g (hE.1.comp f)) hX' hX

theorem pderivIdentityLeCard (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.MulSemiringActionCarrier sc q a) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    radius (w.pderivIdentity J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold PairMemDomUpperData.pderivIdentity
  refine (SumMapToListSqrtMulTheory.spanLeCard_3 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => PairMemDomUpperData.AtTopMeasureCondition.filterLeB w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem pderivIdentityLeCard_2 (w : PairMemDomUpperData L) {sc sc' : UltrafilterTendstoAtTopRepData} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.MulSemiringActionCarrier sc q a) (J' : w.MulSemiringActionCarrier sc' q' a) {X : MixedSampleSpace → expIdentity w.D q}
    {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (heImpl : 100 * sc'.e * sc'.T ≤ 1) :
    radius (w.pderivIdentity J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hlab : ∀ τ', radius ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J τ') hX
    have h2 := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J' τ') hX'
    have h3 := PairMemDomUpperData.AtTopMeasureCondition.filterLeB w (J τ') hX
    have h4 : radius ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (valueNonneg _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : radius ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : rangeIoi sc'.n (a τ') (a τ') = rangeIoi sc.n (a τ') (a τ') := by rw [hn]
      have h6Impl := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold PairMemDomUpperData.pderivIdentity
  refine (SumMapToListSqrtMulTheory.spanLeCard_3 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => hlab τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem powBoundInProof_178 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    ZeroFreeHalfPlane.binEntropyBound x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have hPowEqInvPow : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (hPowEqInvPow ▸ hx)
  have hb := ZeroFreeHalfPlane.binEntropyLeMul_2 hx0 hx2
  have hxTImpl : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold ZeroFreeHalfPlane.binEntropyBound
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.AbsLeOfSqLeSqScTheory
