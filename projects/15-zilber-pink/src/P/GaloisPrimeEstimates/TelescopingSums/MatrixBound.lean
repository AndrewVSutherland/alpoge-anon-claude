module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.SumMapToListSqrtMulTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem foldrLeSum (w : PairMemDomUpperData L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    radius ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => radius (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.spanLeCard _ _).trans (add_le_add le_rfl ih)

theorem spanLeCard_3 (w : PairMemDomUpperData L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  refine (foldrLeSum w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => radius (u i)

theorem matrixBound_88 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.MulSemiringActionCarrier sc q a) (ha : ∀ τ', a τ' = 0) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Γ : Type} [Fintype Γ]
    (Z : MixedSampleSpace → Γ) (hZImpl : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    conePairing (w.pderivIdentity J X) (entropyFiltration w.W Z) ≤ 1 / sc.T := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.valuePos.le
  have hJImpl : ∀ τ', radius ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J τ') hX
    have h00Impl : rangeIoi sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [rangeIoi]
    rw [h00Impl, sub_zero] at hg
    rw [← Real.sqrt_sq (valueNonneg ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : radius (w.pderivIdentity J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold PairMemDomUpperData.pderivIdentity
    refine (spanLeCard_3 w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => hJImpl τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : radius (entropyFiltration w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (valueNonneg (entropyFiltration w.W Z)), radius_sq_entropyFiltration_eq_entropy hZImpl]
    exact Real.sqrt_le_sqrt ((ZeroFreeHalfPlane.logBound_3 hZImpl).trans hcard)
  have hEBound : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hT2Impl : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right hT2Impl (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := hEBound
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc conePairing (w.pderivIdentity J X) (entropyFiltration w.W Z) ≤ |conePairing (w.pderivIdentity J X) (entropyFiltration w.W Z)| := le_abs_self _
    _ ≤ radius (w.pderivIdentity J X) * radius (entropyFiltration w.W Z) := matrixLeMul _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (valueNonneg _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs hLtOfLtOfLeIdentity.le
    _ = 1 / sc.T := by field_simp

end ZeroFreeHalfPlane.Field.QuantitativeImpl.SumMapToListSqrtMulTheory
