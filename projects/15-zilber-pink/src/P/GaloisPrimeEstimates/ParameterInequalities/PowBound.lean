module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
import P.ResidueConePoints.PrimewiseSpans.AddLeMatrix
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.ResidueConePoints.PrimewiseSpans.DistEqCone
import P.ResidueConePoints.CoordinateUpdates.PowLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

theorem powBoundInProof_608 {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have filterInProof_54 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have hEBound : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) he0
      _ = β := h1
  have relIndexInProof_2 : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ coefficientNormInProof
  have hk2Impl : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have hLogIdentity_14 : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have hPowEqOneLePow : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have pointsInProof_14 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right hk2Impl hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

theorem logBound_104 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : sc.T ^ c ≤ g.β := hAddLeFoldl.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := hAddLeFoldl.1.2.2.2.2.1
  have hHrange : 62 ≤ c := by omega
  have hLogIdentity_14 : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof hHrange).trans isPreconnectedInProof_12
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hLogIdentity_14
  have logInProof_149 : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨hLogIdentity_14, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := logInProof_149
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem topLeRangeIoi {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : BinaryForms.Data w.W.M k} {R B : ℝ}
    (hI : MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D) :
    ∀ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * rangeIoi_3 sc.n divisorsImage.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
  intro evalFinrankIdentity topInProof_63
  have h1 := addLeMatrix_4 hI evalFinrankIdentity topInProof_63
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.tEqLeSelfPowLe
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hErrBound := powBoundInProof_608 hT hk' (logBound_104 hc hAddLeFoldl).1
  nlinarith

open Classical in
theorem powBoundInProof_256 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : BinaryForms.Data w.W.M k} {R B : ℝ}
    (hI : MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.saturatedFiltration.fiber q).firstMoment| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [BinaryForms.Data.sumIdentity_3 D hq]
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have filterInProof_54 : 0 ≤ g.β := g.hValuePos.le
  have hvImpl : ∀ v, |(D.z v).firstMoment| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists _ (hI.hlab v) hε
    obtain ⟨E, hE⟩ := hI.submoduleZMod_7 P hP
    have hd := hQ E hE
    have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hI.hω hP
    have hm := (w.polynomialIdentityIdentity_4 errInProof_14 (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.realInProof_4 P hP
      have h2 := (logBound_104 hc hAddLeFoldl).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have hE1 : IsUniformLocal fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := zModToFunGt (i := ((none : Option (σ₀ ⊕ σ₁)), divisorsImage.τ)) (j := (some (.inr divisorsImage.j), divisorsImage.τ))
      (by simp) hE1 ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have mkRep := PairMemDomUpperData.valueEqZero_71 w.derivationInProof P h7 (fun α => hI.hb α) hU
    have hab := (L2Filtration.subLeDist_2 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).firstMoment| = |(D.z v).firstMoment - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ mkRep
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))) filterInProof_54
  calc |∑ v, (D.z v).firstMoment| ≤ ∑ v, |(D.z v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => hvImpl v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
