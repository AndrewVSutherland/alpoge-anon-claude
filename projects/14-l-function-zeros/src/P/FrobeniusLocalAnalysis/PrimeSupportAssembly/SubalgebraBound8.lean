module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.GaloisResidueFamilies.RationalApproximationBounds.DistLeCard3
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ScMulDivCancelRightTheory

theorem polyEqToNat {K s : ℕ} {ψ : ℕ → ℕ} {η β₀ t : ℝ} (hη : 0 < η)
    (hs : (s : ℝ) * η + β₀ ≤ K * η) (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    polyInProof η (fun j => (ψ j : ℝ)) s (((K : ℝ) - t) * η) = (toNatInProof_2 K s ψ (⌈t⌉ - 1) : ℝ) := by
  have hk1Impl : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
    have := Int.ceil_lt_add_one t
    push_cast
    linarith
  have hk2Impl : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by
    have := Int.le_ceil t
    push_cast
    linarith
  set k : ℤ := ⌈t⌉ - 1 with hk
  have hargImpl : (((K : ℝ) - t) * η - s * η) / η = (K : ℝ) - t - s := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hη.ne']
  unfold polyInProof toNatInProof_2
  split_ifs with h1 h2 h2
  · rw [hargImpl]
    have hm0 : 0 ≤ (K : ℤ) - 1 - s - k := by omega
    have hMultiplicityEqBy : ((((K : ℤ) - 1 - s - k).toNat : ℕ) : ℝ) = (K : ℝ) - 1 - s - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      push_cast
      ring
    have hfl : ⌊(K : ℝ) - t - s⌋₊ = ((K : ℤ) - 1 - s - k).toNat := by
      have hAlgebraMapIdentity_71 : (0 : ℝ) ≤ (K : ℝ) - 1 - s - k := by
        have := (Int.cast_le (R := ℝ)).mpr hm0
        push_cast at this
        linarith
      rw [Nat.floor_eq_iff (by linarith)]
      rw [hMultiplicityEqBy]
      constructor <;> linarith
    rw [hfl]
  · have htsImpl : t ≤ (K : ℝ) - s := by
      have := (mul_le_mul_iff_of_pos_right hη).mp (by linarith [h1] : (s : ℝ) * η ≤ ((K : ℝ) - t) * η)
      linarith
    have hValueEqZero_15 : (k : ℝ) < (K : ℝ) - s := by linarith
    have hRingHomIdentity_3 : k < (K : ℤ) - s := by exact_mod_cast hValueEqZero_15
    have hScInProof_27 : k < 0 := by omega
    have hScIdentity_16 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hpos : 0 ≤ (K : ℝ) - t - s := by linarith
    have hψ : ψ ⌊(((K : ℝ) - t) * η - s * η) / η⌋₊ = 0 := by
      apply hz
      rw [hargImpl]
      have hlt := Nat.lt_floor_add_one ((K : ℝ) - t - s)
      have : ((K : ℝ) - s) * η < ((⌊(K : ℝ) - t - s⌋₊ : ℝ) + 1) * η :=
        (mul_lt_mul_iff_of_pos_right hη).mpr (by linarith)
      nlinarith
    simp [hψ]
  · exfalso
    apply h1
    have hRingHomIdentity_3 : k + 1 ≤ (K : ℤ) - s := by omega
    have hValueEqZero_15 : (k : ℝ) + 1 ≤ (K : ℝ) - s := by exact_mod_cast hRingHomIdentity_3
    nlinarith
  · simp

theorem matrixEqLog_7 {K s : ℕ} {ψ : ℕ → ℕ} {h η x β₀ : ℝ} (hh : 0 < h) (hx : 0 < x) (hη : 0 < η)
    (hK : (K : ℝ) * η = Real.log x) (hs : (s : ℝ) * η + β₀ ≤ Real.log x)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K s ψ)) h η = logInProof_63 (h * x) (polyInProof η (fun j => (ψ j : ℝ)) s) := by
  funext j μ
  unfold MatrixInProof.of_applyInProof logInProof_63 MatrixInProof.matrixInProof_42
  by_cases hμ : 0 < μ
  · have hu : Real.log (h * x / μ) = ((K : ℝ) - Real.log (μ / h) / η) * η := by
      have e : h * x / μ = x / (μ / h) := by field_simp
      rw [e, Real.log_div hx.ne' (div_pos hμ hh).ne', sub_mul, hK, div_mul_cancel₀ _ hη.ne']
    rw [hu, polyEqToNat hη (by rw [hK]; exact hs) hz]
    simp only [hμ, true_and, if_true, Nat.cast_lt]
  · simp [hμ]

theorem pderivIdentityIdentity {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q]
    {a b : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (e : a = b) (J : w.MulSemiringActionCarrier sc q a) (X : MixedSampleSpace → expIdentity w.D q) :
    w.pderivIdentity (e ▸ J : w.MulSemiringActionCarrier sc q b) X = w.pderivIdentity J X := by
  subst e
  rfl

theorem coordGt {N D : Type} [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]
    (X : N → MixedSampleSpace → expIdentity D q) (hX : IsUniformLocal fun o ν => X ν o) (ν : N) : IsUniformLocal (X ν) := by
  have h₁ := ArtinLSeries.FamilyOperations.comapGt
    (ArtinLSeries.FamilyOperations.uniqueApplySymmApply (Equiv.piSplitAt ν (fun _ => expIdentity D q))) _ hX
  exact ArtinLSeries.FamilyOperations.comapGt ArtinLSeries.FamilyOperations.toFunInvFunMap_2 _ h₁

theorem subalgebraBound_15 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    haveI := subalgebraInProof.neZeroInProof
    ∀ X : Fin subalgebraInProof.N → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q, IsUniformLocal (fun o ν => X ν o) → ∀ ν : Fin subalgebraInProof.N,
      dist (subalgebraInProof.w.pderivIdentity (subalgebraInProof.J ν) (X ν)) (R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inl ν))) subalgebraInProof.q (X ν)) ≤
        R.sc'.e * R.sc'.T ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ 3, fun subalgebraInProof R hx => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  intro X hX ν
  obtain ⟨-, -, -, initInProof_2, hAdm, -⟩ := hx₁ subalgebraInProof R (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hTBound_2 := subalgebraInProof.sc.tEqLeSelfPowLe
  have hc1 : 1 ≤ c := le_trans R.hOneLeCH R.hCHLeC
  have isPreconnectedInProof_12 : 1 ≤ subalgebraInProof.sc.T ^ c := one_le_pow₀ (by linarith)
  have hh1Impl : 1 ≤ subalgebraInProof.h := le_trans isPreconnectedInProof_12 subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hMulBound_31 : (fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 subalgebraInProof.K (subalgebraInProof.start ν) (subalgebraInProof.ψ ν τ'))) subalgebraInProof.h subalgebraInProof.η) =
      logInProof_24 subalgebraInProof.a₀ (R.S (.inl ν)) := by
    funext τ
    exact matrixEqLog_7 (by linarith) hx0 hη subalgebraInProof.valuationIdentityIdentity_5 (subalgebraInProof.powBoundInProof_61 ν) (fun j hj => subalgebraInProof.ψ_zero ν τ j hj)
  have differentiableOnEqExp : 1 ≤ Real.log subalgebraInProof.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm : subalgebraInProof.sc.n ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]
    unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5
    exact Nat.ceil_mono (le_mul_of_one_le_right hx0.le (one_le_pow₀ differentiableOnEqExp))
  have hd : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.sc.τ * R.sc'.lo := by
    rw [R.hScEqSubalgebra]
    have hD := subalgebraInProof.w.cardLeAlgebraMap
    have hD1 : (1 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := by exact_mod_cast subalgebraInProof.w.cardPos
    have hAlgebraMapLeT : subalgebraInProof.w.algebraMapInProof ≤ subalgebraInProof.w.algebraMapInProof ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have hLogLeLx := Real.log_le_sub_one_of_pos hx0
    have hxTImpl : subalgebraInProof.x ≤ subalgebraInProof.sc.T :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) subalgebraInProof.isDedekindDomainNeIsIntegral.tEqLeSelfPowLe
    have hhT : 1 ≤ subalgebraInProof.h * subalgebraInProof.sc.T := by nlinarith
    have hlo : subalgebraInProof.h * subalgebraInProof.sc.T ≤ subalgebraInProof.sc.lo :=
      le_trans (le_self_pow₀ hhT (by omega)) subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2
    have hτ := subalgebraInProof.isDedekindDomainNeIsIntegral.hMulBound_14
    have hprodImpl : 100 * subalgebraInProof.sc.T ^ 2 ≤ subalgebraInProof.sc.τ * subalgebraInProof.sc.lo := by
      have e : 100 * subalgebraInProof.sc.T ^ 2 = 100 * subalgebraInProof.sc.T * subalgebraInProof.h⁻¹ * (subalgebraInProof.h * subalgebraInProof.sc.T) := by
        field_simp
      rw [e]
      exact mul_le_mul hτ hlo (by linarith) subalgebraInProof.sc.valuePos_2.le
    nlinarith [subalgebraInProof.isDedekindDomainNeIsIntegral.algebraMapLeS]
  have key := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_29 R.ℛ (tEq := subalgebraInProof.sc) R.hScEqSubalgebra_2.symm R.hScEqSubalgebra.symm R.Y'_eq.symm hm R.addLeLog hd
    (hMulBound_31 ▸ subalgebraInProof.J ν : subalgebraInProof.w.MulSemiringActionCarrier subalgebraInProof.sc subalgebraInProof.q (logInProof_24 subalgebraInProof.a₀ (R.S (.inl ν)))) (by have := R.hMatrixBound_6; omega)
    (initInProof_2 (.inl ν)) hAdm (coordGt X hX ν)
  rwa [pderivIdentityIdentity] at key

end ScMulDivCancelRightTheory

end ArtinLSeries
