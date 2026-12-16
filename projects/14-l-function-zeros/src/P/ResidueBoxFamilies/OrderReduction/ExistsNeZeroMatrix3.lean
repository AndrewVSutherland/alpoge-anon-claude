module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul
public import P.ResidueBoxFamilies.OrderReduction.LogBound3
public import P.ResidueBoxFamilies.OrderReduction.LogLePow
public import P.ResidueBoxFamilies.OrderReduction.ExistsLamOrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroLo
public import P.ResidueBoxFamilies.OrderReduction.FamBoxBound
public import P.ResidueBoxFamilies.OrderReduction.PtIdentity
public import P.ResidueBoxFamilies.OrderReduction.FamBoxLeSqrt
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2
public import P.ResidueBoxFamilies.BoxPlaceSplittings.RestrictLeM
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.RCeilPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem hLeMul_3 {σ : Type} {P : σ → MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).SubringLamCondition m k₀ k₁) :
    ∀ α j μ, ofApply h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ hNeInProof
  simp only [ofApply, MatrixInProof.of_applyInProof] at hNeInProof
  split_ifs at hNeInProof with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ hNeInProof
    have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos formHeightInProof_9.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp formHeightInProof_9).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl hNeInProof

theorem matrixIdentity_22 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) (α : σ) : e.matrixInProof_10 1 Q α = Q α := by
  unfold InjectiveElimCondition.matrixInProof_10
  split <;> simp

theorem lamEqInr_2 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : rInProof_4) :
    ofApply h η (matrixInProof_148 e h η lam A f) (e (Sum.inr i)) = ofApply h η (matrixInProof_118 A f) (e (Sum.inr i)) := by
  funext j μ
  simp [ofApply, matrixInProof_148, InjectiveElimCondition.matrixInProof_254, MatrixInProof.of_applyInProof]

theorem addBound_498 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : radius x ≤ d + radius x' := by
  rw [← ResidueFamilyEstimates.NeZeroMeasureTheoryTheory.distIdentity_91 x, ← ResidueFamilyEstimates.NeZeroMeasureTheoryTheory.distIdentity_91 x']
  linarith [dist_triangle x x' 0]

theorem coefficientNormHcoordEachLe {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have coefficientNormInProof : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) coefficientNormInProof
  clear coefficientNormInProof
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) hcoordEach_2
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hcoordEach_2 (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hcoordEach_2) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; ring_nf
  have ht0Impl : 0 < t := lt_of_lt_of_le hT0Impl ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) hT0Impl ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 hT0Impl.le)

theorem coefficientNormLeTransLe_3 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : ResidueFamilyEstimates.oneInProof sc 4 ≤ o₁ sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ ResidueFamilyEstimates.oneInProof
  exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)

theorem sqrtBound_56 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * ResidueFamilyEstimates.oneInProof sc 1 ≤ o₁ sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ ResidueFamilyEstimates.oneInProof
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg hT0Impl.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add hT0Impl _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)

theorem mulBoundInProof_476 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {M t : ℝ} (hM0Impl : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have hPowLeH_2 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have ht0Impl : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ ht0Impl hT0Impl]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hPowLeH_2 (sq_nonneg sc.T)]
    linarith
  exact h1.trans (coefficientNormHcoordEachLe hT le_rfl)

theorem existsNeZeroMatrix_14 (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AlgNumberFieldDegPadicValNatData a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.matrixInProof_10 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (ofApply h η (matrixInProof_118 A f) α)), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      ∀ X : MixedSampleSpace → Box (e.matrixInProof_10 a q), IsUniformLocal X →
        radius ((e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X) ≤
          Real.sqrt (∑ α, rangeIoi sc.n (ofApply h η (matrixInProof_148 e h η lam A f) α)
            (ofApply h η (matrixInProof_148 e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨cW, hW⟩ := PowLePowIffLeftCardCongrTheory.existsNeZero hS
  obtain ⟨cBImpl, hB⟩ := LoRpowNegOneTheory.existsNeZeroLo hS
  obtain ⟨cF, hF⟩ := HRRTheory.logLePow_34
  obtain ⟨countablePolynomial, primeInProof_32⟩ := HNcardCoeUnitOfCoprimeTheory.existsLamOrderReductionHypotheses
  obtain ⟨cS, hSet⟩ := EtaleCoordinatesGenusCondition.logBound_248 (cW + cBImpl + 4)
  refine ⟨cS + 2 * (cW + cBImpl + 4) + 2 * cF + countablePolynomial + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT hMBound_6
    hSup hP hR1 hR2Impl _ _ _ _ hPowEqLeSelfPow_4 hLogEqBy_11 hMulIdentity_61 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (cW + cBImpl + 4) + 2 * cF + countablePolynomial + 4 with hC
  letI : Fintype rInProof_4 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := hH.subfieldIdentity_2
  have hPowLeH_2 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hByIdentity.1
  have hLogIdentity_35 : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) hByIdentity.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have hLeTransIdentity_103 : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hLeTransIdentity_103
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg hLeTransIdentity_103
  have hC0Impl : C ≠ 0 := by omega
  have hclImpl : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hLogBound_37
  have hMaxIdentity : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ hLeTransIdentity_103 hn).trans htT
  have tendstoFilter_6 : sc.T ≤ (t : ℝ) := (le_self_pow₀ hLeTransIdentity_103 hC0Impl).trans htT
  have ht1Impl : (1 : ℝ) ≤ t := hLeTransIdentity_103.trans tendstoFilter_6
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hLeTransIdentity_103) hE.maxBound
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl hLeTransIdentity_103
  have hMulEqLeSelfPow_5 : h * sc.T ≤ sc.G := (le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe hC0Impl).trans hE.hPowBound_5
  have hIndepGt : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left hT0Impl.le hh1Impl) hMulEqLeSelfPow_5
  have hG1Impl : (1 : ℝ) ≤ sc.G := hLeTransIdentity_103.trans hIndepGt
  have hG0Impl : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := hE.hCardLePow.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hLeTransIdentity_103 (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have hk0Impl : 0 < k := by have := hH.powLeCur; omega
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, hk0Impl⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, hk0Impl⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have hMulIdentity_166 : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.submoduleMatrixBound.trans (Real.rpow_le_rpow_of_exponent_le hLeTransIdentity_103 (by norm_num))
  obtain ⟨wi', hWi_2⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have hWiEqLeFloor : ∀ v, ν v ≤ wi' := fun v => by rw [hWi_2]; exact Int.le_floor.2 (hH.nodes v).2
  have hWiEqLeTrans : 1 ≤ wi' := le_trans (hH.nodes ⟨0, hk0Impl⟩).1 (hWiEqLeFloor _)
  have hWiEqFloorLe : (wi' : ℝ) ≤ Hn := by rw [hWi_2]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have realInProof_43 : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast hWiEqLeTrans
    rw [hs]; push_cast; linarith
  have hPowIdentity_397 : GcdCondition ν (s, 1) := ⟨by simp, fun v => by have := hWiEqLeFloor v; show s - ν v * 1 ≠ 0; omega⟩
  have hfl1 : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hLeTransIdentity_103 (by norm_num))
    exact_mod_cast this
  have hPowEqLeAddOfNonnegRight : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, hAevalGtElim, hHIdentity, -, invLeInv, hExpLeMul_5, hCS, hLogEqMulLeMulOfNonnegLeft, hWi_3⟩ :=
    hSet (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (hPowEqLeSelfPow_4 α).1; have := hclImpl cS (by omega); linarith) hLogEqBy_11
      (fun α => by have := hMulIdentity_61 α; have := hclImpl cS (by omega); linarith) hUT hOneLeHn
  haveI := hAevalGtElim
  have hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (Q α) (ofApply h η (matrixInProof_118 A f) α) := fun α => Classical.choice (hWi_3 α)
  have hPowIdentity_687 : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.wLeV hT0Impl.le).trans hMulEqLeSelfPow_5
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 hG0Impl
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) hG0Impl) hT0Impl.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ hG1Impl hn
      _ ≤ sc.ω.Λ := hE.hPowBound_16
  have hZImpl : IsUniformLocal fun o => e.ex a wi (X o) := comapGt (e.bijectiveBijectiveIffInjectiveAnd hH.completionIdentityGt wi) X hX
  have c1 := PiEquivPiSubtypeProdSqrtMulTheory.famBoxBound (w := w) hH.completionIdentityGt hH.leSupMemUnivLe hP.1 hP.2.1 hOneLeHn hH.powBoundInProof_9 hH.completionIdentity hH.hPowEqLog_2
    hH.hValueNonneg_7 hH.inj t R'' (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) X hX
  have hGcdConditionEqBy : GcdCondition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := PowLeftInjInjectiveTheory.ptIdentity hH.inj hGcdConditionEqBy hPowIdentity_397 t R''
    (fun v => e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (fun o => e.ex a wi (X o)) hZImpl
  have valuationAlgebraMap_5 : ∀ v, CondSuccCondition (e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
      (BoxTileEstimates.subInProof_30 e (fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (cW + cBImpl + 4) (by omega) w sc g invLeInv hExpLeMul_5 e _ m 0 k₁.toNat 5 q Q _ hCS hMatrixIdentity_15 ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 hPowEqLeAddOfNonnegRight hH.powBoundInProof_9 hH.completionIdentity hH.hPowEqLog_2 hH.hValueNonneg_7
  have c3Impl := RCeilPosTheory.addBound_498 (FamilyOperations.CondSuccCondition.aevalEqAlgebraMap hH.inj hPowIdentity_397 hk0Impl hH.valuePos_5 R'' valuationAlgebraMap_5 _ hZImpl)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := Box Q) (fun o => e.ex a wi (X o)) hZImpl
  have hBZ : IsUniformLocal (pairVariables B' fun o => e.ex a wi (X o)) := RenamingSupportSingleSubsetTheory.submoduleHA hB'
  have ofNatCond := hB (cW + cBImpl + 4) (by omega) w sc g invLeInv hExpLeMul_5 e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (hLeMul_3 (by linarith) hH.hValuePos_2 hH.hValueNonneg_14 hH.ratio hH.ok) le_rfl (by linarith) hMatrixIdentity_15 ν hH.inj hH.powLeCur hMulIdentity_166
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (hMaxIdentity _ (by omega)) hH.wLeV (by rw [← hH.univIdentity]; linarith [hH.powBoundInProof_15]) (hPowIdentity_687 _ (by omega)) R'' hR1 hR2Impl
    s hPowIdentity_397 (by rw [abs_le]; constructor <;> linarith) B' _ hBZ
  have hLeRflIdentity_7 : e.SignIdentityWittVectorCondition 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.matrixInProof_10 1 Q α) := fun α => ⟨by rw [matrixIdentity_22]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.matrixInProof_10 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := Box (e.matrixInProof_10 1 Q)) X hX
  have hX' : IsUniformLocal V := comapGt FamilyOperations.toFunInvFunMap (fun o => (X o, V o)) hV
  have J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 1 Q α) (ofApply h η (matrixInProof_148 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (lamInProof_21 hH α)).1 (e.matrixInProof_10 1 Q α) (by rw [matrixIdentity_22]; exact (hLogEqMulLeMulOfNonnegLeft α).1)
      (by rw [matrixIdentity_22]; linarith [(hLogEqMulLeMulOfNonnegLeft α).2.1]))
  have famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (lamInProof_21 hH (e.lo π))).1 (Q (e.lo π)) (hLogEqMulLeMulOfNonnegLeft _).1
      (by linarith [(hLogEqMulLeMulOfNonnegLeft (e.lo π)).2.1]))
  have expInProof_149 : OrderReductionHypotheses sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with completionIdentityGt := ⟨le_rfl, fun _ => one_dvd _⟩, leSupMemUnivLe := by norm_num }
  have hP1 : AlgNumberFieldDegPadicValNatData 1 ν Hn wi' := ⟨by omega, hWiEqFloorLe, fun v => by have := hWiEqLeFloor v; push_cast; omega⟩
  have hprime := primeInProof_32 (w := w) expInProof_149 (hE.mono (by omega)) hMBound_6 (hMaxIdentity countablePolynomial (by omega)) hP1
  have logInProof_149 : sc.T ^ 4 ≤ (g.β * sc.T) ^ (cW + cBImpl + 4) := by
    rw [hHIdentity]
    exact (pow_le_pow_right₀ hLeTransIdentity_103 (by omega)).trans
      (pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hh1Impl) _)
  have boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.tilesInProof π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (cW + cBImpl + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul hPowEqLeAddOfNonnegRight logInProof_149 (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have hnnInProof : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have realInProof_49 : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) hG1Impl
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have coefficientNormInProof_5 : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (hPowLeH_2.trans hIndepGt)).trans
        (le_self_pow₀ hG1Impl (by norm_num))
    have sumFinsuppEquivProdFinsuppInProof_2 : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left coefficientNormInProof_5 (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (hLogLePow_14.trans hIndepGt)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA hG0Impl
      _ ≤ t * sc.G ^ 5 := sumFinsuppEquivProdFinsuppInProof_2
      _ ≤ R'' := by linarith
  have hnfImpl := hF (w := w) e hLeRflIdentity_7 (by norm_num) hByIdentity hE.hCardLePow hH.inj hH.powLeCur hMulIdentity_166 hH.nodes wi' (by omega) hWiEqFloorLe
    (fun v => by have := hWiEqLeFloor v; push_cast; omega) hH.hLogLePow_7 boxInProof_31 t (by exact_mod_cast ht1Impl) (hPowIdentity_687 cF (by omega))
    R'' hnnInProof (st := ofApply h η (matrixInProof_118 A f)) (st' := ofApply h η (matrixInProof_148 e h η lam A f))
    (lamEqInr_2 e h η lam A f) hMatrixIdentity_15 J' famZMod_32 (Θ * Real.sqrt η / 2) hprime
    (hE.addLeLog.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ hLeTransIdentity_103 (by omega))))
  have hIsFieldEqBy := hnfImpl V hX'
  have hWiIdentity : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [hWiIdentity] at hIsFieldEqBy
  have hstar : dist ((aevalEqAlgebraMap hH.inj (s, 1) t R'' fun v => BoxTileEstimates.famBox e (fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((RangeEqTopOfSurjectiveEvalAddTheory.famBox_6 e hLeRflIdentity_7 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (ResidueFamilyEstimates.oneInProof sc 1 + 30 / t) := hIsFieldEqBy
  have hWiIdentity_2 : IsUniformLocal fun o => e.ex 1 wi' (V o) := comapGt (e.bijectiveBijectiveIffInjectiveAnd hLeRflIdentity_7 wi') V hX'
  have hAdd : IsUniformLocal fun o => zMod_2 (B' o) (e.ex a wi (X o)) :=
    comapGt BoxTileEstimates.boxGtZMod (pairVariables B' fun o => e.ex a wi (X o)) hBZ
  have ofNatCond_2 := FamilyOperations.hXEqvEq
    (aevalEqAlgebraMap hH.inj (s, 1) t R'' fun v => BoxTileEstimates.famBox e (fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)) _ _ hAdd hWiIdentity_2
  have dvdRflAlg := RCeilPosTheory.addBound_498 hstar
  have dvdRflMk := ModOneStTheory.famBoxLeSqrt e hLeRflIdentity_7 hByIdentity hE.hCardLePow J' famZMod_32 V hX'
  have hPowBound_76 : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.logBound_22]
  have hM0Impl : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have hValueNeZero_24 : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPowBound_76
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have hONonneg_2 : 0 ≤ o₁ sc := Real.rpow_nonneg hT0Impl.le _
  have hValueNonneg_21 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hLeReflIdentity_4 := coefficientNormHcoordEachLe hByIdentity (le_refl sc.T)
  have hWi := coefficientNormHcoordEachLe hByIdentity tendstoFilter_6
  have resInProof_23 := coefficientNormLeTransLe_3 hByIdentity
  have hSqrtBoundIdentity := sqrtBound_56 hByIdentity hM1 hE.hCardLePow
  have hMulBoundIdentity_22 := mulBoundInProof_476 hByIdentity hM0Impl hLogLePow_14 (hMaxIdentity 3 (by omega))
  have hPowBound_74 : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) hMulBoundIdentity_22
  have hPowEqLeSelfPow_13 : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) hC0Impl
  have f1 := mul_le_mul_of_nonneg_right hValueNeZero_24 hH.hValueNonneg_7
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLeReflIdentity_4 (by linarith)
  have f3Impl := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) hValueNonneg_21) (by norm_num)) hONonneg_2)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have f4 := mul_le_mul_of_nonneg_left hPowBound_74 hS0
  have f5 : (Fintype.card σ : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * ResidueFamilyEstimates.oneInProof sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * ResidueFamilyEstimates.oneInProof sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt hM0Impl]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSqrtBoundIdentity hS0
  have pairIdentity_2 : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := hMulBoundIdentity_22
  have valueEqZero_24 : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left hONonneg_2 hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.hValueNonneg_7 hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg hValueNonneg_21 hS0)
  have continuousLinearMapInProof := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hONonneg_2 hS0)
  linarith

end ArtinLSeries.BoxShearEstimates.RCeilPosTheory
