module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisReductionEstimates.UniformModularVariables.ResIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.PiCommSMulCommClassTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane

variable {K : Type} [Field K] (W : GaussianGeometry K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem spanLeCard_6 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω)
    (P : Nat.Primes) (siImpl : σ → ℝ≥0) (hsi : ∀ α, siImpl α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    radius (boxSum Finset.univ fun α => siImpl α • entropyFiltration W (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := submoduleGt_18 (Ω := Ω) (v := v) (P : ℕ) hX
  have hMatrixGt_2 : (boxSum Finset.univ fun α => siImpl α • entropyFiltration W (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α)))) =
      normLeBoundedContinuousFunction W (fun α => pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α))) siImpl := rfl
  have hsq : radius (normLeBoundedContinuousFunction W (fun α => pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α))) siImpl) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← matrixEqPow, matrixEqAdd W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have polynomialAeval_26 : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α))) ≤ T := by
      refine (logBound_3 (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast polynomialAeval_26
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have hT0Impl : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ siImpl α := (siImpl α).2
    have hs1 : (siImpl α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (siImpl α : ℝ) * siImpl α ≤ 1 := by nlinarith
    nlinarith
  rw [hMatrixGt_2]
  exact Real.le_sqrt_of_sq_le hsq

theorem distLeCard_19 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod (P : ℕ)} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) (siImpl : σ → ℝ≥0)
    (hsi : ∀ α, siImpl α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (hLe_55 : τ ≤ 1 / 4) (k : Fin n) (g : ↥mixedRenamingGroup)
    (hg : (∀ α, moveVar g (X α) = mvPolynomialPolynomial_2 (X α) fun ω => ((submoduleInProof_3 ω k α).val : ℤ)) ∧ moveVar g submoduleInProof_3 = submoduleInProof_3) :
    dist (g • boxSum Finset.univ fun α => siImpl α • entropyFiltration W (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α))))
      (boxSum Finset.univ fun α => siImpl α • entropyFiltration W (pairVariables (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3 (.inl (k, α)))
        (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3 (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * binEntropyBound (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨hXLeExp, hIsUnitEqBy, hIndep_12⟩ := indepIff.mp indepInProof_38
  obtain ⟨hOneStrictBound_4, hXI⟩ := iffCardSubmoduleIndep.mp hXLeExp
  set arithmeticRoth : σ → MixedSampleSpace → ℤ := fun α ω => ((submoduleInProof_3 ω k α).val : ℤ) with hAlgebraMapCoeff
  set Z : ∀ α, MixedSampleSpace → ZMod (P : ℕ) × ZMod (v α) := fun α => pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))))
    (submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))) with hZImpl
  set Z' : ∀ α, MixedSampleSpace → ZMod (P : ℕ) × ZMod (v α) := fun α => pairVariables (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3 (.inl (k, α)))
    (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3 (.inr α)) with hZ'
  have hIntegrableGt_2 := submoduleGt_12 indepInProof_38
  have hIZ : MutuallyIndependent fun α => pairVariables (Z α) (Z' α) := by
    refine LocSubmoduleCondition.locLoc hIntegrableGt_2 fun α => ?_
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : submoduleInProof_3 ω k α = submoduleInProof_3 ω' k α := congrFun h2 k
    simp only [hZImpl, hZ', hAlgebraMapCoeff, pairVariables, submoduleElimZMod, mvPolynomialPolynomial_2, submoduleInProof_2, lieLeNorm, submoduleZMod_21, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (hIZ.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (hIZ.1 α).comp Prod.snd
  have hgvImpl : g • (boxSum Finset.univ fun α => siImpl α • entropyFiltration W (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α)))) =
      normLeBoundedContinuousFunction W Z siImpl := by
    rw [spanIdentity_2]
    unfold normLeBoundedContinuousFunction
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, locIdentity g ((submoduleGt_18 (Ω := Ω) (v := v) (P : ℕ) hXLeExp).1 α)]
    congr 2
    show pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (moveVar g (X α)))) (submoduleZMod_21 (Ω α) (v α) (moveVar g (X α))) = _
    rw [hg.1 α]
  rw [hgvImpl]
  have hd := distBound_105 W hK hIZ hL hL' siImpl
  have polynomialAeval_26 : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have mvPowerSeriesPderiv : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero mvPowerSeriesPderiv⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (entropyFiltration W (Z α)) (entropyFiltration W (Z' α)) ≤ 2 * binEntropyBound (2 * τ) T := by
    intro α
    have overIndep_2 : Indep (X α) (arithmeticRoth α) :=
      Indep.mono hIndep_12 (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [hAlgebraMapCoeff, h])
    have hB := submoduleBound_31 (P := (P : ℕ)) (hOneStrictBound_4 α) (arithmeticRoth := arithmeticRoth α)
      (fun ω => ⟨by positivity, by simp only [hAlgebraMapCoeff]; exact_mod_cast (submoduleInProof_3 ω k α).val_lt⟩)
    have hC := zModBound_9 (hq α) (hOneStrictBound_4 α) overIndep_2 (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [hAlgebraMapCoeff]; exact_mod_cast (submoduleInProof_3 ω k α).val_lt⟩)
    have hpr : eventProbability (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [hZImpl, hZ', pairVariables, submoduleElimZMod, submoduleZMod_21, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [hAlgebraMapCoeff]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (polynomialAeval_26 α).2 (polynomialAeval_26 α).1
        linarith [hτ α]
    have differentiableOnEqExp : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have hValuationEqBy_15 : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (polynomialAeval_26 α).2
          have mvPowerSeriesPderiv : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr mvPowerSeriesPderiv
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact distLeMul_3 W (hL α) (hL' α) hpr (by linarith) differentiableOnEqExp
  have hφ : 0 ≤ 2 * binEntropyBound (2 * τ) T := by unfold binEntropyBound; positivity
  have hsq : dist (normLeBoundedContinuousFunction W Z siImpl) (normLeBoundedContinuousFunction W Z' siImpl) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * binEntropyBound (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * binEntropyBound (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * binEntropyBound (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ siImpl α := (siImpl α).2
    have hs1 : (siImpl α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have hd0Impl := dist_nonneg (x := entropyFiltration W (Z α)) (y := entropyFiltration W (Z' α))
    have h2 : dist (entropyFiltration W (Z α)) (entropyFiltration W (Z' α)) ^ 2 ≤ (2 * binEntropyBound (2 * τ) T) ^ 2 := pow_le_pow_left₀ hd0Impl (hper α) 2
    have : (siImpl α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (entropyFiltration W (Z α)) (entropyFiltration W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (normLeBoundedContinuousFunction W Z siImpl) (normLeBoundedContinuousFunction W Z' siImpl) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem spanEqSubmodule (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3))
    (siImpl : σ → ℝ≥0) (hsi : ∀ α, siImpl α ≤ 1) :
    boxSum Finset.univ (fun k : Fin n => boxSum Finset.univ fun α => siImpl α • entropyFiltration W (pairVariables (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inl (k, α)))
        (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inr α)))) ⊞₂
      normLeBoundedContinuousFunction W (submoduleElimZMod P n Ω v X submoduleInProof_3) (Sum.elim (fun p => 1 - siImpl p.2) fun α => (n : ℝ≥0) * (1 - siImpl α)) =
      normLeBoundedContinuousFunction W (submoduleElimZMod P n Ω v X submoduleInProof_3) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := submoduleInl hq indepInProof_38
  have hL := hI.1
  have pairInProof_27 : ∀ k α, siImpl α • entropyFiltration W (pairVariables (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inl (k, α))) (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inr α))) =
      normLeBoundedContinuousFunction W (submoduleElimZMod P n Ω v X submoduleInProof_3) (siImpl α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [singleIdentity_33 W hI hL (by simp), spanIdentitySmulApplyEq]
  simp_rw [pairInProof_27, spanEqSum W hK hI hL, ← addIdentity_48 W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem submoduleEqLog (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) :
    radius (normLeBoundedContinuousFunction W (submoduleElimZMod P n Ω v X submoduleInProof_3) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := submoduleInl hq indepInProof_38
  rw [← matrixEqPow, matrixEqAdd W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end ZeroFreeHalfPlane.PiCommSMulCommClassTheory
