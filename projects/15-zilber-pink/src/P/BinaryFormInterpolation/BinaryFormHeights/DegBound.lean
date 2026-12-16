module
public import P.BinaryFormInterpolation.BinaryFormHeights.SupportMonomialData
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemSub
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemLeDirectSum
public import P.BinaryFormInterpolation.BinaryFormHeights.DirectSumSubmodulesLeSum
public import P.BinaryFormInterpolation.BinaryFormHeights.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem degBoundInProof_4 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.SupportMonomialDataMatrixExtData k), E.subalgebraMvPolynomial (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.SubAntiAntitoneErrData E s W → ∀ n : ℤ,
      h.onePoint (subInProof_20 E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.onePoint ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.onePoint (subInProof_20 E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, hcomapImpl, carrierInProof_18⟩ := SubIsGaloisTheory.subalgebraIdentity_7 (h := h)
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set derivationInProof_6 : ℝ := Real.log (Fintype.card h.D) with hDBound
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) hLogIdentity_3.le
  have hD0 : 0 ≤ derivationInProof_6 := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * derivationInProof_6, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨subalgebraInProof_8, hinj, hN, monicInProof_33⟩ := carrierInProof_18 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have hOneLeSqrtIdentity : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have expInProof_149 : 1 ≤ E.H := E.one_le
  set Z := BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with hZImpl
  have hPointIdentity : h.W.IsStepGenerated Z := SubIsGaloisTheory.supportMonomial_9 fun p => (E.fin p.1).2 _
  have hSumIdentity_33 := submoduleSystemFin E s n (2 * ∑ v, s v + 1)
  have hSEqRange : h.W.IsStepGenerated ((subInProof_20 E s n (2 * ∑ v, s v + 1)).directSum Z) := SubIsGaloisTheory.directSumSubmodules_2 hSumIdentity_33 hPointIdentity
  have hSubmoduleSystemIdentity_5 : h.W.IsStepGenerated (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    SubIsGaloisTheory.submoduleSystemSub_13 (hW.word _)
  have hle := SubIsGaloisTheory.submoduleSystemLeDirectSum E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.logLeToF hSEqRange hSubmoduleSystemIdentity_5 hle subalgebraInProof_8 hinj hN1 hN
  rw [monicInProof_33, SubIsGaloisTheory.submoduleSystemIdentity_20 (by rw [hcard, Fintype.card_fin]) subalgebraInProof_8 hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have hDegIdentity_3 : h.onePoint ((subInProof_20 E s n (2 * ∑ v, s v + 1)).directSum Z) =
      h.onePoint (subInProof_20 E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.onePoint ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.directSumSubmodulesEqAdd_2 _ _ hSumIdentity_33 hPointIdentity, hZImpl, h.toExt.supportMonomialEqSum (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.onePoint ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.onePoint (subInProof_20 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.onePoint (subInProof_20 E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [hDegIdentity_3, hT] at hrel
  have hLogEqMulZero := SubIsGaloisTheory.directSumSubmodulesLeSum hk E hW n
  have hSubmoduleSystemIdentity : FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank (W (n + 2)) := by
    rw [FiniteMassSubmoduleSystem.subEqCard_2, hcard]
  have hΔ : 0 ≤ FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2)) :=
    sub_nonneg.2 (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have hc2Impl : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at hLogEqMulZero
  rw [hc2Impl] at hSubmoduleSystemIdentity hrel
  have coeffCondition_100 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast expInProof_149
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast hOneLeSqrtIdentity
  have hShape_2 : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have hLogBound_38 : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [hShape_2, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have hLamIdentityNonneg : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * lamBinEntropy (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : lamBinEntropy (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ lamBinEntropy (12 * ∑ v, s v) :=
      monotoneInProof_4 (by omega)
    have h2 : lamBinEntropy (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold lamBinEntropy
      push_cast
      ring_nf
    linarith
  have hLogEqBy_49 : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with hRoots_5
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with contDiffAtInProof_19
  set Δ : ℝ := FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2)) with hPeriodPairIdentity_2
  set logInProof_182 : ℝ := Real.log (24 * σ) with logInProof_185
  set lamIdentity : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with lamIdentityLog
  have hLe_53 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have hValueNonneg_25 : 0 ≤ ℓ := hLogIdentity_3.le.trans hLe_53
  have hNle : lamIdentity ≤ (a + 3) * σ * ℓ := by
    rw [hLogBound_38]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ hLogIdentity_3.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left hLe_53 ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 hValueNonneg_25)
    nlinarith
  have hprodImpl : (FiniteMassSubmoduleSystem.rank ((subInProof_20 E s n (2 * ∑ v, s v + 1)).directSum Z) -
      FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * lamIdentity ≤
      (4 * (a + 3) + 36 + 36 * derivationInProof_6) * σ ^ 2 * ℓ * Δ := by
    have hX : FiniteMassSubmoduleSystem.rank ((subInProof_20 E s n (2 * ∑ v, s v + 1)).directSum Z) -
        FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [hSubmoduleSystemIdentity, hPeriodPairIdentity_2]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) hValueNonneg_25
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) hValueNonneg_25) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX hLamIdentityNonneg
    have h2 : (3 * σ + 1) * Δ * lamIdentity ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left hNle (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * derivationInProof_6) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * derivationInProof_6 ≤ 36 * derivationInProof_6 * σ * logInProof_182 := by
    have h1 : 0 ≤ derivationInProof_6 * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ derivationInProof_6 * σ * (logInProof_182 - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * logInProof_182 := by
    have : 0 ≤ logInProof_182 := by linarith
    positivity
  linarith only [hrel, hprodImpl, hM1, hM2, hA]

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
