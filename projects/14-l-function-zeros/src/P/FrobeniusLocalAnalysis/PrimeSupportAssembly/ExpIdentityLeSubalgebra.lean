module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant7
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound9
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

theorem expIdentityLeSubalgebra_2 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
    ∃ z : subalgebraInProof.w.W.M.F, subalgebraInProof.w.IsRat z (R.Z ^ 2) (subalgebraInProof.I * subalgebraInProof.h / 4) ∧ dist z (subalgebraInProof_116 R X) ≤ subalgebraInProof.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := E'EqCeilMonoTheory.gamPrimitiveElementConstant_5 hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun subalgebraInProof R hx X Xb hJU => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  have hcol := hx₁ subalgebraInProof R (le_trans (le_max_left _ _) hx) X Xb hJU
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ subalgebraInProof.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.hANonneg
  have hk0Impl : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg hk0Impl] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hpc : (R.evalIdentity_12 : ℝ) ≤ 2 * k * subalgebraInProof.x + 4 := R.submoduleInProof_27 hk0Impl hx1 R.hSubalgebraBound
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hPowEqOneLeRpow : (1 : ℝ) ≤ subalgebraInProof.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : subalgebraInProof.x ^ (a + 1) = subalgebraInProof.x ^ a * subalgebraInProof.x := Real.rpow_add_one hx0.ne' a
  have hN : ((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) ≤ K * subalgebraInProof.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.evalIdentity_12 : ℝ) ≤ (2 * k + 4) * subalgebraInProof.x := by nlinarith
    have h1 := mul_le_mul subalgebraInProof.bMembership_3 hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ subalgebraInProof.x ^ a * subalgebraInProof.x := one_le_mul_of_one_le_of_one_le hPowEqOneLeRpow hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ subalgebraInProof.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have hq0Impl : subalgebraInProof.x ^ k ≤ (R.q₀ : ℝ) := R.hSubalgebraBound_2
    have hq1Impl : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 hk0Impl) hq0Impl
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have hqqImpl : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ hq1Impl hg
    calc subalgebraInProof.x ^ (4 * (a + 30) + k) = subalgebraInProof.x ^ (4 * (a + 30)) * subalgebraInProof.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact hq0Impl.trans hqqImpl
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.hCardLeZ
  have hS : ((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) * (subalgebraInProof.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * subalgebraInProof.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : subalgebraInProof.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * subalgebraInProof.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) * (subalgebraInProof.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * subalgebraInProof.x ^ (a + 1)) * (3 * subalgebraInProof.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (subalgebraInProof.x ^ ((a + 12) * (cH + 1)) * subalgebraInProof.x ^ (a + 1)) := by ring
  have hE1 : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have hPowEqLeRfl : 2 * (((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) * (subalgebraInProof.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) * (subalgebraInProof.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * subalgebraInProof.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ subalgebraInProof.x * subalgebraInProof.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = subalgebraInProof.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ subalgebraInProof.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 hE1
      _ ≤ R.Z := hTensorProductEqAlgebraMap
  have hZBound_4 : (100 : ℝ) ≤ R.Z := R.hZBound
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((subalgebraInProof.I * R.evalIdentity_12 + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := subalgebraInProof.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with hSdef
  set B₁ : ℝ := subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := subalgebraInProof.x ^ (-(2 * a + 20)) with he₀
  have hSubalgebraIdentity_40 : R.Z ^ 100 ≤ subalgebraInProof.h :=
    le_trans (pow_le_pow_right₀ hZ1 (by omega : 100 ≤ 10 * (gam_2 + primitiveElementConstantImpl) + 100)) R.hGamLeSubalgebra
  have listHeightLog : 0 ≤ subalgebraInProof.h := le_trans (pow_nonneg (by linarith) _) hSubalgebraIdentity_40
  have hLieSubalgebraIdentity : 16 * R.Z ^ 4 ≤ subalgebraInProof.h := by
    have hPowEqLeTrans_36 : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ hZ1 (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right hPowEqLeTrans_36 (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have inlInr : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have hNS : N' ≤ S := le_mul_of_one_le_right inlInr (by linarith)
  have hSLeZ : S ≤ R.Z := by linarith
  have hOneLeC_2 : (1 : ℝ) ≤ subalgebraInProof.w.algebraMapInProof := le_trans (by norm_num) subalgebraInProof.w.algebraMapInProof_5.hundred
  have hAlgebraMapLeZ : subalgebraInProof.w.algebraMapInProof ≤ R.Z := le_trans (le_self_pow₀ hOneLeC_2 (by norm_num)) R.algebraMapLeS
  have hxe : subalgebraInProof.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hTensorProductEqAlgebraMap
  have differentiableOnEqExp : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have hdivImpl : 2 * S / e₀ = 2 * S * subalgebraInProof.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [hdivImpl]
    have hpos : 0 < 2 * S * subalgebraInProof.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * subalgebraInProof.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul hPowEqLeRfl hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have hMonomialIdentity_2 : subalgebraInProof.w.algebraMapInProof * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have hSubalgebraEqMulNonneg_4 : 0 ≤ subalgebraInProof.w.algebraMapInProof * N' * S := mul_nonneg (mul_nonneg (by linarith) inlInr) hS0.le
    have hSubalgebraIdentity_64 : subalgebraInProof.w.algebraMapInProof * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul hAlgebraMapLeZ (hNS.trans hSLeZ) inlInr (by linarith)) hSLeZ hS0.le (by positivity)
    calc subalgebraInProof.w.algebraMapInProof * N' * S * Real.log (2 * S / e₀) ≤ subalgebraInProof.w.algebraMapInProof * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp hSubalgebraEqMulNonneg_4
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right hSubalgebraIdentity_64 (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ subalgebraInProof.h / 8 := by
    have hxm : subalgebraInProof.x ^ (a + 1) * subalgebraInProof.x ^ (-(10 * a + 70)) ≤ subalgebraInProof.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * subalgebraInProof.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * subalgebraInProof.x ^ (a + 1)) * (subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg listHeightLog (Real.rpow_nonneg hx0.le _))
      _ = subalgebraInProof.h * (K * (subalgebraInProof.x ^ (a + 1) * subalgebraInProof.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ subalgebraInProof.h * (K * subalgebraInProof.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) listHeightLog
      _ ≤ subalgebraInProof.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx listHeightLog
      _ = subalgebraInProof.h / 8 := by ring
  have hH : N' * B₁ + subalgebraInProof.w.algebraMapInProof * N' * S * Real.log (2 * S / e₀) ≤ subalgebraInProof.I * subalgebraInProof.h / 4 := by
    have : subalgebraInProof.h / 4 ≤ subalgebraInProof.I * subalgebraInProof.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have hRpowLeOneOfOneLeOfNonposIdentity : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hErrBound : 20 * N' * e₀ ≤ subalgebraInProof.x ^ (-12 : ℝ) := by
    have hSubalgebraEqRpowLeRpowOfExponentLe : subalgebraInProof.x ^ (a + 1) * subalgebraInProof.x ^ (-(2 * a + 20)) ≤ subalgebraInProof.x ^ (-12 : ℝ) * subalgebraInProof.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have memComplSingletonIff : 20 * K * subalgebraInProof.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ subalgebraInProof.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * subalgebraInProof.x ^ (a + 1)) * subalgebraInProof.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (subalgebraInProof.x ^ (a + 1) * subalgebraInProof.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (subalgebraInProof.x ^ (-12 : ℝ) * subalgebraInProof.x⁻¹) := mul_le_mul_of_nonneg_left hSubalgebraEqRpowLeRpowOfExponentLe (by positivity)
      _ = subalgebraInProof.x ^ (-12 : ℝ) * (20 * K * subalgebraInProof.x⁻¹) := by ring
      _ ≤ subalgebraInProof.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left memComplSingletonIff hx12
      _ = subalgebraInProof.x ^ (-12 : ℝ) := mul_one _
  have hSubalgebraEqBy_46 : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ subalgebraInProof.sc.ω.Λ := by
    intro V
    have hΛ := subalgebraInProof.sc.ω.hValuePos_5
    refine ⟨max 1 (|V| / subalgebraInProof.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / subalgebraInProof.sc.ω.Λ) := le_max_left _ _
    have hExpIdentity_2 : max 1 (|V| / subalgebraInProof.sc.ω.Λ) ≤ max 1 (|V| / subalgebraInProof.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have hVEqNatDegree : |V| ≤ subalgebraInProof.sc.ω.Λ * max 1 (|V| / subalgebraInProof.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / subalgebraInProof.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left hExpIdentity_2 hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := hSubalgebraEqBy_46 ((Fintype.card subalgebraInProof.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + subalgebraInProof.w.algebraMapInProof * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, hDistStrictBound⟩, -⟩ := subalgebraInProof.w.spanGtDist (Finset.univ : Finset (Fin subalgebraInProof.I × Fin R.evalIdentity_12))
    (N := subalgebraInProof.I * R.evalIdentity_12 + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi))) subalgebraInProof.q (X (.inr bi))) (fun _ => 1) subalgebraInProof.sc.ω
    subalgebraInProof.isDedekindDomainNeIsIntegral.thinInProof.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg listHeightLog (Real.rpow_nonneg hx0.le _)) he0 hRpowLeOneOfOneLeOfNonposIdentity he₁ hSdef hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (hPowEqLeRfl.trans (le_self_pow₀ hZ1 (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : subalgebraInProof_116 R X = boxSum Finset.univ fun bi : Fin subalgebraInProof.I × Fin R.evalIdentity_12 =>
      (1 : ℝ≥0) • R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi))) subalgebraInProof.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact hDistStrictBound.trans hErrBound

end IsGaloisScTheory

end ArtinLSeries

end
