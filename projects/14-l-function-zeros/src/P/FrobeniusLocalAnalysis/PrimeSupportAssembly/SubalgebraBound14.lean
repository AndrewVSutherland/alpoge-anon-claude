module
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IsRatLeDist
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLePrimes
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

namespace ResIsGaloisTheory

theorem logLeAdd_34 {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem logLeAdd_7 {y Z : ℝ} {k : ℕ} (hy : 0 < y) (hZImpl : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem logHeightBound_3 {Z ρ algebraMapInProof : ℝ} {k : ℕ} (hZImpl : 100 ≤ Z) (aevalInProof_85 : ρ ≤ Z) (hAlgebraMapNonneg : 0 ≤ algebraMapInProof) (hAlgebraMapLeZ : algebraMapInProof ≤ Z) :
    Z / ((24 * (algebraMapInProof + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have hZ0 : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left aevalInProof_85 hZ0
  have a2 : Z * ρ * (24 * (algebraMapInProof + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hZ0 hZ0) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (algebraMapInProof + 1) * Z ^ k) = Z * ρ * (24 * (algebraMapInProof + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem addBound_6 {Z ρ L₁ : ℝ} {k : ℕ} (hZImpl : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (kInProof : 0 ≤ ρ)
    (aevalInProof_85 : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (hValueNonneg_118 : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have hZ0 : 0 ≤ Z := by linarith
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul aevalInProof_85 a2 (by positivity) hZ0
  have hPowEqLeTrans_7 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have b1Impl : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have b2Impl : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b3Impl : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have b4Impl : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem logLePow_95 {N Z x algebraMapInProof δ e : ℝ} {k j : ℕ} (inlInr : 0 < N) (hN : N ≤ Z ^ 4) (hZImpl : 100 ≤ Z)
    (hx1 : 1 ≤ x) (hxZImpl : x ≤ Z) (hAlgebraMapNonneg : 0 ≤ algebraMapInProof) (hAlgebraMapLeZ : algebraMapInProof ≤ Z) (he : e = (24 * (algebraMapInProof + 1) * Z ^ k)⁻¹)
    (expInProof_159 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have hZ0 : 0 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (algebraMapInProof + 1) * Z ^ k := by positivity
  have hEPos : 0 < e := by rw [he]; positivity
  have hLtSuccIffIdentity_2 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ hZ1
    nlinarith
  have hValuationEqZeroLtIff : 0 < δ := lt_of_lt_of_le (by positivity) expInProof_159
  have hEvalIdentity_3 : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right hValuationEqZeroLtIff.le hLtSuccIffIdentity_2) (mul_le_of_le_one_left hEPos.le hδ1)
  have hExpEqInvLeOfInvLe : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) expInProof_159
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos hValuationEqZeroLtIff hEPos) hEvalIdentity_3
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (algebraMapInProof + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have c3Impl : 2 * N * (24 * (algebraMapInProof + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have ofNatCond : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left hxZImpl (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have mulLePow : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have valuationIdentity_8 : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have valueEqZero_18 := mul_le_mul_of_nonneg_right mulLePow valuationIdentity_8
    rw [d2] at d1
    rw [d3]
    linarith
  have ofNatCond_2 : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (algebraMapInProof + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (algebraMapInProof + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (algebraMapInProof + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left hExpEqInvLeOfInvLe p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right c3Impl (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right ofNatCond (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min hValuationEqZeroLtIff hEPos)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos ofNatCond_2
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := logLeAdd_7 (k := k + 7) (by positivity) hZ1 le_rfl
        have f2 := logLeAdd_34 hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem exceptionalLeLogHeight {Z x algebraMapInProof ρ N ℓ h : ℝ} {k j : ℕ} (hZImpl : 100 ≤ Z) (hx1 : 1 ≤ x) (hxZImpl : x ≤ Z) (hAlgebraMapNonneg : 0 ≤ algebraMapInProof)
    (hAlgebraMapLeZ : algebraMapInProof ≤ Z) (kInProof : 0 ≤ ρ) (aevalInProof_85 : ρ ≤ Z) (inlInr : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (algebraMapInProof * (Z + 1)) + 0 + 2 * algebraMapInProof * N * ℓ ≤ h / x := by
  have hZ0 : 0 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ hZ1
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (algebraMapInProof * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul aevalInProof_85 (mul_le_mul hAlgebraMapLeZ (by linarith) (by linarith) hZ0) (by positivity) hZ0
  have g2 : 2 * algebraMapInProof * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul hAlgebraMapLeZ hN inlInr hZ0
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have continuousLinearMapInProof : 2 * algebraMapInProof * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le hZ1 hP1
  have subgroupInProof_2 : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right hZ0 hP1
    have primrecGtUnpair : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) hZ1
    have wittVector : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have decayLog : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have liftExistsNatGe : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have w1Impl : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [w1Impl]
    exact mul_le_mul_of_nonneg_left subgroupInProof_2 (by positivity)
  have impLieMem : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have e7Impl : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have e8 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [e7Impl, e8]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have subDep_3 : Z ^ 7 * Z ^ j * x ≤ h := by
    have k1Impl : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left hxZImpl (by positivity)
    have k2Impl : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have k3 : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ hZ1 (by omega)
    linarith
  have hsum : ρ * (algebraMapInProof * (Z + 1)) + 0 + 2 * algebraMapInProof * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans subDep_3

theorem filterLeDist {algebraMapInProof T e δ' : ℝ} (hAlgebraMapNonneg : 0 ≤ algebraMapInProof) (hT : 0 < T) (he : e = (24 * (algebraMapInProof + 1) * T)⁻¹) (hEBound_4 : δ' ≤ e) :
    4 * (algebraMapInProof + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (algebraMapInProof + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (algebraMapInProof + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end ResIsGaloisTheory

theorem subalgebraBound_18 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ), IsUniformLocal V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (subalgebraInProof.x * (1 + Real.exp (R.Z ^ primitiveElementConstantImpl)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : subalgebraInProof.w.W.M.F, subalgebraInProof.w.IsRat y (R.Z ^ 20) (subalgebraInProof.h / subalgebraInProof.x) ∧ radius (polynomialIff y) ≤ δ ∧
      dist y (ρ • entropyFiltration subalgebraInProof.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨max 1 (21 * ((gam_2 : ℝ) + 9)), ?_⟩⟩
  intro subalgebraInProof R hx Γ _ V hV hVc ρ algebraMapInProof_148 aevalInProof_85 δ expInProof_159 hδ1
  have hx1 : 1 ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((gam_2 : ℝ) + 9) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hZBound_4 : 100 ≤ R.Z := R.hZBound
  have hZ1 : 1 ≤ R.Z := by linarith
  have hxZImpl : subalgebraInProof.x ≤ R.Z := by
    have h1 := R.hCardLeZ
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
    have hxa : subalgebraInProof.x ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.hANonneg])
    have hpos : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have hcTImpl : 21 * ((gam_2 : ℝ) + 9) ≤ R.Z := hxc.trans hxZImpl
  have hAlgebraMapEqHundred : 100 ≤ subalgebraInProof.w.algebraMapInProof := subalgebraInProof.w.algebraMapInProof_5.hundred
  have hAlgebraMapNonneg : 0 ≤ subalgebraInProof.w.algebraMapInProof := by linarith
  have hAlgebraMapLeZ : subalgebraInProof.w.algebraMapInProof ≤ R.Z := by
    have : subalgebraInProof.w.algebraMapInProof ≤ subalgebraInProof.w.algebraMapInProof ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.algebraMapLeS
  have hT : R.sc'.T = R.Z ^ gam_2 := R.hScEqGam
  have hLtOfLtOfLeIdentity : 0 < R.sc'.T := by rw [hT]; positivity
  have hBMembershipIdentity : (1 : ℝ) ≤ ρ := by exact_mod_cast algebraMapInProof_148
  have hDominantModulusEqLtOfLeOfNe : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (subalgebraInProof.w.algebraMapInProof + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have hMulEqMulNonneg_6 : e = (24 * (subalgebraInProof.w.algebraMapInProof + 1) * R.Z ^ gam_2)⁻¹ := by rw [he, hT]
  have hEPos : 0 < e := by rw [he]; positivity
  have hLtSuccIffIdentity_2 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have zModCastHom_3 : 1 ≤ 24 * (subalgebraInProof.w.algebraMapInProof + 1) := by linarith
    have coefficientNormInProof : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ hZ1
    exact one_le_mul_of_one_le_of_one_le zModCastHom_3 coefficientNormInProof
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have hDivPosIdentity_10 : 0 < δ₁ := by rw [hδ₁]; exact div_pos hEPos hDominantModulusEqLtOfLeOfNe
  have hByIdentity_526 : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self hEPos.le hBMembershipIdentity).trans hLtSuccIffIdentity_2
  have hH : ArithmeticProofFramework.ResidueGeometry.H V ≤ R.Z ^ 2 := by
    rw [ZeroFreeHalfPlane.logIdentity_4 hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ hZ1 (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLePrimes subalgebraInProof.w hV.1 hZ1 hDivPosIdentity_10 hByIdentity_526 hH
  have hGamEqBy_3 : R.Z / δ₁ ≤ R.Z ^ (gam_2 + 4) := by
    rw [hδ₁, hMulEqMulNonneg_6]
    exact ResIsGaloisTheory.logHeightBound_3 hZBound_4 aevalInProof_85 hAlgebraMapNonneg hAlgebraMapLeZ
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((gam_2 : ℝ) + 4) * R.Z := by
    have := ResIsGaloisTheory.logLeAdd_7 (div_pos (by linarith) hDivPosIdentity_10) hZ1 hGamEqBy_3
    push_cast at this
    linarith
  have hValueNonneg_118 : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hDivPosIdentity_10]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ hValueNonneg_118
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • entropyFiltration subalgebraInProof.w.W V) ≤ e := by
    rw [RadialMetricAction.distIdentity]
    calc (ρ : ℝ) * dist y₁ (entropyFiltration subalgebraInProof.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have memComplSingletonIff : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le hBMembershipIdentity (by linarith)
  have hValuationEqZeroLtIff : 0 < δ := lt_of_lt_of_le (by positivity) expInProof_159
  have hLtMinIdentity_3 : 0 < min δ e := lt_min hValuationEqZeroLtIff hEPos
  have hMinEqBy : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have coefficientNormInProof : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ hZ1
      have h4 : 4 ≤ 24 * (subalgebraInProof.w.algebraMapInProof + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (subalgebraInProof.w.algebraMapInProof + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (subalgebraInProof.w.algebraMapInProof + 1) := this
          _ ≤ 24 * (subalgebraInProof.w.algebraMapInProof + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) coefficientNormInProof
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : IsPolarToInvariants ((ρ • entropyFiltration subalgebraInProof.w.W V) ⊞₂ (0 : subalgebraInProof.w.W.M.F)) := by
    rw [RadialMetricAction.boxEqTop]
    exact (matrixCondition hV.1).smul ρ
  have hz : subalgebraInProof.w.IsRat (0 : subalgebraInProof.w.W.M.F) 1 0 := (Ext.IsRat.aevalIff : subalgebraInProof.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    isRatLeDist_7 subalgebraInProof.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le hLtMinIdentity_3 hMinEqBy
  rw [RadialMetricAction.boxEqTop] at hud
  have extInProof_11 := ResIsGaloisTheory.addBound_6 hZBound_4 hcTImpl hDominantModulusEqLtOfLeOfNe.le aevalInProof_85 hL₁ hValueNonneg_118
  have inlInr : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := ResIsGaloisTheory.logLePow_95 inlInr extInProof_11 hZBound_4 hx1 hxZImpl hAlgebraMapNonneg hAlgebraMapLeZ hMulEqMulNonneg_6 expInProof_159 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul hAlgebraMapLeZ extInProof_11 inlInr.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hZ1 (by norm_num)
    linarith
  · exact ResIsGaloisTheory.exceptionalLeLogHeight hZBound_4 hx1 hxZImpl hAlgebraMapNonneg hAlgebraMapLeZ hDominantModulusEqLtOfLeOfNe.le aevalInProof_85 inlInr.le extInProof_11 hL₂ hcTImpl R.hGamLeSubalgebra
  · exact ResIsGaloisTheory.filterLeDist hAlgebraMapNonneg hLtOfLtOfLeIdentity he (min_le_right _ _)

end IsGaloisScTheory

end ArtinLSeries
