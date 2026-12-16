module

public import P.ResidueConePoints.TransvectionCones.FinRangeReverse
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.LtDefZModTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {Dg : PrimeDigitModel W}

theorem submoduleMatrixLePow (IsSymmSubCondition : PrimePowerFiltrationSystem Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) {ϱ : ℝ≥0} (hLamBound_3 : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (realInProof_91 : (ϱ : ℝ) ≤ S) {F f : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) {V : MixedSampleSpace → Δ}
    (hV : Loc V) (hf : IsDeterminedBy f V) (differentiableOnEqExp : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : eventProbability (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, IsFixedByStabilizer V y₀ ∧ dist (ZeroFreeHalfPlane.Cone.lNeCard IsSymmSubCondition n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with hJdef
  have hJ0Impl : 0 < J := by positivity
  have hJImpl : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact differentiableOnEqExp.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have hLe : DistSubmoduleCondition 0 (ZeroFreeHalfPlane.Cone.lNeCard IsSymmSubCondition n A) fun E => ϱ • entropyFiltration W E :=
    ArithmeticProofFramework.ResidueGeometry.valuationIffComap.1 (ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt IsSymmSubCondition hA hLamBound_3)
  have hMIdentity_4 : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [hMIdentity_4, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have valuationAlgebraMap_5 := ENNRealIsDenseTheory.distLeAdd_6 (s := ⟨J, 0⟩) hJImpl hl (ZeroFreeHalfPlane.Cone.spanIdentityEqv IsSymmSubCondition hA).eqv hLe hF hV hf hpr hτ
  refine ⟨projFixedByStabilizer V (ZeroFreeHalfPlane.Cone.lNeCard IsSymmSubCondition n A F), ENNRealIsDenseTheory.submoduleMatrix_11 V _, valuationAlgebraMap_5.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have ha1Impl : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have submoduleDep_17 := ZeroFreeHalfPlane.binEntropyLePow ha0 ha1Impl
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ha1Impl (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hJJ : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have realInProof_51 : ENNRealIsDenseTheory.zilberPinkHeightsIdentity ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold ENNRealIsDenseTheory.zilberPinkHeightsIdentity
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have hValueNonneg_43 : (0 : ℝ) ≤ ϱ := ϱ.2
  have hstepImpl : 2 * 0 + 4 * (ϱ : ℝ) * ENNRealIsDenseTheory.zilberPinkHeightsIdentity ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul realInProof_91 realInProof_51 (ENNRealIsDenseTheory.valueNonneg_23 _) hS0.le
    nlinarith
  refine hstepImpl.trans ?_
  rw [hJdef, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have coprimeInProof_18 : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one coprimeInProof_18]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end ArtinLSeries.GaloisConjugateShifts.LtDefZModTheory
