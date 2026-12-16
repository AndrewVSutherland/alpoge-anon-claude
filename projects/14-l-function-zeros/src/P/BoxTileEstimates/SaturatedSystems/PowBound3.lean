module
public import P.BoxTileEstimates.SaturatedSystems.SysCore

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.RpowLeRpowOfNonposRpowMulNatCastTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem monoLeRfl_9 {τ' e : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp primesSubmodule_4 : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : ArithmeticSearchHeightsCondition sc τ' y yp e) (heq : ∀ P E, IsUniformLocal E → yp P E = primesSubmodule_4 P E) : ArithmeticSearchHeightsCondition sc τ' y primesSubmodule_4 e :=
  fun X hX => TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem monoLeRfl_7 {τ' e : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp primesSubmodule_4 : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : ArithmeticSearchHeightsCondition sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, primesSubmodule_4 P = yp P) : ArithmeticSearchHeightsCondition sc τ' y primesSubmodule_4 e :=
  fun X hX => TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem monoInProof_17 {τ' e e' : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : ArithmeticSearchHeightsCondition sc τ' y yp e) (he : e ≤ e') : ArithmeticSearchHeightsCondition sc τ' y yp e' :=
  fun X hX => TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem powBoundInProof_1361 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT0Impl.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add hT0Impl]
        ring_nf

theorem powBoundInProof_437 {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold ResidueFamilyEstimates.oneInProof
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le]
        push_cast
        ring_nf

theorem mulLePow_68 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    10 * ResidueFamilyEstimates.oneInProof sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ∧
      1 / sc.T ≤ 10 * ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have h1 := powBoundInProof_1361 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := powBoundInProof_1361 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  rw [Real.rpow_neg hT0Impl.le, Real.rpow_one] at h5
  have h5' : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold ResidueFamilyEstimates.oneInProof
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem mulBoundInProof_231 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Z x : ℝ} {r : ℕ} (hMem_26 : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (realInProof_42 : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (hxZImpl : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (ResidueFamilyEstimates.oneInProof sc 1 * x)) ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hZ0 : 0 ≤ Z := hr0.trans realInProof_42
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ hZ0 hMem_26 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast hT0Impl.le]; norm_num
  have hLogEqBy_7 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
  have hMatrixGt_2 : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]
    norm_num
  have hfin := powBoundInProof_1361 (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul realInProof_42 hxZImpl hx0 hZ0
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (ResidueFamilyEstimates.oneInProof sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [hLogEqBy_7]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [hMatrixGt_2]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = ResidueFamilyEstimates.oneInProof sc 6 := rfl

theorem powBoundInProof_648 {c : ℕ} {g : TendstoFinsetSumCondition} (hW : SubringOrderExponentTestData c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, expInProof_150, hPowBound_72, -, -, -, -, -⟩ := hW
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := (one_le_pow₀ logInProof_149).trans hG
  have hLeTransIdentity_34 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hExpEqAddOneLeExp_2 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hLeTransIdentity_34 g.hValuePos_2.le)).trans expInProof_150
  have hPowEqPowLePowRight_163 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof hc).trans hPowBound_72
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) hWithZeroIdentity
  have hTT : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hTBound_2 hT0Impl.le
  have hLe_57 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have realInProof_86 : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpEqAddOneLeExp_2 (by linarith)
    have h1Impl := (pow_le_pow_right₀ logInProof_149 (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at h1Impl
    rw [hϖ]
    linarith
  refine ⟨hLe_57, realInProof_86, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right realInProof_86 (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have hG3 : 1 ≤ sc.G ^ 3 := one_le_pow₀ hG1Impl
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := le_trans hTBound_2 sc.maxBound
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right hScEqLeTrans (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem rStrictBound_3 {c : ℕ} {g : TendstoFinsetSumCondition} (hW : SubringOrderExponentTestData c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -, hlo, consValFinOne, -⟩ := hW
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hCStrictBound := pow_le_pow_right₀ logInProof_149 hc
  rw [pow_one] at hCStrictBound
  have hMulEqLeMulOfOneLeLeft_2 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hCore_28 : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (consValFinOne P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact hCore_28
    exact_mod_cast this
  omega

theorem powBoundInProof_704 {Θ : ℝ} (hmarkedImpl : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have hvImpl : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hFrameIdentity_4, Real.rpow_neg hFrameIdentity_4.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have hSqrtBound_4 : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hmarkedImpl 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [hvImpl]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hSqrtBound_4) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end ArtinLSeries.FullImpl.RpowLeRpowOfNonposRpowMulNatCastTheory
