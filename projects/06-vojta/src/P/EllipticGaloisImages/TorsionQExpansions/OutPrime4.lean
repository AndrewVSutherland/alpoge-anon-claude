module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesPeriodic
public import P.EllipticGaloisImages.TorsionQExpansions.Isomorphic
public import P.EllipticGaloisImages.TorsionQExpansions.ModularFormGt
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesEqModularForm
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries3

@[expose] public section


namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def powerSeries_12 (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma periodicIdentity_2 (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma modularFormGt_3 {k : ℕ} (hk : 3 ≤ k) (hk2Impl : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    HasSumPowerSeriesCondition p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (powerSeries_12 k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have hvalImpl : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk hk2Impl τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [hvalImpl]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (powerSeries_12 k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [powerSeries_12, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, periodicIdentity_2 p hp τ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : p * n ≠ 0 := by positivity
      have h2 : n ≠ 0 := hn.ne'
      simp [h1, h2, Nat.mul_div_cancel_left n hp, q, mul_assoc]
  · intro m hm
    rw [hcoeff]
    have h0 : m ≠ 0 := fun h => hm ⟨0, by simp [h]⟩
    have hd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [h0, hd]

private lemma powerSeriesEqOne (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (powerSeries_12 k p c) = 1 := by
  simp [powerSeries_12]

private lemma powerSeriesEqModularForm_2 (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      HasSumPowerSeriesCondition p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have hNormLtOne : bernoulli 4 = -1 / 30 := by decide +kernel
  have hNormLtOne_2 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : HasSumPowerSeriesCondition p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (powerSeries_12 4 p 240)) :=
    modularFormGt_3 (by norm_num) ⟨2, rfl⟩ 240 (by rw [hNormLtOne]; norm_num) p hp
  have h₆ : HasSumPowerSeriesCondition p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (powerSeries_12 6 p (-504))) :=
    modularFormGt_3 (by norm_num) ⟨3, rfl⟩ (-504) (by rw [hNormLtOne_2]; norm_num) p hp
  obtain ⟨d, hd0Impl, hd⟩ := powerSeriesEqModularForm p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hd0Impl,
    powerSeriesEqOne, map_one, mul_one]

private lemma zModEqP (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(outInProof p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (outInProof p).one_lt
  omega

private lemma powerSeriesIdentity_12 (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (powerSeries_2 p ![s, -1]) = 1 / 12 := by
  have h := zModEqP p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (outInProof p).two_le
    omega
  simp [powerSeries_2, powerSeries_4, ha]

private lemma powerSeriesEqPow_2 (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (powerSeries_2 p ![s, -1]) = zModStdAddChar p ^ s.val := by
  have h := zModEqP p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [powerSeries_2, powerSeries_4, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma powerSeriesGt_4 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (hvImpl : v ≠ 0)
    (A : PowerSeries ℂ) (hA : HasSumPowerSeriesCondition p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    HasSumPowerSeriesCondition p p (fun τ => (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * powerSeries_2 p v))) := by
  have hp : 0 < p := (outInProof p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have hZImpl := (powerSeries_5 p v hvImpl).algebraMapInProof_6 (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at hZImpl
  have h := hA.mul hp hZImpl
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [corollariesInProof_2, periodPair_2, periodPairEqModularForm_2, periodPairEqModularForm_3, periodPairEqModularForm]
  push_cast
  norm_num
  field_simp
  ring

theorem outPrime_8 : PrimeZModCondition_7 := by
  intro p _ hp3
  have hp : 0 < p := (outInProof p).pos
  obtain ⟨A, hA0Impl, hA⟩ := powerSeriesEqModularForm_2 p hp
  have hvImpl : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      SummableExpCondition p p (fun τ => corollariesInProof_2 0 p * periodPair_2 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * zModStdAddChar p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : HasSumPowerSeriesCondition p p (fun τ => (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := HasSumPowerSeriesCondition.isomorphicImpl hp hq (powerSeriesGt_4 p _ (hvImpl t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have hLtOfLtOfLeDistinct : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0Impl]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, hLtOfLtOfLeDistinct, powerSeriesIdentity_12]
      ring
    · rw [c₁]
      simp only [zero_add, hLtOfLtOfLeDistinct, powerSeriesIdentity_12, powerSeriesEqPow_2 p hp3]
      ring
  refine ⟨-12 * p, by have := (outInProof p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨h0Impl, h1Impl⟩ := key s' β' hβ'
  refine ⟨h0.trans h0Impl.symm, ?_⟩
  rw [h1, h1Impl]
  push_cast
  ring

end Corollaries.GenElimCondition
