module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.NodePolynomials.MatrixEqCoeff
public import P.BinaryFormInterpolation.NodePolynomials.CoeffIdentity
public import P.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt
public import P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.Loc.PolyCoeffCZeroTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial
open scoped ENNReal

variable {A : ArithmeticGaussianGeometry}

theorem padicValIntIdentity_4 (ℓ : Nat.Primes) (c : ℤ) (n : ℕ) :
    padicValInt ℓ (c ^ n) = n * padicValInt ℓ c := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  simp only [padicValInt, Int.natAbs_pow]
  exact padicValNat.pow _ n

open SubmoduleSystem SubmoduleSystem.Sub matrixSymplecticGroup Poly in
theorem eqZeroOrPosSubsingletonLe (ℓ : Nat.Primes) {b : ℕ} {L : (A.pl ℓ).T.Sub (Fin b)}
    (hX : L.map (polyMulMatrix (Polynomial.X : ℤ[X]) b b) ≤ L) (p : ℤ[X]) : L.map (polyMulMatrix p b b) ≤ L := by
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hX' := Sub.comapSubmoduleIff.1 hX
  rw [Sub.comapSubmoduleIff]
  have hC : ∀ c : ℤ, L ≤ L.comap (polyMulMatrix (C c) b b) := fun c => Sub.comapSubmoduleIff.1 (by
    rw [matrixIdentity_496]
    exact (Sub.matrixLeS c 1 L).trans (Sub.matrixEqS L).le)
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    have e : polyMulMatrix (p + q) b b = polyMulMatrix p b b + polyMulMatrix q b b := by
      ext r i
      simp [polyMulMatrix, add_mul]
    rw [e, Sub.iffIffConst]
    intro x hx
    rw [Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_5]
    exact add_mem (Sub.submoduleSystemIffArithmeticAction.1 (Sub.iffIffConst.1 hp hx)) (Sub.submoduleSystemIffArithmeticAction.1 (Sub.iffIffConst.1 hq hx))
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, matrixIdentity_456, Sub.iffIffConst]
    intro x hx
    rw [Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity]
    exact Sub.submoduleSystemIffArithmeticAction.1 (Sub.iffIffConst.1 h (Sub.submoduleSystemIffArithmeticAction.1 (Sub.iffIffConst.1 hX' hx)))

open SubmoduleSystem SubmoduleSystem.Sub matrixSymplecticGroup in
theorem relIdentity_104 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (hJImpl : (J.map (intMatrixCast ℚ (polyMulMatrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {p : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (q : ℤ[X]) :
    (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix (p * q) b b)) =
      (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix p b b)) +
        (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix q b b)) := by
  have hX : (A.realize ℓ J).map (polyMulMatrix (Polynomial.X : ℤ[X]) b b) ≤ A.realize ℓ J :=
    (A.map_realize_le ℓ _ J).trans ((A.realize ℓ).mono hJImpl)
  have locInProof_62 : A.realize ℓ J ∈ (A.pl ℓ).T.C (Fin b) := (A.isPure_and_localRank_eq_rank ℓ J).1.1
  have hinj : Function.Injective (polyMulMatrix p b b).mulVec :=
    ArithmeticProofFramework.EvalIdentityCastNeZeroCondition.injectiveMulVec_5 (by rw [matrixEqCoeff_2]; exact pow_ne_zero _ hp)
  rw [matrixIdentity_456, ← Sub.hIdentity,
    (A.pl ℓ).T.rel_add (Sub.monoIdentity _ (eqZeroOrPosSubsingletonLe ℓ hX q)) (eqZeroOrPosSubsingletonLe ℓ hX p),
    ArithmeticProofFramework.EvalIdentityCastNeZeroCondition.relIdentity_60 A ℓ hinj locInProof_62 ((A.pl ℓ).T.map_mem_C _ _ locInProof_62)]

open matrixSymplecticGroup in
theorem relEqENNReal_54 (ℓ : Nat.Primes) {b : ℕ} (J : A.M.Sub (Fin b)) {c : ℤ} (hc : c ≠ 0) :
    (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix (C c) b b)) =
      ENNReal.ofReal (padicValInt ℓ c * FiniteMassSubmoduleSystem.rank J) := by
  obtain ⟨hpure, hrk⟩ := A.isPure_and_localRank_eq_rank ℓ J
  rw [matrixIdentity_496, A.map_smul_eq_scale_padicValInt ℓ _ hpure.1 c hc, hpure.relEqENNReal (Nat.cast_nonneg _), hrk]

theorem relEqENNReal_41 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (hJImpl : (J.map (intMatrixCast ℚ (polyMulMatrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * FiniteMassSubmoduleSystem.rank J) := by
  set τ : ℤ[X] → ℝ≥0∞ := fun p => (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix p b b))
    with detInProof_25
  set v : ℕ := padicValInt ℓ (f.coeff 0) with gramSchmidtNormedInProof_2
  set a : ℝ≥0∞ := ENNReal.ofReal (v * FiniteMassSubmoduleSystem.rank J) with mvPowerSeriesSlice
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have shortInProof_3 : ∀ (c : ℤ) (n : ℕ), c ≠ 0 → padicValInt ℓ c = n * v → τ (C c) = n * a := by
    intro c n hc hcvImpl
    simp only [detInProof_25]
    rw [relEqENNReal_54 ℓ J hc, hcvImpl, mvPowerSeriesSlice, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hcongrImpl : ∀ p q : ℤ[X], (∀ i < b, p.coeff i = q.coeff i) → τ p = τ q := by
    intro p q h
    simp only [detInProof_25, matrixSymplecticGroup.matrixIdentity_425 h]
  have hmul : ∀ p q : ℤ[X], p.coeff 0 ≠ 0 → τ (p * q) = τ p + τ q := fun p q hp =>
    relIdentity_104 ℓ hJImpl hp q
  have hupImpl : ∀ (p : ℤ[X]) (n : ℕ), p.coeff 0 ≠ 0 → padicValInt ℓ (p.coeff 0) = n * v →
      τ p ≤ (b * n : ℕ) * a := by
    intro p n hp hpvImpl
    obtain ⟨r, hr⟩ := Poly.coeffIdentity_184 p b
    have h1 : τ (p * r) = τ (C (p.coeff 0 ^ b)) := hcongrImpl _ _ fun i hi => by
      rw [hr i hi, coeff_C]
    rw [hmul p r hp, shortInProof_3 _ (b * n) (pow_ne_zero _ hp) (by rw [padicValIntIdentity_4 ℓ _, hpvImpl]; push_cast; ring)]
      at h1
    rw [← h1]
    exact le_self_add
  have rEqZero : ∀ k : ℕ, (f ^ k).coeff 0 ≠ 0 := fun k => by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hf
  have hpowImpl : ∀ k : ℕ, τ (f ^ k) = k * τ f := by
    intro k
    induction k with
    | zero =>
      have h0 : τ (f ^ 0) = τ (C 1) := hcongrImpl _ _ fun i _ => by simp
      rw [h0, shortInProof_3 1 0 one_ne_zero (by simp)]
      simp
    | succ k ih =>
      rw [pow_succ, hmul _ _ (rEqZero k), ih]
      push_cast
      ring
  have hbounds : ∀ k : ℕ, b ≤ k → 1 ≤ k →
      ((k + 1 - b : ℕ) : ℝ≥0∞) * a ≤ k * τ f ∧ (k : ℝ≥0∞) * τ f ≤ ((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a := by
    intro k hbkImpl _
    obtain ⟨q, hq0Impl, hq⟩ := Poly.coeffIdentity_216 f hbkImpl
    have hc : f.coeff 0 ^ (k + 1 - b) ≠ 0 := pow_ne_zero _ hf
    have hConstantCoeffEqZero_2 : q.coeff 0 ≠ 0 := by rw [hq0Impl]; exact pow_ne_zero _ hf
    have h1 : τ (f ^ k) = τ (C (f.coeff 0 ^ (k + 1 - b)) * q) := hcongrImpl _ _ hq
    rw [hpowImpl, hmul _ _ (by rw [coeff_C_zero]; exact hc),
      shortInProof_3 _ (k + 1 - b) hc (by rw [padicValIntIdentity_4 ℓ _])] at h1
    have h2 := hupImpl q (b - 1) hConstantCoeffEqZero_2 (by rw [hq0Impl, padicValIntIdentity_4 ℓ _])
    rw [h1]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl h2
  set K : ℕ := b + 1
  have hfin : τ f ≠ ⊤ := by
    obtain ⟨-, h⟩ := hbounds K (by omega) (by omega)
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at h
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) (top_le_iff.1 h)
  change τ f = a
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ha]
  congr 1
  set t := (τ f).toReal
  set α := a.toReal
  have hRealEqTrue : ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1 - b) * α ≤ k * t ∧ k * t ≤ ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
    intro k hk
    obtain ⟨h1, h2⟩ := hbounds k (by omega) (by omega)
    have e1 : (((k + 1 - b : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : (((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hb]
        push_cast
        ring
    have e3Impl : ((k : ℝ≥0∞) * τ f).toReal = k * t := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    constructor
    · rw [← e1, ← e3Impl]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h1
    · rw [← e2, ← e3Impl]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) h2
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  set Cc : ℝ := (b : ℝ) * (b - 1) * α + (b + 1) * α + 1
  have hCPos : 0 < Cc := by
    have : 0 ≤ (b : ℝ) * (b - 1) * α + (b + 1) * α := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        norm_num [hα0]
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
    linarith
  have aevalInProof_80 : ∀ k : ℕ, K ≤ k → k * |t - α| ≤ Cc := by
    intro k hk
    obtain ⟨h1, h2⟩ := hRealEqTrue k hk
    rcases le_total α t with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  by_contra hNeInProof
  have hpos : 0 < |t - α| := abs_pos.2 (sub_ne_zero.2 hNeInProof)
  obtain ⟨k, hk⟩ := exists_nat_gt (Cc / |t - α| + K)
  have hk1Impl : K ≤ k := by
    have : (K : ℝ) < k := by
      have : 0 ≤ Cc / |t - α| := div_nonneg hCPos.le hpos.le
      linarith
    exact_mod_cast this.le
  have h := aevalInProof_80 k hk1Impl
  have : Cc < k * |t - α| := by
    have h3 : Cc / |t - α| < k := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

end ArtinLSeries.NodeInterpolation.Loc.PolyCoeffCZeroTheory
