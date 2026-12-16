module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.TateParameters.AlgebraMapXRep
public import P.EllipticGaloisImages.FrickeFunctions.ZModNeVAdd
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma corollariesEqAssociates {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : AsIdealComapCondition w v) (x : F) :
    vAdd w (algebraMap F L x) = asIdealRamificationIdx (F := F) w * vAdd v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold vAdd asIdealRamificationIdx
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma weierstrassCurveAffine {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma xRepMatrixEq {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : WeierstrassCurveAffineCondition e σ 1) (a : Fin 2 → ZMod p) :
    σ (algebraMapXRep e 0 a) = algebraMapXRep e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← weierstrassCurveAffine σ, hσ a, Matrix.one_mulVec]
  simp only [algebraMapXRep, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem vAddIdentity_16
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (withTopInProof_8 : PrimeZModCondition_7) (hVarsSubsetV : ValuationPolynomialCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hvImpl : 0 < -vAdd v (jInv W) ∧ -vAdd v (jInv W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, WeierstrassCurveAffineCondition P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * vAdd w y = asIdealRamificationIdx (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < asIdealRamificationIdx (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have hValuationLeOne_2 : vAdd w (algebraMap F L (jInv W)) = asIdealRamificationIdx (F := F) w * vAdd v (jInv W) :=
    corollariesEqAssociates hwv _
  have hVAddEqBy_2 : vAdd w (algebraMap F L (jInv W)) < 0 := by
    rw [hValuationLeOne_2]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := zModNeVAdd withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7
    hXMemO hJImpl withTopInProof_8 hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hΔ hp hζ P hwv hValuationEqOne_2 hvImpl
  refine ⟨algebraMapXRep P.e 0 a - algebraMapXRep P.e 0 b, ?_, ?_,
    (p - 1) * vAdd v (jInv W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have h0Impl : vAdd w (0 : L) = 0 := by simp [vAdd]
    rw [h0Impl, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, xRepMatrixEq P.e hσ, xRepMatrixEq P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, hValuationLeOne_2]
    ring

end Corollaries
