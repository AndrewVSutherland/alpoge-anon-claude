module
public import P.AbcRelativeForms.MinimalPolynomialModels.MinpolyIsRoot
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide
open TrivSqZeroExt

theorem algebraMapIdentity_436 {s : ℕ} {K : Type} [Field K] [Algebra (fractionRingAlgebraicClosure s) K] [FiniteDimensional (fractionRingAlgebraicClosure s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : mvPolynomialFractionRing_2 s →+* K := (algebraMap (fractionRingAlgebraicClosure s) K).comp (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))
  let hValueNonneg_29 : mvPolynomialFractionRing_2 s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (hValueNonneg_29 p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp hValueNonneg_29.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp hValueNonneg_29.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [hValueNonneg_29, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (fractionRingAlgebraicClosure s) K).injective.comp (IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))
  have hunit : ∀ y : nonZeroDivisors (mvPolynomialFractionRing_2 s), IsUnit (hValueNonneg_29 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : fractionRingAlgebraicClosure s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (mvPolynomialFractionRing_2 s)) (g := hValueNonneg_29.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) p) = hValueNonneg_29 p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : fractionRingAlgebraicClosure s, (σ1 f).fst = algebraMap (fractionRingAlgebraicClosure s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (fractionRingAlgebraicClosure s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (mvPolynomialFractionRing_2 s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (fractionRingAlgebraicClosure s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))
  haveI : Algebra.IsAlgebraic (fractionRingAlgebraicClosure s) K := Algebra.IsAlgebraic.of_finite (fractionRingAlgebraicClosure s) K
  haveI : Algebra.IsSeparable (fractionRingAlgebraicClosure s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (fractionRingAlgebraicClosure s) K := Algebra.FormallyEtale.of_isSeparable (fractionRingAlgebraicClosure s) K
  letI : Algebra (fractionRingAlgebraicClosure s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[fractionRingAlgebraicClosure s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hkerImpl : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[fractionRingAlgebraicClosure s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (fractionRingAlgebraicClosure s) K) π hπ hkerImpl
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hkerImpl y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X j))) =
        σ1 (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [hValueNonneg_29]
    split_ifs <;> simp

theorem arithmeticSubmoduleMatrix_56 : IntermediateFieldFiniteDimensional_7 := by
  intro s K _
  choose D hD using fun i => algebraMapIdentity_436 (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
