import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.FiniteDimensional
import P.ArithmeticHyperbolicity.ModelsAndBlowups.RLeCard

open Arithmetic.V.SchemeSetting MvPolynomial Arithmetic.Hyperbolic.NextCoeffExistsIntegralMultiplesTheory

namespace Arithmetic.Hyperbolic

theorem mvPolynomialAeval_47 : ArithmeticHyperbolicCondition_29 := by
  intro nextCoeffInProof k K _ _ _ _ n Y ξ hn hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : Algebra (MvPolynomial (Fin (m + 1)) k) K := (aeval ξ).toRingHom.toAlgebra
  have hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p := fun _ => rfl
  have hinj := injectiveAlgebraMap_5 hξ.1 hφ
  let : Algebra (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) k)
      (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    finiteDimensionalInProof_16 hξ hφ Y
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have : CharZero (FractionRing (MvPolynomial (Fin (m + 1)) k)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (MvPolynomial (Fin (m + 1)) k)) K).injective).2
      inferInstance
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin (m + 1)) k)) K := inferInstance
  obtain ⟨h, listHeightLog, hhx⟩ := hNeIsIntegral hξ hφ Y
  refine ⟨fun E => ?_, ?_⟩
  · have hJImpl : ∀ b, ∃ J, NextCoeffExistsIntegralMultiplesTheory.ContDiffOnContinuousOnCondition k ξ J
        (algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E * Y.x b ^ E) := fun b =>
      existsMinpolyMvPolynomial nextCoeffInProof hξ.1 hφ (by rw [← mul_pow]; exact (hhx b).pow E)
    choose J hJImpl using hJImpl
    exact ⟨Finset.univ.sup J, algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E,
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 listHeightLog),
      fun b => (hJImpl b).mono (Finset.le_sup (Finset.mem_univ b))⟩
  · obtain ⟨ι, _, bv, Δ, hΔ, hIntegralClosureMvPolynomial, hSpanGtWithLp⟩ := isIntegralDistinct_2 (A := MvPolynomial (Fin (m + 1)) k)
      (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) (K := K)
    have hC : ∀ a, ∃ J, NextCoeffExistsIntegralMultiplesTheory.ContDiffOnContinuousOnCondition k ξ J (bv a) := fun a =>
      existsMinpolyMvPolynomial nextCoeffInProof hξ.1 hφ (hIntegralClosureMvPolynomial a)
    choose C0 hC0Impl using hC
    refine ⟨Fintype.card ι * (Finset.univ.sup C0 + 1) ^ m, fun E j i r s h0 hlinImpl hs => ?_⟩
    have key := rLeCard_3 (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) nextCoeffInProof hξ.1 hφ
      bv Δ hΔ hSpanGtWithLp (C0 := Finset.univ.sup C0)
      (fun a => (hC0Impl a).mono (Finset.le_sup (Finset.mem_univ a))) Y h listHeightLog hhx s h0 hlinImpl hs
    refine key.trans ?_
    set S := Finset.univ.sup C0
    have h1 : j + i + S + 1 ≤ (S + 1) * (j + i + 1) := by nlinarith
    have h2 : (j + i + S + 1) ^ m ≤ (S + 1) ^ m * (j + i + 1) ^ m := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 m
    rw [Nat.add_sub_cancel]
    calc Fintype.card ι * (i * (j + i + S + 1) ^ m)
        ≤ Fintype.card ι * (i * ((S + 1) ^ m * (j + i + 1) ^ m)) := by gcongr
      _ = Fintype.card ι * (S + 1) ^ m * i * (j + i + 1) ^ m := by ring

end Arithmetic.Hyperbolic
