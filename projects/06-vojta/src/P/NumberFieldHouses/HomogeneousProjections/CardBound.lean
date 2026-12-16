import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition2
import P.NumberFieldHouses.HomogeneousProjections.AdjoinRootSmithCoeffs

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial
open Arithmetic.D hiding MonicMonicDegDerivativeData subringInProof_5 k1Impl arithmeticInProof_3 PrimeCharPCondition_25 IsAlgClosedPrimeCondition_4 IsAlgClosedPrimeCondition IsAlgClosedPrimeCondition_3 IsAlgClosedPrimeCondition_2 IsAlgClosedPrimeCondition_5 cardBound_35

theorem cardBound_35 : IsAlgClosedPrimeCondition := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.vanishingIdealEqIdeal
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let bAImpl := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis bAImpl
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis bAImpl
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with hxdef
  set y : AdjoinRoot G := AdjoinRoot.mk G (vandermondeGtDet G ^ p) with hydef
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * vandermondeGtDet G) ^ p) with starInProof_8
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * vandermondeGtDet G)) with depInProof_147
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [starInProof_8, hxdef, hydef, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hValueNonneg_26 : Δ ≠ 0 := by
    intro h
    have := hA.nLtNatDegree
    rw [h, natDegree_zero] at this
    omega
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hxdef, map_pow, map_pow, ← hA.norm]
  have hLe_49 : Algebra.norm K[X] w = Φ ^ p := by rw [starInProof_8, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ hValueNonneg_26 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hLe_49
    exact pow_ne_zero _ mvPowerSeriesConstantCoeff_4 hLe_49.symm
  obtain ⟨hfx, hAlgebraMapIdentity_29⟩ := existsIdealSpan_4 (K := K) bAImpl hx0
  obtain ⟨hfw, hPtsEqSelfOfNhds⟩ := existsIdealSpan_4 (K := K) bAImpl hw0
  set J := Ideal.span {x, w} with hJdef
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have hwJ : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := ofSurjectiveIdeal hxJ
  have hAdjoinRootIdentity_3 : (endInProof_9 K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (charpolyDivisibility hxJ).trans (hnx ▸ hAlgebraMapIdentity_29.dvd)
  have hAdjoinRootIdentity_6 : (endInProof_9 K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (charpolyDivisibility hwJ).trans (hLe_49 ▸ hPtsEqSelfOfNhds.dvd)
  set γ := gcd Δ Φ with gcdInProof_6
  have hValueNonneg_24 : γ ≠ 0 := fun h => hValueNonneg_26 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd mvPowerSeriesConstantCoeff_4
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have hNatAbsIdentity : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' hValueNonneg_24 (gcd_dvd_left Δ Φ)).symm
  have hEuclideanDomainIdentity : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' hValueNonneg_24 (gcd_dvd_right Δ Φ)).symm
  have hkeyImpl : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [hNatAbsIdentity, hEuclideanDomainIdentity]
    linear_combination (-(γ ^ p)) * hαβ
  have hAdjoinRootIdentity_5 : (endInProof_9 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    hkeyImpl ▸ dvd_add (dvd_mul_of_dvd_right hAdjoinRootIdentity_3 α) (dvd_mul_of_dvd_right hAdjoinRootIdentity_6 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (endInProof_9 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd hAdjoinRootIdentity_5 (pow_ne_zero _ hValueNonneg_24)
  have hNatDegreeEqBy_9 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (endInProof_9 K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hAlgebraMapIdentity_29)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with hLdef
  let toOverBaseChange : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have hkerImpl : J.restrictScalars K ≤ LinearMap.ker toOverBaseChange := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ toOverBaseChange hkerImpl ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hLinearMapIdentity := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end Arithmetic.IntegralPoints
