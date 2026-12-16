import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition
import P.NumberFieldHouses.WeightedWittVectors.WittVectorCoeff

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (depAevalIdentity_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem wittVectorMemSubmoduleDep (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittVector_14 p K r m g₀ θ v).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aevalIdentity p (arithmeticInProof_2 r m) K l).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (1 / p ^ m) := fun l => by
    simpa using Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.aevalIdentityMemDep (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring).coeff 0 -
      C ((θ u).coeff 0) * (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mulMemDep (Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depMembership_5 ((θ u).coeff 0)) (hu _))
  have hprodImpl := Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition_9.prodMemDep_3 (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprodImpl
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVector_14, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depBound ?_
    (mulMemDep (Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depMembership_5 (g₀.coeff 0)) hprodImpl)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpmImpl.le

theorem wittVectorCoeff (hP : PrimeWittVectorCondition_14) (hH : PrimeMvPolynomialCondition_4) : PrimeWittVectorCondition_3 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hMvPolynomialEqZero_2 hN hValueEqZero_19 hΛ hΓ hx0 hx1 hNatDegreeIdentity_11
  set y := wittVector_14 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
    ![WittVector.teichmuller p c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w] with hx
  set e : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) := ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] with he
  have evalEqNatDegree : c ^ N₀ * ev K _ (aevalIdentity_29 p K r m) P = ev K _ (x + e) P := by
    rw [← depAevalIdentity_2 p K (depInProof 2 (m + 1)) _ (aevalIdentity_29 p K r m) c N₀ P hMvPolynomialEqZero_2]
    refine congrArg (fun f => f P) (evalIdentity_5 (K := K) (dep := depInProof 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * aevalIdentity_29 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, aevalIdentity_29, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, aevalIdentity_29, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depInProof 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpowImpl : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hAddBound_17 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (Arithmetic.BinaryForms.WittVectorWeights.PrimeWittVectorCondition_3.pMemSubmoduleDep_3 hMvPolynomialEqZero_2 hN) hValueEqZero_19 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hNatDegreeIdentity_11
  have hFinrankIntermediateField : c ^ (p ^ m * D - N₀) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 ((m + 1) * q * D) := by
    have h1 := powMemDep (powMemDep (wittVectorMemSubmoduleDep r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depBound ?_ h1
    have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hEImpl : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpmImpl]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hEImpl (by positivity)
  have hmul := Arithmetic.BinaryForms.WittVectorWeights.PrimeWittVectorCondition_3.mulMemDep_2 hFinrankIntermediateField hAddBound_17
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpowImpl, mul_assoc (c ^ (p ^ m * D - N₀)), evalEqNatDegree, ← mul_sub]
  exact hmul

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
