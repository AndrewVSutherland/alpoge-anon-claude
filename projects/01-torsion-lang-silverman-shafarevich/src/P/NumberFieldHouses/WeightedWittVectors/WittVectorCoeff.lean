module
public import P.NumberFieldHouses.WeightedWittVectors.DepAevalIdentity
public import P.NumberFieldHouses.WeightedWittVectors.MulAssocMapAdd2
public import P.NumberFieldHouses.WeightedWittVectors.DepLam
public import P.NumberFieldHouses.WeightedWittVectors.DepAsSum
public import P.NumberFieldHouses.WeightedWittVectors.FinsuppEquivFunOnFinite

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pMemSubmoduleDep_3 {m N₀ D : ℕ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ submoduleDep p _ K 1 D := by
  refine depIffSupport.2 fun a ha => ?_
  have hw : Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [depInProof_2, smul_eq_mul]
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [PrimeDepCondition_9.supportIdentity_11]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hpmImpl]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem wittVectorMemSubmoduleDep (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    (wittVector_14 p K r m g₀ θ v).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aevalIdentity p (arithmeticInProof_2 r m) K l).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (1 / p ^ m) := fun l => by
    simpa using PrimeDepCondition.aevalIdentityMemDep (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring).coeff 0 -
      C ((θ u).coeff 0) * (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _) (by simpa using mulMemDep (PrimeDepCondition.depMembership_5 ((θ u).coeff 0)) (hu _))
  have hprodImpl := PrimeDepCondition_9.prodMemDep_3 (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprodImpl
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVector_14, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine PrimeDepCondition.depBound ?_ (mulMemDep (PrimeDepCondition.depMembership_5 (g₀.coeff 0)) hprodImpl)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpmImpl.le

theorem mulMemDep_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (idealMvPowerSeries K dep)} {A B : ℝ}
    {s t : idealMvPowerSeries K dep} (hs : s ∈ submoduleDep p dep K ω B) (ht : t ∈ I * submoduleDep p dep K ω A) :
    s * t ∈ I * submoduleDep p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mulMemDep hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end PrimeWittVectorCondition_3

open PrimeWittVectorCondition_3 in
theorem wittVectorCoeff : PrimeWittVectorCondition_3 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hP hN hValueEqZero_19 hΛ hΓ hx0 hx1 hNatDegreeIdentity_11
  set y := wittVector_14 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
    ![WittVector.teichmuller p c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w] with hx
  set e : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) := ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] with he
  have evalEqNatDegree : c ^ N₀ * ev K _ (aevalIdentity_29 p K r m) P = ev K _ (x + e) P := by
    rw [← depAevalIdentity_2 p K (depInProof 2 (m + 1)) _ (aevalIdentity_29 p K r m) c N₀ P hP]
    congr 1
    apply evalIdentity_5
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, aevalIdentity_29, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := mulAssocMapAdd p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, aevalIdentity_29, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depInProof 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpowImpl : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hAddBound_17 := wittVector_29 p K r m k ρ j₀ c' P x w D Λ Γ (pMemSubmoduleDep_3 hP hN) hValueEqZero_19 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hNatDegreeIdentity_11
  have hFinrankIntermediateField : c ^ (p ^ m * D - N₀) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 ((m + 1) * q * D) := by
    have h1 := powMemDep (powMemDep (wittVectorMemSubmoduleDep r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine PrimeDepCondition.depBound ?_ h1
    have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hEImpl : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpmImpl]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hEImpl (by positivity)
  have hmul := mulMemDep_2 hFinrankIntermediateField hAddBound_17
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpowImpl, mul_assoc (c ^ (p ^ m * D - N₀)), evalEqNatDegree, ← mul_sub]
  exact hmul

end Arithmetic.BinaryForms.WittVectorWeights
