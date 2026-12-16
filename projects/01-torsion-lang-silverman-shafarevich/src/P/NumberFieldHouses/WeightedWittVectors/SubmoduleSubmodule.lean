import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (finrankIdentityDep submoduleInProof_85)

namespace PrimeWittVectorCondition_11

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem addEqWittVector (θ : WittVector p K) (e : ℕ) (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] (ev K (depInProof 2 (m + 1)) (finrankIdentityDep p K m θ e) Q) =
      ev K (depInProof 2 (m + 1)) ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] Q := by
  set φ := ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
      (aevalIdentity p (depInProof 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] l) :=
    fun l => wittVectorIdentity_2 (dep := depInProof 3 (m + 1)) _ l
  have hC : WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  fin_cases l
  · simpa [finrankIdentityDep, Pt.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalIdentity p (arithmeticInProof_2 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (WittVector.map C θ * aevalIdentity p (depInProof 3 (m + 1)) K 0 +
          aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem powDvdAdd_3 (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) {N : ℕ} {s : ℝ}
    {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} (hQ : Q ∈ submoduleInProof_101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver_2 p K r m y ^ N ∣ ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] Q := by
  have hb : grpOver_2 p K r m y ^ N = (aevalIdentity p (arithmeticInProof_2 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [grpOver_2, grpOver, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (succPos m) := by
    have h : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (succPos m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (succPos m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end PrimeWittVectorCondition_11

theorem submoduleSubmodule_5 : PrimeWittVectorCondition_11 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (finrankIdentityDep p K m θ e) (D p K I P) ∈ submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := PrimeWittVectorCondition_11.powDvdAdd_3 y L U hQ hN
  exact ⟨R, by rw [← PrimeWittVectorCondition_11.addEqWittVector, hR]⟩

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
