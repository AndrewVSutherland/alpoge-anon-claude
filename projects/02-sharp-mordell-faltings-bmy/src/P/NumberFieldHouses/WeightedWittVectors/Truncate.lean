import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition

noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter)

namespace PrimeSubfieldCondition_9

abbrev truncateInProof (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem addEqWittVector (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (idealMvPowerSeries K (truncateInProof ι m)))
    (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (truncateInProof ι m) K y, U] (ev K (depInProof 2 (m + 1)) (finrankIdentityDep p K m θ e) Q) =
      ev K (depInProof 2 (m + 1)) ![L, WittVector.map C θ * L + aevalIdentity p (truncateInProof ι m) K y ^ e * U] Q := by
  set φ := ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (truncateInProof ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (truncateInProof ι m))
      (aevalIdentity p (depInProof 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, aevalIdentity p (truncateInProof ι m) K y, U] l) :=
    fun l => wittVectorIdentity_2 (dep := depInProof 3 (m + 1)) _ l
  have hC : WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (truncateInProof ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  fin_cases l
  · simpa [finrankIdentityDep, Pt.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (truncateInProof ι m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (truncateInProof ι m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalIdentity p (truncateInProof ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (truncateInProof ι m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (truncateInProof ι m))
        (WittVector.map C θ * aevalIdentity p (depInProof 3 (m + 1)) K 0 +
          aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalIdentity p (truncateInProof ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem grpOverDvdAevalIdentity (y : ι) (L U : WittVector p (idealMvPowerSeries K (truncateInProof ι m))) {N : ℕ} {s : ℝ}
    {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} (hQ : Q ∈ submoduleInProof_101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver p (truncateInProof ι m) K (X y) ^ N ∣ ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (truncateInProof ι m) K y, U] Q := by
  have hb : grpOver p (truncateInProof ι m) K (X y) ^ N = (aevalIdentity p (truncateInProof ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [grpOver, aeval_X, pow_mul]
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
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, aevalIdentity p (truncateInProof ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

theorem supportFilterEqGrpOver (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (y : ι)
    (L U : WittVector p (idealMvPowerSeries K (truncateInProof ι m))) (E' : Pt p (Fin 2) (idealMvPowerSeries K (truncateInProof ι m))) (N : ℕ)
    (hP : P ∈ submoduleInProof_85 p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalIdentity p (truncateInProof ι m) K y ^ e * U] E' =
      grpOver p (truncateInProof ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
      ∃ R : idealMvPowerSeries K (truncateInProof ι m), ev K (depInProof 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalIdentity p (truncateInProof ι m) K y ^ e * U] (D p K I P) =
          grpOver p (truncateInProof ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (finrankIdentityDep p K m θ e) (D p K I P) ∈ submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * asIdealEqP p 1 I := by
      have : ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := grpOverDvdAevalIdentity y L U hQ hN'
    exact ⟨R, by rw [← addEqWittVector, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
    (if hI : I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1) then R I hI else 0) *
      ev K (depInProof 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [supportFilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end PrimeSubfieldCondition_9
end Arithmetic.Flat.One
