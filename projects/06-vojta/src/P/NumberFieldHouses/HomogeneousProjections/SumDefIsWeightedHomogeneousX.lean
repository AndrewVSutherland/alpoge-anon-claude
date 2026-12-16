import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.AddPowCharIsWeightedHomogeneousZero

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial

namespace SupportMonomialCondition

theorem algebraMapEqZero_8 {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem mvPolynomialIdentity_688 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (mvPolynomialInProof_125 a N G) = mvPolynomialInProof_125 a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [mvPolynomialInProof_125, algebraMapEqZero_8, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem isWeightedHomogeneous_16 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) :
    (mvPolynomialInProof_125 a N G).IsWeightedHomogeneous (subMembership_5 a N) (2 * N * (a * N)) := by
  unfold mvPolynomialInProof_125
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hiN : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (subMembership_5 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (subMembership_5 a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (subMembership_5 a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (subMembership_5 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have finsuppStrictBound : subMembership_5 a N 0 = 2 * N := rfl
  have w1Impl : subMembership_5 a N 1 = 2 * N * a := rfl
  have w2Impl : subMembership_5 a N 2 = 1 := rfl
  rw [finsuppStrictBound, w1Impl, w2Impl, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end SupportMonomialCondition

theorem hfHg : SupportMonomialCondition := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    SupportMonomialCondition.asSumSumInduction_2 (p := p) (K := K) (SupportMonomialCondition.isWeightedHomogeneous_16 hG)
  rw [SupportMonomialCondition.mvPolynomialIdentity_688] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end Arithmetic.IntegralPoints
