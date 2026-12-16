import P.SmallPlaneModels.PlaneModelReduction.NormIdentity
import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial Arithmetic.D

section Weight
variable {K : Type} [Field K]

private theorem isWeightedHomogeneousIffIs_2 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def CoeffIsWeightedHomogeneousCondition_2 (a : ℕ) (n : ℤ) (u : (subringInProof_4 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace CoeffIsWeightedHomogeneousCondition_2
variable {a : ℕ}

theorem aevalIff (n : ℤ) : CoeffIsWeightedHomogeneousCondition_2 a n (0 : (subringInProof_4 K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (subringInProof_4 K)[X]} (hu : CoeffIsWeightedHomogeneousCondition_2 a n u) (hvImpl : CoeffIsWeightedHomogeneousCondition_2 a m v) :
    CoeffIsWeightedHomogeneousCondition_2 a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (hvImpl x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem intermediateFieldGt {n : ℤ} {u v : (subringInProof_4 K)[X]} (hu : CoeffIsWeightedHomogeneousCondition_2 a n u) (hvImpl : CoeffIsWeightedHomogeneousCondition_2 a n v) :
    CoeffIsWeightedHomogeneousCondition_2 a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (hvImpl i)

theorem add {n : ℤ} {u v : (subringInProof_4 K)[X]} (hu : CoeffIsWeightedHomogeneousCondition_2 a n u) (hvImpl : CoeffIsWeightedHomogeneousCondition_2 a n v) :
    CoeffIsWeightedHomogeneousCondition_2 a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (hvImpl i)

theorem polynomialMvPolynomial_16 (j : ℕ) : CoeffIsWeightedHomogeneousCondition_2 a (a * (j : ℤ)) (X ^ j : (subringInProof_4 K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem degreeEqU {N : ℕ} {n : ℤ} {G u : (subringInProof_4 K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : CoeffIsWeightedHomogeneousCondition_2 a (a * (N : ℤ)) G) (hu : CoeffIsWeightedHomogeneousCondition_2 a n u) :
    ∃ f r : (subringInProof_4 K)[X], CoeffIsWeightedHomogeneousCondition_2 a (n - a * (N : ℤ)) f ∧ CoeffIsWeightedHomogeneousCondition_2 a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, aevalIff _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have integerInProof_15 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hG0Impl : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hG0Impl hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (subringInProof_4 K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have hcWImpl : CoeffIsWeightedHomogeneousCondition_2 a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub integerInProof_15]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hrestImpl : CoeffIsWeightedHomogeneousCondition_2 a n (u - c * G) := hu.intermediateFieldGt (by simpa using hcWImpl.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, hcWImpl, aevalIff _, by simpa [bot_lt_iff_ne_bot] using hG0Impl,
      by linear_combination -hu'⟩
  have hdegImpl : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0Impl,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel integerInProof_15]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left hdegImpl.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt hrestImpl rfl
  exact ⟨f + c, r, hf.add hcWImpl, hr, hrd, by linear_combination he⟩

theorem divModByMonicUnique {N : ℕ} {n : ℤ} {G u : (subringInProof_4 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : CoeffIsWeightedHomogeneousCondition_2 a (a * (N : ℤ)) G) (hu : CoeffIsWeightedHomogeneousCondition_2 a n u) : CoeffIsWeightedHomogeneousCondition_2 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := degreeEqU hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end CoeffIsWeightedHomogeneousCondition_2

theorem subringInProof_528.castMulCastSub {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    CoeffIsWeightedHomogeneousCondition_2 a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, isWeightedHomogeneousIffIs_2]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem finrankBoundIsHomogeneous_2 {a N w : ℕ} {G H : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (hHImpl : ∀ i, w < a * i → H.coeff i = 0) :
    (finrankBound G H).IsHomogeneous (N * w) := by
  have hAevalEqAlgebraMap_4 : CoeffIsWeightedHomogeneousCondition_2 a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, isWeightedHomogeneousIffIs_2]
      exact hH i
    · rw [hHImpl i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← isWeightedHomogeneousIffIs_2, finrankBound,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* subringInProof_4 K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [leftMulMatrixEqCoeff]
  exact CoeffIsWeightedHomogeneousCondition_2.divModByMonicUnique hG.monic hG.deg (subringInProof_528.castMulCastSub hG)
    (hAevalEqAlgebraMap_4.mul (CoeffIsWeightedHomogeneousCondition_2.polynomialMvPolynomial_16 i)) (σ i)

end Weight

end ExplicitBounds.CurvesImpl
