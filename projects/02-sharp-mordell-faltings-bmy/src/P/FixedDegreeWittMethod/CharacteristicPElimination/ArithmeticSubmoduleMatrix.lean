module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open WittVectorDegrees Arithmetic.WittVectorMethod.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeffIdentity_145 {n : ℕ} (a x : WittVector p S) (hx : ToIMulGeomSumTheory.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem absurdNotLtZero_4 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : ToIMulGeomSumTheory.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact ToIMulGeomSumTheory.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem wittVectorIdentity_45 (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittVector_15 n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittVector_15
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end Arithmetic.WittVectorMethod.CharPElimination

open Arithmetic.WittVectorMethod.CharPElimination in
theorem Arithmetic.WittVectorMethod.CharPElimination.arithmeticSubmoduleMatrix_11 : Arithmetic.WittVectorMethod.CharPElimination.PrimeCharPCondition_48 := by
  intro p _ S _ _ n D j hj
  rw [wittVectorIdentity_45, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeffIdentity_145 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WittVectorDegrees.ToIMulGeomSumTheory.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (absurdNotLtZero_4 hE n)
