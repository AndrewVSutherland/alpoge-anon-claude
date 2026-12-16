import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem rangeEqPow_4 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem wittVectorIdentity_45 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := rangeEqPow_4 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem wittVectorEqZero_8 {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WittVectorDegrees.ToIMulGeomSumTheory.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowImpl : ∀ m : ℕ, WittVectorDegrees.ToIMulGeomSumTheory.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WittVectorDegrees.ToIMulGeomSumTheory.Z.mul ih h1
  exact hpowImpl n j hj

theorem wittVectorIdentity_33 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_15 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact wittVectorEqZero_8 n D hj
  rw [wittVectorIdentity_45, map_sub, hz, map_zero, sub_zero]

theorem wittVector_55 {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittVectorDegrees.AnalyticAtCondition Φ 1 m D) : WittVectorDegrees.AnalyticAtCondition Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittVectorDegrees.AnalyticAtCondition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittVectorDegrees.AnalyticAtCondition.lamWittVector h0
  have hs : WittVectorDegrees.AnalyticAtCondition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.existsCharZeroIsAlgClosed
  have hneg : WittVectorDegrees.AnalyticAtCondition Φ 0 m (-1 : WittVector p S) := (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := Φ) (m := m)).existsCharZeroIsAlgClosed
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eqImpl (by omega)

end Inverse

end Arithmetic.WittVectorMethod.CharPElimination
