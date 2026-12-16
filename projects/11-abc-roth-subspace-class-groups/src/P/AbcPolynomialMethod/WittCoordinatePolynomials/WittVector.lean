import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

noncomputable section

namespace ExplicitBounds

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory (wittVectorIffCoeff)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def wittVector_45 (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem wittVectorIdentity_158 (n : ℕ) (D : WittVector p S) :
    D * wittVector_45 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : wittVector_45 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem wittVectorEqZero_9 (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem coeffEqZero_119 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact WittVectorDegrees.ToIMulGeomSumTheory.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem wittVectorIdentity_61 [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_45 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact wittVectorIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact coeffEqZero_119 (wittVectorEqZero_9 D) hj
  rw [wittVectorIdentity_158, map_sub, hz, sub_zero]

theorem wittVectorIdentity_160 [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * wittVector_45 n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  wittVectorIffCoeff.1 (wittVectorIdentity_61 n D) j hj

theorem wittVectorIdentity_81 {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittVector_45 n D) = wittVector_45 n (WittVector.map f D) := by
  simp only [wittVector_45, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem wittVectorIdentity_106 {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittVector_45 n D) = WittVector.truncate m (wittVector_45 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := wittVectorIffCoeff.1 h 0 hm
  simp only [wittVector_45, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem wittVector_66 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittVectorDegrees.AnalyticAtCondition Φ 1 m D) : WittVectorDegrees.AnalyticAtCondition Φ ((n : ℤ) - 1) m (wittVector_45 n D) := by
  have ht : WittVectorDegrees.AnalyticAtCondition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    WittVectorDegrees.AnalyticAtCondition.lamWittVector (by simpa using hD 0 (Nat.zero_le _))
  have hs : WittVectorDegrees.AnalyticAtCondition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.existsCharZeroIsAlgClosed
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((WittVectorDegrees.AnalyticAtCondition.ackMembership.existsCharZeroIsAlgClosed.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).of_eqImpl (by omega)

end ExplicitBounds
