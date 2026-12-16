import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
set_option autoImplicit false

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial FunctionFieldHeights

theorem PrImpl.aIdentity {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → addSubmonoidInProof κ 1} {q : addSubmonoidInProof κ 2} (h : PrImpl m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end ProjectiveDynamics.CurveOrbitUltraproduct
