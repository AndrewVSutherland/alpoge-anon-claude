module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationIdentityDistinct

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem powEqZero_3 (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem valuationIdentityLeN (P : valuationSubringInProof k F) {f : F} (rEqZero : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.valuationIdentity f ≤ n := by
  rwa [valuationSubringInProof.subtypeIdentity P rEqZero, WithZero.exp_le_exp] at hf

variable {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F)
include hx

theorem withZeroIdentity_9 (f : F) :
    P.1 (derivationRatFunc k x f) = P.1 (derivationRatFunc k P.u f) * WithZero.exp (supportValuationSubring k x P) := by
  have hu := transcendentalIsSeparable P
  have hNeInProof : derivationRatFunc k P.u x ≠ 0 := (iffMulIdentityOneIdentity hu).1 hx
  rw [mulIdentity_36 hu hx f, map_mul, valuationSubringInProof.subtypeIdentity P hNeInProof, supportValuationSubringEq hx, valuationIdentity_12, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem withZeroBound_4 {f : F} (hf : P.1 f ≤ 1) :
    P.1 (derivationRatFunc k x f) ≤ WithZero.exp (supportValuationSubring k x P) := by
  rw [withZeroIdentity_9 hx P]
  simpa using mul_le_mul_left (oneBound_10 P hf) (WithZero.exp (supportValuationSubring k x P))

theorem withZeroBound_7 {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (derivationRatFunc k x f) ≤ WithZero.exp (n + 1 + supportValuationSubring k x P) := by
  rcases eq_or_ne f 0 with rfl | rEqZero
  · simp
  have h1 := valuationIdentityLeN P rEqZero hf
  rw [withZeroIdentity_9 hx P, WithZero.exp_add]
  gcongr
  exact (withZeroBound P rEqZero).trans (WithZero.exp_le_exp.2 (by omega))

theorem withZeroIdentity_7 {f : F} (hf : ((P.valuationIdentity f : ℤ) : k) ≠ 0) :
    P.1 (derivationRatFunc k x f) = P.1 f * WithZero.exp (1 + supportValuationSubring k x P) := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hf
  obtain ⟨hd, hordImpl⟩ := valuationIdentityDistinct_2 P rEqZero hf
  rw [withZeroIdentity_9 hx P, valuationSubringInProof.subtypeIdentity P hd, valuationSubringInProof.subtypeIdentity P rEqZero, hordImpl, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem withZeroBound_5 (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (derivationRatFunc k x f) ≤ WithZero.exp ((p : ℤ) * a + supportValuationSubring k x P) := by
  rcases eq_or_ne f 0 with rfl | rEqZero
  · simp
  have h1 := valuationIdentityLeN P rEqZero hf
  obtain ⟨-, hu1, hu0⟩ := valuationSubringInProof.withZeroIdentity P
  set v := f * P.u ^ ((p : ℤ) * a) with gramSchmidtNormedInProof_2
  have hv0Impl : v ≠ 0 := mul_ne_zero rEqZero (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, gramSchmidtNormedInProof_2, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← valuationSubringInProof.vAddIffValuation, gramSchmidtNormedInProof_2, valuationSubringInProof.orderIdentity_2 P rEqZero (zpow_ne_zero _ hu0), valuationSubringInProof.valuationIdentityIdentity, hu1]
    omega
  have hD : derivationRatFunc k P.u f = (P.u ^ (-a)) ^ p * derivationRatFunc k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, powEqZero_3 p, smul_zero, add_zero, smul_eq_mul]
  rw [withZeroIdentity_9 hx P, hD, map_mul, hcp, valuationSubringInProof.subtypeIdentity P (zpow_ne_zero _ hu0), valuationSubringInProof.valuationIdentityIdentity,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (oneBound_10 P hv1) (WithZero.exp ((p : ℤ) * a))

end Arithmetic.CurveReduction
