import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace splitInProof

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem powIdentity_932 (a : ℤ) (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) :
    logHeightLeFinrank_2 ((a : ℚ) • D) V = logHeightLeFinrank_2 D V ^ a := by
  cases a with
  | ofNat m => simpa using powIdentity_25 m D V
  | negSucc m =>
    have h := powIdentity_25 (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, eqInvOfMulEqOneLeftAddBoundEq, zpow_negSucc, h]

theorem submoduleInProof_582 {N : IsPrimeTrdegCondition K} (h : submoduleInProof_43 L Ω K N) (a : ℤ) : submoduleInProof_43 L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.valuationLeSize m
  | negSucc m =>
    have h' := (h.valuationLeSize (m + 1)).existsCharZeroIsAlgClosed
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem aevalIdentity_13 (S : EvenAevalIdentityValuationData K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, rootsInProof R ∧
    ∀ V : ValuationSubring K, logHeightLeFinrank_2 (isAlgClosedIsLocalRing K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : rootsInProof (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := valuationIdentity_27 (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := valuationBound_27 (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem submoduleFinsupp (S : EvenAevalIdentityValuationData K) (q : ℚ) : submoduleInProof_43 L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := aevalIdentity_13 S q.den_nz
  refine (submoduleInProof_582 (submoduleInProof_139 (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply aEqB_12 q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← powIdentity_25, h1, powIdentity_932, finsuppEqSup, powIdentity_932, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end splitInProof

theorem splitInProof : ArithmeticConditionCondition_4 := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D submoduleInProof_375 fun S q D _ _ ih => (splitInProof.submoduleFinsupp S q).add ih

end Arithmetic.Parshin.LatticeChernInequality
