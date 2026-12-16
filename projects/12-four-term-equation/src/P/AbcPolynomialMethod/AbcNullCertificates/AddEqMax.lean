import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower

namespace Arithmetic.E.MonicCondition
open Arithmetic Arithmetic.E.PosMatrixSubData

theorem computableInProof_105 (b : ℕ) : Computable (mBImpl b) := by
  have hdivImpl : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (coeffIdentity (coeffIdentity Computable.id (computableGtC b)) (computableGtC 1)) (computableGtC 2)
  exact (coeffIdentityPrimrec ℕ _ _ (computableGtPow (computableGtC 4) hdivImpl) (computableGtC 1)).2.2.2.2

theorem computableInProof_51 : Computable inlInProof_2 := coeffMemW (coeffIdentity Computable.id (computableGtC 1)) Computable.id

theorem computableInProof_14 : Computable inlInProof_6 := computableInProof_105 boundedDegreeMvPolynomial_6

theorem computableInProof_11 : Computable inlInProof_18 := by
  have hm := computableInProof_14
  have h1 : Computable fun l => 2 * inlInProof_6 l := coeffMemW (computableGtC 2) hm
  have h2 : Computable fun l => 2 * (8 * (inlInProof_6 l + 1) ^ 2 * (l + (isAdicCompleteIdeal_2 + 2))) :=
    coeffMemW (computableGtC 2) (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffIdentity hm (computableGtC 1)) (computableGtC 2))) (coeffIdentity Computable.id (computableGtC (isAdicCompleteIdeal_2 + 2))))
  exact keyRec ℕ inlInProof_2 _ _ computableInProof_51 h1 h2

theorem nBound_21 (N : ℕ) : N ≤ inlInProof_2 N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem nBound_35 (S N : ℕ) : N ≤ inlInProof_14 S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [inlInProof_14, Function.iterate_succ_apply]
    exact (nBound_21 N).trans (ih _)

theorem addEqMax_3 (S N : ℕ) : inlInProof_14 (S + 1) N = max N (inlInProof_14 S (inlInProof_2 N)) := by
  rw [max_eq_right ((nBound_21 N).trans (nBound_35 _ _)), inlInProof_14, inlInProof_14, Function.iterate_succ_apply]

end Arithmetic.E.MonicCondition
