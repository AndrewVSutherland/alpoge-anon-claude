import P.VojtaSharpForm.GermDepthBounds.ExistsDimTower

namespace Arithmetic.V.SharpForm
open ErrCondition_2

theorem errCondition_3 : ErrCondition_2 := by
  intro hPL hbal injectiveAlgebraMap_25 hLP hstrictImpl hSR hCe independentInProof_5 hBC independentInProof_4 independentInProof_2 errInProof_15 e err hDF
  exact addGtErr hPL hbal injectiveAlgebraMap_25 hLP hstrictImpl hSR hCe independentInProof_5 hBC independentInProof_4 independentInProof_2 (errInProof_15 e err hDF) dimLog _ _ fun g j =>
    existsDimTower ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))

end Arithmetic.V.SharpForm
