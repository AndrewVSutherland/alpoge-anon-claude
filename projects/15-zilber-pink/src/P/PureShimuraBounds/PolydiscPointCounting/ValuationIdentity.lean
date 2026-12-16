import P.PureShimuraBounds.PolydiscPointCounting.SumElimOptionEquivLeft
import P.PureShimuraBounds.PolydiscPointCounting.EqNatCastAppendRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.SumAlgEquivSumAssocTheory
open MvPolynomial Matrix Finset
open scoped Classical

theorem valuationIdentity : BasisIntermediateFieldCondition := fun s ζ F R o B a n => by
  have up : ∀ {x j}, x ≤ A j R → j ≤ 9 → x ≤ F^[1] R := fun p l => o.powBoundInProof_5 (k := 0) p l
  have n' := up (ValInvImpTheory.powIdentity_2 (j := 0) n) (by decide)
  have two : 2 ≤ F^[1] R := up (ValInvImpTheory.coeffEqSupport (j := 0) B (by decide)) (by decide)
  refine ⟨fun M ρ b d => ⟨⟨n', n', a + a, up (ValInvImpTheory.ad (j := 0) B n n) (by decide), leCiSupBddAboveRangeLe M, ⟨fun x m => analyticAtInProof_37 M fun j => (m j).1,
    fun k i => ?_⟩, fun k => ?_, fun j => ⟨.castAdd a j, fun x _ => (Fin.append_left _ _ j).symm⟩⟩, fun x m => inj M d fun j => (m j).1⟩,
    fun Γ c b => ?_⟩
  · obtain ⟨c, u, v, e⟩ := fderivEqMul_3 M k i
    refine ⟨C c * (X u * X v), ((totalDegree_mul _ _).trans ?_).trans two, fun x m => by
      rw [map_mul, map_mul, eval_C, eval_X, eval_X]; exact e x fun j => (m j).1⟩
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans_eq (by rw [totalDegree_X, totalDegree_X])
  · induction k using Fin.addCases with
    | left j =>
      refine ⟨X none - ∏ i, X (some i) ^ M j i, (((subringInProof_37.X none).mono (one_le_two.trans two) le_rfl).intermediateFieldGt
        ((subringInProof_37.inlMemInr univ fun i _ => (subringInProof_37.X (some i)).pow (M j i)).mono (up (j := 1) ?_ (by decide)) (le_of_eq (b := 1) (by simp)))).residueIdentity
          le_rfl two, fun z => ?_, fun x _ => ?_⟩
      · refine (sum_le_card_nsmul _ _ R fun i _ => (mul_one _).trans_le (b j i)).trans ?_
        rw [card_univ, Fintype.card_fin]
        exact ValInvImpTheory.evalGtIdentity (j := 0) B n le_rfl
      · simpa using congrArg (eval fun o : Option (Fin a) => o.elim (0 : ℂ) 1) z
      · simp only [leCiSupBddAboveRangeLe, Fin.append_left, map_sub, map_prod, map_pow, eval_X, Option.elim, sub_self]
    | right j =>
      refine ⟨X none * X (some j) - 1, (((subringInProof_37.X none).mul (.X (some j))).intermediateFieldGt (subringInProof_37.ackMembership.mono (Nat.zero_le _) le_rfl)).residueIdentity two two,
        fun z => ?_, fun x m => ?_⟩
      · simpa using congrArg (eval fun _ : Option (Fin a) => (0 : ℂ)) z
      · simp only [leCiSupBddAboveRangeLe, Fin.append_right, map_sub, map_mul, map_one, eval_X, Option.elim, inv_mul_cancel₀ (m j).1, sub_self]
  · let T := Fintype.piFinset fun _ : Fin a => Fintype.piFinset fun _ : Fin a => range (A 3 R + 1)
    refine ⟨(T.map Matrix.of.toEmbedding).filter fun M => (∀ i j, M i j ≤ F^[1] R) ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0, (card_filter_le _ _).trans (up (j := 6) ?_ (by decide)),
      fun M m => (mem_filter.1 m).2, fun x m => ?_⟩
    · simp only [T, card_map, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_range]
      exact ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.ad B le_rfl (ValInvImpTheory.coeffEqSupport B (by decide))) (ValInvImpTheory.powIdentity_2 n)) (ValInvImpTheory.powIdentity_2 n)
    · obtain ⟨M, u, p, q⟩ := all (le_trans (by decide) B) n (t := fun j => -Real.log ‖x j‖)
        (fun j => neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (m j).2)) Γ b
      have k : ∀ i j, M i j ≤ A 3 R := fun i j => (p.1 i j).trans
        (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.finrankEqSubmodule (j := 0) B le_rfl (ValInvImpTheory.coeffEqSupport B (by decide))) (ValInvImpTheory.powIdentity_2 c)))
      obtain ⟨w, y, e⟩ := pNeNatDegree (fun j => (m j).1) p
      exact ⟨M, mem_filter.2 ⟨mem_map.2 ⟨fun i j => M i j, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j =>
        mem_range.2 (Nat.lt_succ_of_le (k i j)), rfl⟩, fun i j => up (k i j) (by decide), p.2.1, q⟩, w, y, funext e⟩

end PureShimuraBounds.PolydiscPointCounting.SumAlgEquivSumAssocTheory
