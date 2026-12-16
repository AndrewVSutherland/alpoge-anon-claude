import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.TrdegIntermediateFields.ZpowLeZpowRightOfLeOneOfNotNot

set_option autoImplicit false
namespace UniformPoints.PowLePowRightOfLeOneOptTheory.W
open MvPolynomial IntermediateField Set
theorem fixedFieldMemIcc (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) : UniformPoints.W.NumberFieldSubmoduleCondition := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι _ x top s y i _ rel sub
  have poly := fun (tb : IsTranscendenceBasis k y) θ (m : θ ∈ Submodule.span k (range x)) => (rel (Fintype.card (Option σ)) (by
      choose J hJImpl using range_subset_iff.1 sub
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (Fintype.card_le_of_injective J fun a b e => tb.1.injective ((hJImpl a).symm.trans ((congrArg x e).trans (hJImpl b)))))
    ((fun o : Option σ => o.elim θ y) ∘ (Fintype.equivFin _).symm) (fun j => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm j with
      | none => exact m
      | some a => exact Submodule.subset_span (sub ⟨a, rfl⟩))
    fun q => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 q)).2 (tb.isAlgebraic.1 θ)).elim fun A h =>
      opt (A := rename (Fintype.equivFin (Option σ)).symm A) (s := s) (θ := θ) (y := y) ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 h.1)
        ((totalDegree_rename_le _ _).trans h.2.1) ((aeval_rename _ _ _).trans h.2.2)
  refine ⟨?_, fun O π d u => ?_⟩
  · rcases eq_empty_or_nonempty {O | UniformBounds.IsTranscendenceBasisValuation k O y i} with e | ⟨O, d⟩
    · simp [e]
    obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
    exact (logLeFinrank fun O d => (existsMvPolynomialTotalDegree k K fg σ O y i d).1.imp fun _ h => h.2).trans (Nat.cast_le.2 l)
  obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
  have ixImpl := comapDistinct d u l
  have b1Impl : ∀ p ≠ (0 : MvPolynomial σ k), ∀ n, p.totalDegree ≤ n → O.valuation π ^ (s * n) ≤ O.valuation (aeval y p) := fun p p0 n h => by
    obtain ⟨a, la, e⟩ := valuationIdentity y i _ p p0 (Nat.lt_succ_self _)
    rw [e O d, pow_mul]
    exact (pow_le_pow_left' ixImpl n).trans (pow_le_pow_right_of_le_one' d.2.1.le (la.trans h))
  refine ⟨fun p p0 => b1Impl p p0 _ le_rfl, fun a a0 => (le_total 1 (O.valuation (x a))).elim (pow_le_one' u.2.1.le _).trans fun q => ?_, fun w hw => ?_⟩
  · obtain ⟨Q, LatticeSubmoduleCondition, -, c, e⟩ := poly d.1 _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨m, n, t, m0, -, t0, -, e⟩ := starIdentity O d.1.1 LatticeSubmoduleCondition a0 e
    exact (b1Impl _ m0 s (c m)).trans (e.le.trans ((mul_le_of_le_one_left' (le1Impl d _)).trans ((pow_le_pow_right_of_le_one' q t0).trans_eq (pow_one _))))
  · obtain ⟨comapInProof, -, -, up, -⟩ := uniformBounds k K fg σ O y i d
    obtain ⟨-, D', f', c, mvPolynomialIff⟩ := ValuationLeOneIffPowLePowLeftTheory.evalEqPow vEqZero aevalEqPolynomial isHomogeneousIdentity (up π u) (by rwa [Function.update_self])
    have e := ValuationLeOneIffPowLePowLeftTheory.valuationEqOne_6 f'.dual i (y i)
    rw [Function.update_idem, Function.update_eq_self] at e
    have a := (O.valuation_le_one_iff _).2 (ValuationLeOneIffPowLePowLeftTheory.scalarColumnImage (D := D') w 1 fun a b => (one_mul (D' a (w b))).symm ▸ mvPolynomialIff a _ (hw b))
    have b := ValuationLeOneIffPowLePowLeftTheory.drop comapInProof.2 (mvPolynomialIff i) u (by simpa using f'.dual i i) ((pow_le_pow_right_of_le_one' u.2.1.le s.le_succ).trans ixImpl) d.2.1
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at a
    rw [c w, c y, e, map_mul, map_mul, map_mul, map_pow, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' a).trans b)
end UniformPoints.PowLePowRightOfLeOneOptTheory.W
