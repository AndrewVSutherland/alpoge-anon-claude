import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.RangeRestrictExtRat

set_option autoImplicit false
open MvPolynomial ProjectiveVarieties.D.ModelSpecCondition

namespace ProjectiveVarieties.D

theorem topCharZeroMap : SmoothHypersurfacesBGtSummandData → CharZeroAdjoinCondition_6 := by
  classical
  intro _ μ ι K _ _ _ s a ψ Γ T ⟨⟨e, he⟩, d, valuationLtOne⟩ fg E _ _ p x τ top natDegreeEqQ
  have evalEqZero_5 : ∀ (L : Type) [Field L] [CharZero L] (y : ι → L) γ P, eval γ (G a y P) = aeval (matrixEqExp a γ y) P := fun L _ _ => ev a
  obtain ⟨q, u, w, u0, w1Impl, w2Impl, singleMembership⟩ := natDegreeEqQ K (insert 2⁻¹ T) fg
  by_cases st : ∀ P, aeval x P = 0 → G a x P = 0
  swap
  · obtain ⟨P, p0, n⟩ := not_forall₂.1 st
    obtain ⟨β, n⟩ := ne_zero_iff.1 n
    refine ⟨(mvPolynomialInProof_10 a P).coeff β, u, fun i => w (.inl i), by rw [map_mul, ← co]; exact mul_ne_zero n u0, w1Impl,
      Set.finite_empty.subset fun v ⟨S, o, sl, y, m, h, _⟩ => h ?_⟩
    rw [map_mul, ← co, aevalIdentity_16 d (R := G a y P) fun γ k => (evalEqZero_5 K y _ P).trans (sl _ ((o.1 y m).1 γ k) P p0)]
    exact zero_mul _
  refine ⟨1, u, fun i => w (.inl i), by rwa [one_mul], w1Impl, (singleMembership.image (· ∘ Sum.inl)).subset fun v ⟨S, o, sl, y, m, h, hvImpl⟩ =>
    ⟨fun i => aeval y (w i) / aeval y u, fun O t => ?_, (funext hvImpl).symm⟩⟩
  rw [one_mul] at h
  obtain ⟨y', m', g'⟩ := o.2 O fun c k => t c (Finset.mem_insert_of_mem k)
  obtain ⟨l, hl⟩ := g'.2
  have analyticAtInProof : aeval x (ψ l) ≠ 0 := fun z => by
    rw [sl y' m' _ z, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨q', u', w', a0, a1, -, a2⟩ := natDegreeEqQ E (insert 2⁻¹ ({aeval x (ψ l), (aeval x (ψ l))⁻¹} ∪ Finset.univ.image x))
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, top]⟩
  have lieLeNorm := fun i => low he top st (Set.forall_mem_range.2 fun b => ⟨w' (.inl b), u', a0, a1 b, fin he d a0 (a2.image (· (.inl b))) fun γ k n =>
    ⟨fun i => eval (Rat.cast ∘ γ) (G a x (w' i)) / eval (Rat.cast ∘ γ) (G a x u'), fun O t => by
      have sigInProof : ∀ i, x i ∈ O := fun i => t _ (by simp)
      simp only [evalEqZero_5] at n ⊢
      refine ⟨_, fun P z => (evalEqZero_5 E x _ P).symm.trans ((congrArg _ (st P z)).trans (map_zero _)), n, valuationLtOne E O x (t _ (Finset.mem_insert_self _ _)) ⟨sigInProof, l, ?_⟩ γ k,
        fun i => (mul_div_cancel₀ _ n).symm⟩
      have b1Impl := (O.valuation_le_one_iff _).2 (t (aeval x (ψ l))⁻¹ (by simp))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 analyticAtInProof))] at b1Impl
      exact ((O.valuation_le_one_iff _).2 (t _ (by simp))).antisymm b1Impl, rfl⟩⟩) u0 (w2Impl i)
  obtain ⟨γ₀, e₀⟩ := (o.1 y' m').2 y m
  obtain ⟨γ, k, n⟩ := not_forall₂.1 (mt (aevalIdentity_16 d (R := G a y' u)) fun z => h (by rw [e₀, ← evalEqZero_5, z, map_zero]))
  rw [evalEqZero_5] at n
  have m₂ := (o.1 y' m').1 γ k
  refine ⟨_, sl _ m₂, n, valuationLtOne K O y' (t _ (Finset.mem_insert_self _ _)) g' γ k, fun i => ?_⟩
  obtain ⟨γ₁, e₁⟩ := (o.1 y m).2 _ m₂
  have := congrArg (eval γ₁) ((lieLeNorm i).aevalIdentity_2 a (sl y m))
  rw [map_mul, map_mul, eval_C, eval_C, evalEqZero_5, evalEqZero_5, ← e₁] at this
  beta_reduce
  rw [← mul_div_assoc, eq_div_iff h, mul_comm, this, mul_comm]

end ProjectiveVarieties.D
