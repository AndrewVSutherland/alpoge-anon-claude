import P.SiegelThetaBounds.ThetaCharacteristics.Clear

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial

theorem prodInProof_8 {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, HsImpl T (f x) D B) (hn : s.card ≤ n) : HsImpl T (s.map f).prod (n * D) (B ^ n) := by
  refine HsImpl.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (HsImpl.ackMembership : HsImpl T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem mvPolynomialNeMetric (h3 : H3Impl) (h4 : CharZeroIsAlgClosedCondition_2) : SubsemiringDepCondition := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (submoduleMatrix_5 T) L := normalInProof
  have hi : IsIntegral (submoduleMatrix_5 T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, valuationLtOne_3, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (submoduleMatrix_5 T) u).map (algebraMap (submoduleMatrix_5 T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have RangeIsAlgClosedCondition : P.natDegree = asIdealEqP T u := by rw [hP, natDegree_map]; rfl
  have idealInProof_3 : P.roots.card ≤ asIdealEqP T u := RangeIsAlgClosedCondition ▸ card_roots' P
  have hSeparableEqMinpoly : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have valueNeZero_14 : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, HsImpl T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := submoduleMatrix_5 T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.subgroupEquiv_2 g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, HsImpl T (P.derivative.eval x) (asIdealEqP T u * D) ((2 * B) ^ asIdealEqP T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact prodInProof_8 h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).intermediateFieldGt (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans idealInProof_3)
  have hAevalDistinctEqDerivative : aevalDistinct T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, HsImpl T (s.map P.derivative.eval).prod (asIdealEqP T u ^ 2 * D) ((2 * B) ^ asIdealEqP T u ^ 2) := by
    intro s hs
    have := prodInProof_8 (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans idealInProof_3)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : mvPolynomialInProof_8 T (resultant p p.derivative (asIdealEqP T u) (asIdealEqP T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (asIdealEqP T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, RangeIsAlgClosedCondition] at this
    rw [← resultant_map_map, ← derivative_map, valuationLtOne_3, ← hP, this]
  refine ⟨hAevalDistinctEqDerivative ▸ hd u valueNeZero_14, resultant p p.derivative (asIdealEqP T u) (asIdealEqP T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact hSeparableEqMinpoly.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ aevalMemAdjoin (submoduleMatrix_5 T) (intermediateFieldSubsetAdjoinMem T) _) (hm _ le_rfl)
    rwa [← injectiveInProof_14 hT.1 (e.trans hΔ.symm)]
  · rw [hAevalDistinctEqDerivative]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) valueNeZero_14).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (injectiveInProof_14 hT.1) (hq.trans valuationLtOne_3.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ asIdealEqP T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end SiegelModularVarieties.IntegralClosureBounds
