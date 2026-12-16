import P.MixedShimuraVarieties.CutOutByForms.MulEqDiagonal

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MvPolynomialSubgroupCondition_13
open SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.matrixInProof_45 MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (E)
attribute [local irreducible] SiegelOptimalBounds.E

theorem evalIffAeval (valuationLtOne : ContainsSpecialLinearCardCondition_3) (g0Impl : F.IdealMvPolynomialCondition_11) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {κ : Type} [Fintype κ] {j R v e w : ℕ} (hAckBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, divisorsImageImage e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (c3Impl : 1 + (v + 1) * e ≤ R) (ofNatCond : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ submoduleInProof_39 (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => evalEqSum_5 (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have toXInProof := countableInProof_6 (K := F.AlgebraicNumbersImpl) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : existsIntermediateFieldCountable F.AlgebraicNumbersImpl (Set.range t ∪ Set.range u) = K at toXInProof
  have hSubmoduleBound : IsAlgClosed K := hK ▸ inferInstance
  have arithmeticSchemeSetting : ∀ c, t c ∈ K := fun c => hK ▸ tMembership_7 (Or.inl ⟨c, rfl⟩)
  have cardMatrix : ∀ c, u c ∈ K := fun c => hK ▸ tMembership_7 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 toXInProof).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases elimEqZero_2 valuationLtOne g0Impl hAckBound (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, f3Impl⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have psImpl := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ y1Impl y2 => by
      rw [ev]; exact f1 _ ρ y1Impl (by rintro (i | i); exacts [i.elim, y2 i])
    exact fNeSubmodule (f := rename (Sum.elim Empty.elim id) G) (fun z => f3Impl (by rw [← ev, z, map_zero]))
      ⟨psImpl.1, fun m => by exact_mod_cast psImpl.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (xMemK (isAlgebraicInProof_36 (submoduleSubmodule_2.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul (submoduleSubmodule_2.existsArithmeticAbelianHeights _))
        cardMatrix (t := x) ((polynomialEqEval_3 _ _).trans ((ev _).trans f2)) fun y => z ((polynomialEqEval_3 _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : existsIntermediateFieldCountable K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have reprInProof : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ tMembership_7 ⟨.inl o, rfl⟩
  have periodPairDerivWeierstrassP : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine xMemK (isAlgebraicInProof_36 (submoduleSubmodule_2.mprInProof Finset.univ fun m => (submoduleSubmodule_2.const (bL (some (c, m)))).mul
      (submoduleSubmodule_2.inlMemInr Finset.univ fun o => submoduleSubmoduleGtPow (submoduleSubmodule_2.existsArithmeticAbelianHeights o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ tMembership_7 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (SmoothHypersurfacesImpl.mprInProof Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inl (some (c, m))))).mul
        (MvPolynomialSubmoduleCondition_2.inlMemInr Finset.univ fun o : Option (Fin v) => (MvPolynomialSubmoduleCondition_2.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using c3Impl)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (submoduleSubmodule_2.mprInProof Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (submoduleSubmodule_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inl (some (c, m))))).mul
        (submoduleSubmodule_2.inlMemInr Finset.univ fun o : Option (Fin v) => submoduleSubmoduleGtPow (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [submoduleSubmodule_2.const (arithmeticSchemeSetting c), submoduleSubmodule_2.existsArithmeticAbelianHeights _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (SmoothHypersurfacesImpl.intermediateFieldGt ((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inl (Sum.inr l))).mono (by omega)) (((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inl none))).mul
        (MvPolynomialSubmoduleCondition_2.inlMemInr Finset.univ fun i => MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using ofNatCond)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => periodPairDerivWeierstrassP i _)
  rw [← hL] at mem
  have := finrankLeNcard h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end MixedShimuraBounds.MvPolynomialSubgroupCondition_13
