import P.MixedShimuraVarieties.CutOutByForms.MulEqDiagonal

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl E MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le polynomialIdentity_2 integralBoundEqMin rBound monotoneNatOfLeSuccXBoundLe addIdentity_3)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] OptimalSubvarieties.co SiegelOptimalBounds.E
variable (valuationLtOne : ContainsSpecialLinearCardCondition_3) (g0Impl : F.IdealMvPolynomialCondition_11) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {j M M' R v : ℕ} (hAckBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hM : 0 < M') (submoduleInProof_8 : OffMonoBaseVarTData g r M' (univFilter_2 g M'))
  (eq : InlInrCondition_4 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → elimAddCases (g * j) (r * j) M' → elimAddCases g r M'}
  (hπ : ∀ p : Fin j → Pt (g + r), (∀ i, p i ∈ detEqUniv g r) →
    fromBlocksIdentity j p ∈ detEqUniv (g * j) (r * j) ∧ ∀ k, co M' (fromBlocksIdentity j p) k = ∏ i, co M' (p i) (π i k))
  {ι : elimAddCases g r M → elimAddCases g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : elimAddCases g r M} {I : Fin v → elimAddCases g r M}
include hπ in
theorem prodIdentity_104 {p : Fin j → Pt (g + r)} {c : elimAddCases g r M'} (hp : ∀ i, p i ∈ detEqUniv g r ∧ co M' (p i) c ≠ 0) :
    co M' (fromBlocksIdentity j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.totalDegreeEqAeval (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem submoduleInProof_605 (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : submoduleInProof_10 f Z (2 ^ Z)) : submoduleInProof_39 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include valuationLtOne g0Impl p1 hAckBound hM submoduleInProof_8 eq c0 hπ hι
theorem evalIffAeval (al : ∀ T ∈ detEqUniv g r, IsAlgebraicDetIdentityCondition F.AlgebraicNumbersImpl (co M T) (co M' T)) {e w : ℕ} {f : elimAddCases g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, divisorsImageImage e (f c)) (t : elimAddCases g r M → ℂ) (hw : Fintype.card (elimAddCases g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (elimAddCases g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (c3Impl : 1 + (v + 1) * e ≤ R) (ofNatCond : 1 + j ≤ R)
    {p : Fin j → Pt (g + r)} (hp : ∀ i, p i ∈ detEqUniv g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.totalDegreeEqAeval (co M) c₀ (p i) c) fun l => F.totalDegreeEqAeval (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.totalDegreeEqAeval (co M) c₀ (p i) (I l)) ≠ 0) :
    fromBlocksIdentity j p ∈ subringDepGt (g * j) (r * j) M' w (E 2 R) := by
  classical
  have rtImpl : ∀ T k, F.totalDegreeEqAeval (co M) c₀ T k = F.totalDegreeEqAeval (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.totalDegreeEqAeval, hι]
  have hp' : ∀ i, p i ∈ detEqUniv g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => evalEqSum_5 (d1 c)
  simp only [d2, ha, rtImpl] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.totalDegreeEqAeval (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have toXInProof := countableInProof_6 (K := F.AlgebraicNumbersImpl) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : existsIntermediateFieldCountable F.AlgebraicNumbersImpl (Set.range t ∪ Set.range u) = K at toXInProof
  have hSubmoduleBound : IsAlgClosed K := hK ▸ inferInstance
  have arithmeticSchemeSetting : ∀ c, t c ∈ K := fun c => hK ▸ tMembership_7 (Or.inl ⟨c, rfl⟩)
  have cardMatrix : ∀ c, u c ∈ K := fun c => hK ▸ tMembership_7 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 toXInProof).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases valueEqZero_11 valuationLtOne g0Impl hAckBound hM submoduleInProof_8 eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (elimAddCases g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (elimAddCases g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, f3Impl⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := fNeSubmodule (f := rename (Sum.elim Empty.elim id) F) (fun z => f3Impl (by rw [← ev, z, map_zero]))
      (submoduleInProof_605 p1 fun x ρ y1Impl y2 => by rw [ev]; exact f1 _ ρ y1Impl (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (xMemK (isAlgebraicInProof_36 (submoduleSubmodule_2.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul (submoduleSubmodule_2.existsArithmeticAbelianHeights _))
        cardMatrix (t := x) ((polynomialEqEval_3 _ _).trans ((ev _).trans f2)) fun y => z ((polynomialEqEval_3 _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [prodIdentity_104 hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : existsIntermediateFieldCountable K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.totalDegreeEqAeval (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have reprInProof : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ tMembership_7 ⟨.inl o, rfl⟩
  have periodPairDerivWeierstrassP : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine xMemK (isAlgebraicInProof_36 (submoduleSubmodule_2.mprInProof Finset.univ fun m => (submoduleSubmodule_2.const (bL (some (c, m)))).mul
      (submoduleSubmodule_2.inlMemInr Finset.univ fun o => submoduleSubmoduleGtPow (submoduleSubmodule_2.existsArithmeticAbelianHeights o) (m o))) (x := fun l => F.totalDegreeEqAeval (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ tMembership_7 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (SmoothHypersurfacesImpl.mprInProof Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inl (some (c, m))))).mul
        (MvPolynomialSubmoduleCondition_2.inlMemInr Finset.univ fun o : Option (Fin v) => (MvPolynomialSubmoduleCondition_2.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using c3Impl)) (by simpa using c2))
      simp only [mulEqDiagonal, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (submoduleSubmodule_2.mprInProof Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (submoduleSubmodule_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inl (some (c, m))))).mul
        (submoduleSubmodule_2.inlMemInr Finset.univ fun o : Option (Fin v) => submoduleSubmoduleGtPow (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [submoduleSubmodule_2.const (arithmeticSchemeSetting c), submoduleSubmodule_2.existsArithmeticAbelianHeights _]) (m o)))
      simp only [mulEqDiagonal, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (SmoothHypersurfacesImpl.intermediateFieldGt ((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inl (Sum.inr l))).mono (by omega)) (((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inl none))).mul
        (MvPolynomialSubmoduleCondition_2.inlMemInr Finset.univ fun i => MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using ofNatCond)) (by omega))
    simp only [mulEqDiagonal, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => xMemK (isAlgebraicAdjoin_3 (detIdentityLeE (algebraicClosureLeMvPolynomial L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (periodPairDerivWeierstrassP i _) (periodPairDerivWeierstrassP i _)
  rw [← hL] at mem
  have := finrankLeNcard h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (elimAddCases g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end OptimalSubvarieties.matrixInProof_45
