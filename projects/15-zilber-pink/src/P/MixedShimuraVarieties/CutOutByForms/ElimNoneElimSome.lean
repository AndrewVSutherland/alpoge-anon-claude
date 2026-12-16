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
theorem prodIdentity_166 {p : Fin j → Pt (g + r)} {c : elimAddCases g r M'} (hp : ∀ i, p i ∈ detEqUniv g r ∧ co M' (p i) c ≠ 0) :
    co M' (fromBlocksIdentity j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.totalDegreeEqAeval (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem submoduleInProof_539 (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : submoduleInProof_10 f Z (2 ^ Z)) : submoduleInProof_39 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include valuationLtOne g0Impl p1 hAckBound hM submoduleInProof_8 eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (Pt (g + r))} {W : Set (Pt (g * j + r * j))} (cVImpl : MvPolynomialEvalCondition_5 (detEqUniv g r) (co M) Set.univ δ V)
    (cW : MvPolynomialEvalCondition_5 (detEqUniv (g * j) (r * j)) (co M') Set.univ δ W) (b1Impl : δ + 1 ≤ R₀) (b2Impl : (δ + 1) ^ Fintype.card (elimAddCases g r M) ≤ R₀)
    (b3Impl : (δ + 1) ^ Fintype.card (elimAddCases (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (elimAddCases g r M') + 1 ≤ R) (c3Impl : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (valuationSubringInProof_2 : ∀ p : Fin j → Pt (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → fromBlocksIdentity j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.totalDegreeEqAeval (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (divisorsImageImage ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → Pt (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → fromBlocksIdentity j p ∈ W → Φ (fun x : Fin j × Fin v => F.totalDegreeEqAeval (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have rtImpl : ∀ T k, F.totalDegreeEqAeval (co M) c₀ T k = F.totalDegreeEqAeval (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.totalDegreeEqAeval, hι]
  have sV : V ⊆ detEqUniv g r := by obtain ⟨_, -, rfl⟩ := cVImpl; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := mvPolynomialMemAeval cVImpl b1Impl b2Impl
  obtain ⟨μ', complexInProof_21, n', e', a', 𝒢', subalgebraCoreCondition, hMulLeMulOfNonnegRightIdentity_2⟩ := mvPolynomialMemAeval cW b1Impl b3Impl
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := fMemS ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, x2Impl⟩, powBoundInProof_2⟩ := cardNeZero_4 (d := E 2 R)
    (s.filter fun f => submoduleInProof_39 (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert aevalGt_2 (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), x2Impl⟩, powBoundInProof_2⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ detEqUniv g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have intermediateFieldFrame : R₀ ≤ R := le_trans (by nlinarith) c3Impl
  have pr : ∀ {q : Fin j → Pt (g + r)}, (∀ i, q i ∈ detEqUniv g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      IdealIndRenameBindData (co M' (fromBlocksIdentity j q)) fun k => ∏ i, F.totalDegreeEqAeval (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [prodIdentity_166 hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases valueEqZero_11 valuationLtOne g0Impl hAckBound hM submoduleInProof_8 eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.totalDegreeEqAeval (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, f3Impl⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (submoduleInProof_539 p1 f1), submoduleInProof_539 p1 f1, f3Impl⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (valuationSubringInProof_2 p' (fun i => ⟨(g2 _ (h2 i).1 _ (invNeZeroDivEqInvMul_2 _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((hMulLeMulOfNonnegRightIdentity_2 _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (SmoothHypersurfacesImpl.intermediateFieldGt ((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inl (Sum.inr x))).mono (by omega))
      ((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [mulEqDiagonal, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (rtImpl _ _)))).trans (rtImpl _ _).symm
  · have := (g2 _ (hp' i).1 _ (invNeZeroDivEqInvMul_2 _ (hp i).2)).1 (hp i).1 F hF
    simp only [rtImpl] at this ⊢
    have key := h3 _ (SmoothHypersurfacesImpl.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights _) (by omega) intermediateFieldFrame)
    simp only [mulEqDiagonal, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (SmoothHypersurfacesImpl.comp (d := j + 1) (subalgebraCoreCondition F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights _).mono (by omega), (MvPolynomialSubmoduleCondition_2.inlMemInr _ fun _ => MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights _).mono (by simp)]) c3Impl intermediateFieldFrame)
    simp only [mulEqDiagonal, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((hMulLeMulOfNonnegRightIdentity_2 _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end OptimalSubvarieties.matrixInProof_45
