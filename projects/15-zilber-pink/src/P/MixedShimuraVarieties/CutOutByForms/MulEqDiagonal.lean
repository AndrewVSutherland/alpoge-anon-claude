import P.MixedShimuraVarieties.CutOutByForms.SmoothHypersurfaces

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl E MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le polynomialIdentity_2 integralBoundEqMin rBound monotoneNatOfLeSuccXBoundLe addIdentity_3)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem isAlgebraicInProof_36 {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : submoduleSubmodule_2 K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := specIff.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem submoduleSubmoduleGtPow {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : submoduleSubmodule_2 K f) (n : ℕ) : submoduleSubmodule_2 K fun x => f x ^ n := by
  simpa using submoduleSubmodule_2.inlMemInr (Finset.range n) fun _ => h
theorem evalEqSum_5 {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k k1Impl k2Impl using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => MixedSiegelBounds.BaseSubalgebraCondition.coeffGtProd (k2Impl i) (k1Impl i) x
theorem fNeSubmodule {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (pairIdentity : f ≠ 0) (b : submoduleInProof_39 Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ submoduleInProof_39 Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← polynomialEqEval_3, ← polynomialEqEval_3, mvPolynomialIdentity_2 ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, k1Impl, k2Impl⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne pairIdentity)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', k1Impl, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, k2Impl, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 k1Impl)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem mvPolynomialMemAeval {V : Set A} {δ R : ℕ} (h : MvPolynomialEvalCondition_5 Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, submoduleInProof_10 F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, IdealIndRenameBindData (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', prodEqMul, -, modelInProof⟩ := MixedSiegelBounds.BaseSubalgebraCondition.aevalIff_4 (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (prodEqMul F h).1, fun T t x ⟨s, s0, mvPolynomialSubring⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (modelInProof x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [mvPolynomialSubring, mvPolynomialIdentity_2 y, s0]
end

theorem mvPolynomialEqOne_5 {M : ℕ} (hM : 0 < M) : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [ThetaGaloisOrbits.mvPolynomialInProof_7, ← mulEqPow_14, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def mulEqDiagonal {α₀ α β : Type} {j M : ℕ} (c : elimAddCases g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → Pt (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × elimAddCases g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.totalDegreeEqAeval (co M) c (p x.1) x.2)
theorem valueEqZero_11 (valuationLtOne : ContainsSpecialLinearCardCondition_3) (g0Impl : F.IdealMvPolynomialCondition_11) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (hAckBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R)
    (hM : 0 < M) (submoduleInProof_8 : OffMonoBaseVarTData g r M (univFilter_2 g M)) (eq : InlInrCondition_4 g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (elimAddCases g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : elimAddCases g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → Pt (g + r)}
    (hp : ∀ i, p i ∈ detEqUniv g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, submoduleInProof_10 f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ detEqUniv g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, SmoothHypersurfacesImpl R f → f (mulEqDiagonal c a₀ a b p) = 0 → f (mulEqDiagonal c a₀ a' b' p') = 0) ∧
      ∀ f, submoduleSubmodule_2 K f → f (mulEqDiagonal c a₀ a' b' p') = 0 → f (mulEqDiagonal c a₀ a b p) = 0 := by
  refine (elimEqZero_2 valuationLtOne g0Impl hAckBound c1 (β := Option (β ⊕ Fin j × elimAddCases g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (Sum.elim b fun x => F.totalDegreeEqAeval (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have R1Impl : 1 ≤ R := le_trans (by norm_num) hAckBound
  have z1Impl : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (SmoothHypersurfacesImpl.intermediateFieldGt (((MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights (Sum.inr none)).pow _).mono c0)
    (MvPolynomialSubmoduleCondition_2.ackMembership.mono (Nat.zero_le _)) R1Impl) (sub_eq_zero.2 (mvPolynomialEqOne_5 hM))
  have z2Impl : ThetaGaloisOrbits.mvPolynomialInProof_7 M - b' none = 0 := h3 _ ((submoduleSubmodule_2.existsArithmeticAbelianHeights (Sum.inr none)).intermediateFieldGt (submoduleSubmodule_2.const (algebraicClosureLeMvPolynomial K (algebraicNumbersIffIsAlgebraic.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 z1Impl]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 p3Impl using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (SmoothHypersurfacesImpl.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × elimAddCases g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact MvPolynomialSubmoduleCondition_2.existsArithmeticAbelianHeights _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 z2Impl] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, primrecGtUnpair⟩, wittVector⟩ := submoduleInProof_8.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (submoduleSubmodule_2.existsArithmeticAbelianHeights (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 primrecGtUnpair x hx)⟩,
      fun o => (wittVector o).imp fun x => nz _⟩)
  have s1 : mulEqDiagonal c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (p3Impl i.1) i.2]
  have s2 : mulEqDiagonal c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M)
      (Sum.elim b fun x : Fin j × elimAddCases g r M => F.totalDegreeEqAeval (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.supportEqAlgebraMap (Sum.map id some)), h3 _ (submoduleSubmoduleGt_3 hf (Sum.map id some))]
end OptimalSubvarieties.matrixInProof_45
