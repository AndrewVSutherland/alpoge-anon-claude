import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.EvalRenameContinuousOnPi
import P.PureShimuraBounds.CanonicalModels.EvalNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
open PureShimura Matrix MvPolynomial PureShimura.W PureShimura.W.LtPowSelfAddOneLeExpTheory PureShimura.AlgebraicCoordinates PureShimura.AlgebraicCoordinates.A PureShimura.AlgebraicCoordinates.K Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)

theorem pMembership_19 {Y κ : Type} {X : Set Y} {s : Y → κ → ℂ} {p : κ → ℂ} (h : AevalMatrixCondition X s p) : p ∈ ZcImpl X 1 s := fun P hP => by
  rw [← P.sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun j hj => h j _ (homogeneousComponent_isHomogeneous j P) fun y hy => ?_
  have e : (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval (s y) (homogeneousComponent i P))) = 0 :=
    Polynomial.funext fun l => by
      have := hP _ ⟨y, hy, l, rfl⟩
      rw [← P.sum_homogeneousComponent, map_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (NsmulLeNsmulLeftAddNsmulTheory.evalIff (RingHom.id ℂ) (homogeneousComponent_isHomogeneous i P) l _).symm
  have := congrArg (·.coeff j) e
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true, Polynomial.coeff_zero] using this

variable {D : Dt} {M w : ℕ} {σ : Type} [Fintype σ] {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ}
theorem evalIdentity_39 (finsuppStrictBound : 0 < w) {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y)
    {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {k : ℕ} (subringInProof_505 : ∀ i, D.subringInProof_4 M (k * 1) (θ · i)) {v : σ → ℂ} (hvImpl : v ∈ ZcImpl D.X 1 u) :
    ∃ v' ∈ ZcImpl D.X (Sum.elim (fun _ => w * 1) fun _ => k) fun y => Sum.elim (u y) (θ y), ∀ o, eval v' (X (.inl o)) = v o := by
  have := up (Y := D.X) (w := Sum.elim (fun _ => w * 1) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => hvImpl F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine subringIdentity_3 hT finsuppStrictBound ?_
      rw [← map_pow (polynomialMvPolynomial_6 D.X _ _)]
      refine tMembership_2 (a := w) (k := k) (g := fun j : Fin e => ∑ o, L j o • (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)) (fun j => ?_) ?_ ?_ hT
        fun j => ?_
      · refine (weightedHomogeneousSubmodule ℂ _ w).sum_mem fun o _ => Submodule.smul_mem _ _ ?_
        exact (congrArg _ (mul_one w)).mp (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inl o))
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := subringGtPow (subringInProof_505 i) w
        rw [mul_one] at this
        simp only [map_pow, map_sum, smul_eval, eval_X, Sum.elim_inl, Sum.elim_inr]
        exact it k _ this
      · rw [map_sum]
        exact T.sum_mem fun o _ => (map_smul (polynomialMvPolynomial_6 D.X _ _) _ _).symm ▸ T.smul_mem (hs o) _
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l finsuppStrictBound
    have := evalIff_5.1 hF _ ⟨y, hy, l, rfl⟩
    rw [evalIdentity_19] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul, Pi.one_apply] using this
theorem evalDistinct (c : subalgebraInProof_5 D β cd) (totalDegreeIffEval : IdealMvPolynomialCondition_14) {r' : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r' → ℂ} {𝒯} (b : D.Base M θ 𝒯) (finsuppStrictBound : 0 < w) (isHomogeneousIdentity : ∀ o, D.subringInProof_4 M w (u · o))
    {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y) (n0 : u D.y₀ ≠ 0) :
    ZcImpl D.X 1 u ⊆ closure (addSubgroupLam D.X 1 u) := by
  classical
  intro v hvImpl
  obtain ⟨k, mvPolynomialInProof, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  have subringInProof_505 : ∀ i, D.subringInProof_4 M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n0
  have S : AlgebraicCoordinates.K.IsSymmSubCondition M w (fun y (_ : Fin 1) => u y i) 1 u fun _ => i := ⟨fun o => (mul_one w).symm ▸ isHomogeneousIdentity o, fun _ => rfl, fun _ _ => rfl⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun _ => w * 1) fun _ => k + 1 with hw'
  set u' : MatrixMvPolynomialCondition D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.mvPolynomialEqAdjoin (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.isHomogeneousIdentity _
    · rw [mul_comm]; exact subringInProof_505 _
  obtain ⟨v', v1, v2⟩ := evalIdentity_39 finsuppStrictBound it subringInProof_505 hvImpl
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ AutomorphicForms.P.mvPolynomialEqSum)
  obtain ⟨T, t1, t2⟩ := b.model.aevalIdentity_3 _ AutomorphicForms.P.mvPolynomialEqSum
  have h1 := totalDegreeIffEval _ _ (RingHom.ker_isPrime (polynomialMvPolynomial_6 D.X w' u')) (X (.inl i) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := evalIff_5.1 h _ ⟨_, AutomorphicForms.P.mvPolynomialEqSum, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (evalIff_5.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact subringIdentityDistinct S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (evalIff_5.2 hP)) (i := 0) (left_ne_zero_of_mul (left_ne_zero_of_mul h2) :)
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩

theorem comapIdentity_2 : IsHomogeneousCondition_7 := fun bs totalDegreeIffEval colIdentity f1 D M w κ _ s M0 d3 finsuppStrictBound ⟨isHomogeneousIdentity, zilberPinkConjectureEqToL⟩ => by
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M M0 d3
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := ex colIdentity hβ
  have nz : ∀ y ∈ D.X, s y ≠ 0 := fun y hy e => by
    obtain ⟨k, mvPolynomialInProof, hk⟩ := b.full
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne y hy)
    obtain ⟨C, h⟩ := zilberPinkConjectureEqToL k _ (mul_one k ▸ subringGtPow ((hk 1 (θ · j)).2 ⟨X j, isHomogeneous_X _ j, fun _ _ => (eval_X _).symm⟩) w)
    have := h y hy
    rw [e, norm_zero, zero_pow mvPolynomialInProof.ne', mul_zero, norm_le_zero_iff] at this
    exact pow_ne_zero w hj this
  let e := Fintype.equivFin κ
  obtain ⟨L, l1, l2Impl⟩ := f1 D M w _ (fun y => s y ∘ e.symm) M0 d3 finsuppStrictBound (fun _ => isHomogeneousIdentity _) fun k f h => (zilberPinkConjectureEqToL k f h).imp fun C h y hy => by
    rw [e.symm.surjective.pi_norm_comp]; exact h y hy
  have eL : (fun y => L *ᵥ (s y ∘ e.symm)) = fun y => L.submatrix id e *ᵥ s y := funext fun y => (submatrix_mulVec_equiv L (s y) id e).symm
  rw [eL] at l1 l2Impl
  refine ⟨nz, ⟨_, l1⟩, fun a p ε K k1Impl k2Impl k3 hp e0 => ?_⟩
  have addBound_2 : ContinuousOn s K := (continuousOn_pi.2 fun i => c.mvPolynomialEqSubtype (isHomogeneousIdentity i).1.1).mono k1Impl
  obtain ⟨δ, δ0, hδ⟩ := k2Impl.exists_forall_le' addBound_2.norm fun k hk => norm_pos_iff.2 (nz k (k1Impl hk))
  have hO : IsOpen {x : κ → ℂ | ε * ‖x‖ < ‖a ⬝ᵥ x‖ ∧ ‖x‖ < ‖p‖ + 1} :=
    (isOpen_lt (f := fun x : κ → ℂ => ε * ‖x‖) (g := fun x => ‖a ⬝ᵥ x‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : κ → ℂ => ‖x‖) continuous_norm continuous_const)
  have hC := (k2Impl.prod (isCompact_closedBall (0 : ℂ) ((‖p‖ + 1) / δ))).image_of_continuousOn
    (f := fun q => q.2 • s q.1) (continuousOn_snd.smul (addBound_2.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨q, hq, eq⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * s y o) = l • s y from funext fun o => by simp] at a1 a2 ⊢
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ fixedFieldMemIcc (D.subMembership M) K := by
      by_contra hn
      rw [dotProduct_smul, norm_smul, norm_smul, mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (k3 y ⟨hy, hn⟩) (norm_nonneg _)) (not_le.2 a1)
    rw [show s (arithmeticAction γ x) = D.castGt (γ.1.map Int.cast) x ^ w • s x from funext fun o => (isHomogeneousIdentity o).2 γ hγ x (k1Impl hx), smul_smul] at a2 ⊢
    rw [norm_smul] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩,
        evalDistinct c totalDegreeIffEval b finsuppStrictBound isHomogeneousIdentity (fun k f h => l2Impl _ _ k f (FixedLocusForms.ModCastBetaReduceTheory.maxIdentity M0 d3) (FixedLocusForms.ModCastBetaReduceTheory.arithmeticActionIff.2 h)) (nz _ AutomorphicForms.P.mvPolynomialEqSum) (pMembership_19 hp)⟩)
  refine ⟨q.1, hq.1, q.2, fun z => ?_, eq.symm⟩
  rw [← eq] at e0
  simp [z] at e0

end PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
