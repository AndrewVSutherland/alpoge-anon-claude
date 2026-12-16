import P.PureShimuraVarieties.ProjectiveEmbeddings.ConstMulAtTopDiagPos
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LieRelIndexTheory
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix MvPolynomial
open PureShimura.AutomorphicForms (adjoinEqA)
variable {D D' : Dt} {M : ℕ} {Λ : Subgroup (memPts D.n)} {Y κ κ' ι : Type}

theorem idealEqLog (lv : F.CanonicalHeightsImpl) (ho : CastGtContinuousOnCondition) (nu : PrimrecPrimrecRelCondition_2) (singleMembership : Λ.relIndex (D.subMembership M) ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → D.subMembership M),
    Fintype.card ι = Λ.relIndex (D.subMembership M) ∧ (∃ i, (γ i).1 ∈ Λ) ∧ (∀ i, ∀ y ∈ D.X, D.castGt (adjoinEqA D (γ i).1) y ≠ 0) ∧ ∀ k, ∀ u ∈ minpolyIdentity D,
      matrixInProof_18 D Λ k u → D.subringInProof_4 M (k * Fintype.card ι) fun y => ∏ i, u (arithmeticAction (γ i).1 y) / D.castGt (adjoinEqA D (γ i).1) y ^ k := by
  classical
  have K := (nu D).2 (D.subMembership M) fun _ v => subMembershipMembership lv (subgroupEquiv_2 lv v)
  have : Finite (D.subMembership M ⧸ Λ.subgroupOf (D.subMembership M)) := Nat.finite_of_card_ne_zero singleMembership
  have := Fintype.ofFinite (D.subMembership M ⧸ Λ.subgroupOf (D.subMembership M))
  refine ⟨D.subMembership M ⧸ Λ.subgroupOf (D.subMembership M), this, fun q => q.out⁻¹, Nat.card_eq_fintype_card.symm, ⟨(1 : D.subMembership M), ?_⟩,
    fun i y v => K.valueNeZero_11 _ v, fun k u mulNotMemNonunits l => ?_⟩
  · obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.subMembership M)) 1
    simp only [e, one_mul]
    exact Λ.inv_mem s.2
  let sl := fun γ : D.subMembership M => SubdomainZilberPink.submoduleInProof_10.oneLtValuation (fun γ : D.subMembership M => arithmeticAction γ.1) (fun γ => D.castGt (adjoinEqA D γ.1)) k u γ
  have s1 : ∀ γ δ, ∀ y ∈ D.X, sl γ (arithmeticAction δ.1 y) = D.castGt (adjoinEqA D δ.1) y ^ k * sl (γ * δ) y := fun γ δ y v => by
    simp only [sl, SubdomainZilberPink.submoduleInProof_10.oneLtValuation]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.castGt _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.valueNeZero_11 δ v))]
  have s0 : ∀ s : D.subMembership M, s.1 ∈ Λ → ∀ y ∈ D.X, sl s y = u y := fun s w y v =>
    (div_eq_iff (pow_ne_zero _ (K.valueNeZero_11 s v))).2 ((l s.1 w y v).trans (mul_comm _ _))
  have s2 : ∀ γ : D.subMembership M, ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf (D.subMembership M)).out⁻¹ y = sl γ⁻¹ y := fun γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.subMembership M)) γ
    refine mul_left_cancel₀ (pow_ne_zero k (K.valueNeZero_11 γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ y v, s0 _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ y v, one_mul]
  have s3Impl : ∀ γ, sl γ ∈ minpolyIdentity D := fun γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (arithmeticActionMemMinpolyIdentity ho (subgroupEquiv_2 lv γ.2) mulNotMemNonunits) (pow_mem (fMemMinpolyIdentity (k := 1) nu (arithmeticGt_2 ((ho D).1 _) fun y v => K.valueNeZero_11 γ v)
      (valuationLePow_6.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.aevalIdentity γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.valueNeZero_11 γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) k)
    rwa [inv_pow] at this
  refine ⟨prodDistinct (R := minpolyIdentity D) fun q _ => s3Impl _, fun δ w y v => ?_⟩
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, w⟩⁻¹ : D.subMembership M)) _ _ fun q => (s1 _ ⟨δ, w⟩ y v).trans (congrArg (_ * ·) ?_)
  show _ = sl _ y
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, s2 _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv]
theorem algebraMapIdentity_114 {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z y} (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (c : ad D'.L ℝ z * matrixInProof_4 α = 0 ∧ D'.aevalEqPolynomial (D'.subDep z) = ⊥) (h : D.aevalEqPolynomial (D.subDep y) = ⊥) : D'.aevalEqPolynomial (D'.subDep (matrixInProof_4 α *ᵥ y + z)) = ⊥ := by
  have differentiableOnIdentity : ∀ {E : Dt} {U : CoeffConstantZeroCondition E.n}, E.aevalEqPolynomial U = ⊥ → ∀ a ∈ U, ∀ b ∈ U, ad E.L ℚ a *ᵥ b = 0 := fun e a p b q =>
    (Submodule.mem_bot ℚ).1 (e.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
  have k : ∀ a ∈ (D.subDep y).map α.mulVecLin ⊔ (D'.subDep z ⊓ D'.cenImpl (Submodule.map α.mulVecLin ⊤)),
      ∀ b ∈ (D.subDep y).map α.mulVecLin ⊔ (D'.subDep z ⊓ D'.cenImpl (Submodule.map α.mulVecLin ⊤)), ad D'.L ℚ a *ᵥ b = 0 := fun a p b q => by
    obtain ⟨_, ⟨a, p1, rfl⟩, a', p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨_, ⟨b, q1Impl, rfl⟩, b', q', rfl⟩ := Submodule.mem_sup.1 q
    rw [L.addIdentity_2, add_mulVec, mulVec_add, mulVec_add, differentiableOnIdentity c.2 a' p'.1 b' q'.1, L.cenIff.1 q'.2 _ ⟨a, trivial, rfl⟩, L.mulVecDotProductEq a',
      L.cenIff.1 p'.2 _ ⟨b, trivial, rfl⟩, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← lie, ← mulVec_mulVec, differentiableOnIdentity h a p1 b q1Impl]
    simp
  have le : D'.subDep (matrixInProof_4 α *ᵥ y + z) ≤ (D.subDep y).map α.mulVecLin ⊔ (D'.subDep z ⊓ D'.cenImpl (Submodule.map α.mulVecLin ⊤)) :=
    sInf_le ⟨fun a p b q => by rw [k a p b q]; exact zero_mem _, L.submoduleIdentity_9.ge (Submodule.add_mem_sup
      ((L.submoduleIdentity_3 α).ge ⟨y, L.submoduleIff_9.2 fun _ => And.right, rfl⟩) (L.submoduleIdentity_4.ge ⟨L.submoduleIff_9.2 fun _ => And.right,
        L.toRMemSubmodule.2 fun φ => L.cenIff.2 (by
          rintro _ ⟨x, -, rfl⟩
          rw [L.mulVecDotProductEq, ← L.matrixIdentityMapNegEq, mulVecLin_apply, ← L.matrixIdentity_8, mulVec_mulVec, c.1, zero_mulVec, neg_eq_zero]
          exact funext fun _ => φ.map_zero)⟩))⟩
  exact le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact k a (le p) b (le q)))
theorem hb [Fintype κ] {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) : ∃ C : ℝ, ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : κ → ℂ) 1).exists_bound_of_continuousOn (continuous_eval P).continuousOn
  refine ⟨C, fun x => ?_⟩
  have e : x = (‖x‖ : ℂ) • (‖x‖ : ℂ)⁻¹ • x := by
    by_cases z : x = 0
    · simp [z]
    · rw [smul_inv_smul₀ (by simpa using z)]
  refine (congrArg (‖eval · P‖) e).trans_le ?_
  rw [OptimalSubvarieties.mvPolynomialIdentity_2 h, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real, norm_norm]; exact inv_mul_le_one)) (by positivity)
theorem evalMemS {S : Submodule ℂ (Y → ℂ)} {a : Y → κ → ℂ} {b : Y → κ' → ℂ} {g : Y → ℂ} {n : ℕ}
    (h : ∀ P P', IsHomogeneous P n → IsHomogeneous P' n → (fun y => eval (a y) P * (g y * eval (b y) P')) ∈ S)
    {Q : MvPolynomial (κ × κ') ℂ} (q : Q.IsHomogeneous n) : (fun y => g y * eval (fun i => a y i.1 * b y i.2) Q) ∈ S := by
  have m : ∀ d ∈ Q.support, (monomial d (1 : ℂ)).IsHomogeneous n := fun d u =>
    isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_weight_one]; exact q (mem_support_iff.1 u))
  convert S.sum_mem fun d u => S.smul_mem (Q.coeff d)
    (h _ _ ((m d u).rename_isHomogeneous (f := Prod.fst)) ((m d u).rename_isHomogeneous (f := Prod.snd))) using 1
  funext y
  rw [eval_eq, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, eval_rename, eval_monomial, Finsupp.prod, Function.comp, mul_pow, Finset.prod_mul_distrib]
  ring
theorem equivLeCard [Fintype κ] [Fintype ι] {w : ι → κ → ℂ} (h : ∀ a, w a ≠ 0) : ∃ c, ∀ a, c ⬝ᵥ w a ≠ 0 := by
  classical
  by_contra! n
  have e : ∀ c a, eval c (∑ j, X j * C (w a j)) = c ⬝ᵥ w a := fun c a => by simp [dotProduct]
  obtain ⟨a, -, z⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext (p := ∏ a, ∑ j, X j * C (w a j)) (q := 0) fun c => by
    obtain ⟨a, u⟩ := n c
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ a) ((e c a).trans u))
  exact h a (funext fun j => (single_one_dotProduct j _).symm.trans ((e _ a).symm.trans (by rw [z, map_zero]; rfl)))
theorem zeroLocusNeEval {f : Polynomial ℂ} {n : ℕ} (h : f.natDegree ≤ n) (t : ℂ) : f.eval t = ∑ i ∈ Finset.range (n + 1),
    f.eval (i : ℂ) * ∏ j ∈ (Finset.range (n + 1)).erase i, ((i - j : ℂ)⁻¹ * (t - j)) := by
  refine (congrArg _ (Lagrange.eq_interpolate (s := Finset.range (n + 1)) (v := fun i => (i : ℂ)) Nat.cast_injective.injOn
    (Polynomial.degree_le_natDegree.trans_lt (by rw [Finset.card_range]; exact_mod_cast Nat.lt_succ_of_le h)))).trans ?_
  simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
theorem centerInvariant [Fintype κ'] {S : Set Y} {a : Y → κ → ℂ} {e n : ℕ} (c : κ' → ℂ) (i₀ : κ') (a₀ : κ) {f : Y → Polynomial ℂ}
    (fd : ∀ y, (f y).natDegree ≤ n) (H : ∀ t, ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous e ∧ ∀ y ∈ S, (f y).eval t = eval (a y) H) :
    ∃ P : MvPolynomial (κ × κ') ℂ, P.IsHomogeneous (1 + (e + n)) ∧ ∀ y ∈ S, ∀ (σ : ℂ) (u : κ' → ℂ),
      eval (fun i => (σ • a y) i.1 * u i.2) P = ((σ • a y) a₀ * u i₀) ^ (n + 1) * (u i₀ * σ) ^ e * (f y).eval (c ⬝ᵥ u / u i₀) := by
  choose H h1 h2 using H
  have cd : ∀ i ∈ Finset.range (n + 1), ((Finset.range (n + 1)).erase i).card = n := fun i u => by
    rw [Finset.card_erase_of_mem u, Finset.card_range, Nat.add_sub_cancel]
  refine ⟨X (a₀, i₀) * ∑ i ∈ Finset.range (n + 1), rename (·, i₀) (H i) * ∏ j ∈ (Finset.range (n + 1)).erase i,
    C (i - j : ℂ)⁻¹ * (∑ l, C (c l) * X (a₀, l) - C (j : ℂ) * X (a₀, i₀)), (isHomogeneous_X _ _).mul (IsHomogeneous.sum _ _ _ fun i u =>
      (h1 i).rename_isHomogeneous.mul ?_), fun y v σ u => ?_⟩
  · have := IsHomogeneous.prod ((Finset.range (n + 1)).erase i) _ (fun _ => 1) fun j _ => (((IsHomogeneous.sum .univ _ 1
      fun l _ => (isHomogeneous_X ℂ (a₀, l)).C_mul (c l)).sub ((isHomogeneous_X ℂ (a₀, i₀)).C_mul (j : ℂ))).C_mul (i - j : ℂ)⁻¹)
    rwa [← Finset.card_eq_sum_ones, cd i u] at this
  by_cases z : u i₀ = 0
  · simp [z]
  rw [map_mul, eval_X, map_sum, zeroLocusNeEval (fd y), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i w => ?_
  have e1 : eval (fun i => (σ • a y) i.1 * u i.2) (rename (·, i₀) (H i)) = (u i₀ * σ) ^ e * (f y).eval (i : ℂ) := by
    rw [eval_rename, h2 _ y v, ← OptimalSubvarieties.mvPolynomialIdentity_2 (h1 i)]
    exact congrArg (eval · _) (funext fun l => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  have e2 : ∀ j : ℕ, eval (fun i => (σ • a y) i.1 * u i.2) (C (i - j : ℂ)⁻¹ * (∑ l, C (c l) * X (a₀, l) - C (j : ℂ) * X (a₀, i₀))) =
      (σ • a y) a₀ * u i₀ * ((i - j : ℂ)⁻¹ * (c ⬝ᵥ u / u i₀ - j)) := fun j => by
    simp only [map_mul, map_sub, map_sum, eval_C, eval_X, mul_left_comm (c _), ← Finset.mul_sum]
    rw [show ∑ l, c l * u l = c ⬝ᵥ u / u i₀ * u i₀ from (div_mul_cancel₀ _ z).symm]
    ring
  rw [map_mul, map_prod, e1, Finset.prod_congr rfl fun j _ => e2 j, Finset.prod_mul_distrib, Finset.prod_const, cd i w]
  ring
def submoduleInProof_342 (Λ : Subgroup (memPts D.n)) (k : ℕ) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := {f | f ∈ minpolyIdentity D ∧ matrixInProof_18 D Λ k f}
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => (mul_zero _).symm⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun γ u y v => (congrArg₂ (· + ·) (a.2 γ u y v) (b.2 γ u y v)).trans (mul_add _ _ _).symm⟩
  smul_mem' c _ a := ⟨mul_mem (minpolyIdentityMembership c) a.1, fun γ u y v => (congrArg (c * ·) (a.2 γ u y v)).trans (mul_left_comm _ _ _)⟩
theorem subringGtMvPolynomial {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {k j n : ℕ} (h : ∀ i, D.subringInProof_4 M k (θ · i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j)
    (e : n = k * j) : D.subringInProof_4 M n fun y => eval (θ y) P := ⟨mvPolynomialMemMinpolyIdentity (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((OptimalSubvarieties.mvPolynomialIdentity_2 p _ (θ y)).trans (by rw [e, pow_mul]))⟩
theorem ringHomEqSupport [Fintype ι] (a b c d : ι → ℂ) (q w : ℕ) : ∃ f : Polynomial ℂ, f.natDegree ≤ w * (Fintype.card ι * q) ∧
    ∀ s, f.eval s = (∏ i, a i * (b i - c i * s) ^ q / d i) ^ w := by
  have h : ∀ i, (Polynomial.C (a i / d i) * (Polynomial.C (b i) - Polynomial.C (c i) * Polynomial.X) ^ q).natDegree ≤ q := fun i =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le_of_le (m := 1) q (by compute_degree)).trans_eq (mul_one q))
  have := Polynomial.natDegree_pow_le_of_le w ((Polynomial.natDegree_prod_le _ _).trans
    (Finset.sum_le_card_nsmul .univ _ q fun i _ => h i))
  rw [Finset.card_univ, smul_eq_mul] at this
  refine ⟨_, this, fun s => ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, div_mul_eq_mul_div]
theorem pNeNatDegree_2 (lv : F.CanonicalHeightsImpl) (ho : CastGtContinuousOnCondition) (nu : PrimrecPrimrecRelCondition_2) [Fintype κ'] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {t : MatrixMvPolynomialCondition D.n ℝ → κ' → ℂ} {w k q : ℕ}
    (singleMembership : Λ.relIndex (D.subMembership M) ≠ 0) (finsuppStrictBound : 0 < w) (q0 : 0 < q) (t0 : ∀ y ∈ D.X, t y ≠ 0)
    (full : ∀ j f, D.subringInProof_4 M (w * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P)
    (G : ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G : _ → ℂ, (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ P : MvPolynomial κ' ℂ, P.IsHomogeneous q →
      (fun y => G y * eval (t y) P) ∈ submoduleInProof_342 Λ k) {x} (hx : x ∈ D.X) {σ : ℂ} (n : σ • θ x ≠ 0) {u : κ' → ℂ} (u0 : u ≠ 0)
    (h : ∀ P : MvPolynomial (κ × κ') ℂ, P.IsHomogeneous (1 + (k * Λ.relIndex (D.subMembership M) + w * (Λ.relIndex (D.subMembership M) * q))) →
      (∀ y ∈ D.X, eval (fun i => θ y i.1 * t y i.2) P = 0) → eval (fun i => (σ • θ x) i.1 * u i.2) P = 0) :
    ∃ γ ∈ D.subMembership M, SiegelModularVarieties.IdealIndRenameBindData (t (arithmeticAction γ x)) u := by
  classical
  by_contra! valuationSubringInProof_2
  obtain ⟨ι, _, γ, cd, ⟨i₁, h₁⟩, j0Impl, N⟩ := idealEqLog lv ho nu singleMembership
  obtain ⟨i₀, hi : u i₀ ≠ 0⟩ := Function.ne_iff.1 u0
  obtain ⟨a₀, ha : (σ • θ x) a₀ ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨c, hc⟩ := equivLeCard (w := fun i => u i₀ • t (arithmeticAction (γ i).1 x) - t (arithmeticAction (γ i).1 x) i₀ • u) fun i e => by
    replace e := sub_eq_zero.1 e
    have z := left_ne_zero_of_smul (e.symm.trans_ne (smul_ne_zero hi (t0 _ (arithmeticActionMembership lv (γ i).2 hx))))
    exact valuationSubringInProof_2 _ (γ i).2 ⟨_, mul_ne_zero (inv_ne_zero z) hi, by rw [mul_smul, e, inv_smul_smul₀ z]⟩
  obtain ⟨G, g1, g2⟩ := G (Finset.univ.image fun i => arithmeticAction (γ i).1 x) (by
    rw [Finset.coe_image]; rintro _ ⟨i, -, rfl⟩; exact arithmeticActionMembership lv (γ i).2 hx)
  have continuousLinearMapInProof : ∀ s, (fun y => G y * (c ⬝ᵥ t y - t y i₀ * s) ^ q) ∈ submoduleInProof_342 Λ k := fun s => by
    simpa [dotProduct, mul_comm s] using g2 _ ((one_mul q ▸ ((IsHomogeneous.sum .univ _ 1 fun l _ =>
      (isHomogeneous_X ℂ l).C_mul (c l)).sub ((isHomogeneous_X ℂ i₀).C_mul s)).pow q :))
  choose f fd ringHomEqMatrix using fun y => ringHomEqSupport (fun i => G (arithmeticAction (γ i).1 y)) (fun i => c ⬝ᵥ t (arithmeticAction (γ i).1 y)) (fun i => t (arithmeticAction (γ i).1 y) i₀)
    (fun i => D.castGt (adjoinEqA D (γ i).1) y ^ k) q w
  obtain ⟨P, p1, p2⟩ := centerInvariant (S := D.X) (a := θ) (e := k * Fintype.card ι) c i₀ a₀ fd fun s => full _ _ (by
    simpa only [ringHomEqMatrix, map_pow, eval_X] using subringGtMvPolynomial (θ := fun y (_ : Unit) => _) (fun _ => N k _ (continuousLinearMapInProof s).1 (continuousLinearMapInProof s).2)
      (isHomogeneous_X_pow () w) (mul_comm w _))
  refine (p2 x hx σ u).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hi))
    (pow_ne_zero _ (mul_ne_zero hi (left_ne_zero_of_smul n)))) ((ringHomEqMatrix _ _).trans_ne (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ =>
      div_ne_zero (mul_ne_zero (g1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (pow_ne_zero _ fun e => hc i ?_))
        (pow_ne_zero _ (j0Impl i x hx)))))) (h P (cd ▸ p1) fun y v => ?_)
  · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_eq_zero.1 e, smul_eq_mul, smul_eq_mul, mul_left_comm,
      mul_div_cancel₀ _ hi, sub_self]
  have := p2 y v 1 (t y)
  rw [one_smul] at this
  rw [this]
  by_cases z : t y i₀ = 0
  · simp [z]
  refine mul_eq_zero_of_right _ ((ringHomEqMatrix _ _).trans ((pow_eq_zero_iff finsuppStrictBound.ne').2 (Finset.prod_eq_zero (Finset.mem_univ i₁)
    (div_eq_zero_iff.2 (.inl (((continuousLinearMapInProof _).2 _ h₁ y v).trans ?_))))))
  simp only [mul_div_cancel₀ _ z, sub_self, zero_pow q0.ne', mul_zero]
end PureShimuraBounds.CanonicalModels.LieRelIndexTheory
