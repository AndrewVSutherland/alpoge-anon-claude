import P.MixedShimuraVarieties.MixedCaseAssembly.MvPolynomial

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AdelicGaloisAction.DeprecatedSepTheory
open Matrix Complex Set Filter Topology MvPolynomial Metric PureShimura.mvPolynomialInProof_2
open SiegelModularVarieties (IdealIndRenameBindData)
variable {D D' E : Dt} {κ κ' : Type} {M k j : ℕ} {Λ : Subgroup (memPts D.n)} {Λ' : Subgroup (memPts D'.n)}

theorem existsNumberFieldFinrank [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (a : ι → Fin j → κ), ∀ x, eval x P = ∑ i, c i * ∏ l, x (a i l) := by
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, fun x => ?_⟩
  rw [eval_eq', ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => congrArg _ (((e d).symm.prod_comp fun p => x p.1).trans ?_).symm
  simp [Fintype.prod_sigma]
theorem isHomogeneousEqSum {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin j → κ) : ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous j ∧
    ∀ x, eval x H = ∑ i, c i * ∏ l, x (a i l) :=
  ⟨∑ i, C (c i) * ∏ l, X (a i l), IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => X (a i l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _) _,
    fun x => by simp⟩
theorem logHeightBound [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨ι, _, c, a, e⟩ := existsNumberFieldFinrank h
  refine ⟨∑ i, ‖c i‖ + 1, by positivity, fun x => ?_⟩
  rw [e, add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left ((show ∏ l, ‖x (a i l)‖ ≤ ∏ _l : Fin j, ‖x‖ by
    gcongr with l; exact norm_le_pi_norm x _).trans_eq (by simp)) (norm_nonneg _)
theorem valuationBound [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem rtImpl {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (b0Impl : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 b0Impl (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem natDegreeBound {ε A B p q C : ℝ} (c0 : 0 < C) (b0Impl : 0 < B) (p0 : 0 ≤ p) (h : ε * (A * B) ≤ p * q) (hq : q ≤ C * B) :
    ε / C * A ≤ p := by
  rw [div_mul_eq_mul_div, div_le_iff₀ c0]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hq p0]) b0Impl
theorem evalIffAeval {x y : κ → ℂ} {g g' s : ℂ} (x0 : x ≠ 0) (g0Impl : g ≠ 0) (s0 : s ≠ 0) (h : ∀ i, y i * g' = s * (x i * g)) :
    IdealIndRenameBindData x y := by
  have : g' ≠ 0 := fun z => x0 (_root_.funext fun i => by simpa [z, s0, g0Impl] using (h i).symm)
  refine ⟨s * g / g', div_ne_zero (mul_ne_zero s0 g0Impl) this, _root_.funext fun i => ?_⟩
  show y i = s * g / g' * x i
  rw [div_mul_eq_mul_div, eq_div_iff this, h]
  ring
theorem isHomogeneousEqEval {f : ℂ → κ → ℂ} (g : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ g 0)
    (g0Impl : g 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * g t) 0 = s * (f 0 i * g 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv g 0 / g 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * g 0 + f 0 i * deriv g 0 = s * (f 0 i * g 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ g0Impl ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv g 0) g0Impl
theorem differentiableAtGt_2 {y f} (a : D.MetricBallCondition y) (h : D.OpensDifferentiableAtToMulData f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem comapIffValuation {e : ℕ} (x : κ → ℂ) (i c : κ) : ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * x c ^ e := by
  simp [Fin.prod_univ_succ]

variable [Fintype κ] [Fintype κ'] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ}
theorem aevalIdentity_18 (B : SubgroupMemPtsMvPolynomialDerivData D M Λ k θ) {e : ℕ} (e0 : 0 < e) : SubgroupMemPtsMvPolynomialDerivData D M Λ (k * e) fun x (I : Fin e → κ) => ∏ l, θ x (I l) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 e0
  obtain ⟨mvPolynomialInProof, m0, maxLeMaxRightMap, mm, isHomogeneousIdentity⟩ := B.isHomogeneousIdentity
  refine ⟨⟨mul_pos mvPolynomialInProof e0, m0, maxLeMaxRightMap, mm, fun I => ⟨prodDistinct (R := minpolyIdentity D) fun l _ => (isHomogeneousIdentity (I l)).1, fun γ g y v => ?_⟩⟩,
    fun y u y' v ⟨s, s0, h⟩ => ?_, fun y a s h => ?_, fun x u => ?_⟩
  · have l : ∀ i, θ (arithmeticAction γ y) i = _ * θ y i := fun i => (isHomogeneousIdentity i).2 γ g y v
    simp only [l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · obtain ⟨c, c0, -⟩ := valuationBound (mvPolynomialNeZero_2 B u)
    exact B.sep y u y' v (evalIffAeval (mvPolynomialNeZero_2 B u) (pow_ne_zero e c0) s0 fun i => (comapIffValuation _ i c).symm.trans
      ((congrFun h (Fin.cons i fun _ => c)).trans (congrArg (s * ·) (comapIffValuation _ i c))))
  · obtain ⟨c, c0, -⟩ := valuationBound (mvPolynomialNeZero_2 B (a.2.1 0 (mem_ball_self one_pos)))
    exact B.imm y a _ (isHomogeneousEqEval (fun t => θ (y t) c ^ e) (fun i => differentiableAtGt_2 a (isHomogeneousIdentity i).1.1) ((differentiableAtGt_2 a (isHomogeneousIdentity c).1.1).pow e)
      (pow_ne_zero e c0) fun i => by simpa only [comapIffValuation] using h (Fin.cons i fun _ => c))
  obtain ⟨j, h, j0Impl, h1, h2, h3⟩ := B.mvPolynomialIffAeval x u
  obtain ⟨ι, _, c, a, n⟩ := existsNumberFieldFinrank h1
  obtain ⟨H, H1, H2⟩ := isHomogeneousEqSum (fun I : Fin (e + 1) → ι => ∏ r, c (I r)) fun I l r => a (I r) l
  have H3Impl : ∀ x : κ → ℂ, eval (fun I => ∏ l, x (I l)) H = eval x h ^ (e + 1) := fun x => by
    rw [H2, n, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  refine ⟨j, H, j0Impl, H1, (H3Impl _).trans_ne (pow_ne_zero _ h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w _ => b.2.2 y v (rtImpl e0.ne' ε0 (by positivity) (norm_nonneg _) ?_) (mvPolynomialNeZero_2 B v)⟩⟩
  obtain ⟨c, -, c1⟩ := valuationBound (mvPolynomialNeZero_2 B v)
  rw [← norm_pow (eval _ _), ← H3Impl, pow_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) ε0.le) w
  exact (pow_le_pow_left₀ (norm_nonneg _) c1 _).trans (le_of_eq_of_le (by simp)
    (norm_le_pi_norm (fun I : Fin (e + 1) → κ => ∏ l, θ y (I l)) fun _ => c))
theorem finrankEqSubmodule (B : SubgroupMemPtsMvPolynomialDerivData D M Λ k θ) {x} (u : x ∈ D.X) : ∃ j, 0 < j ∧ ∀ n J, 0 < n → J = j * n → ∃ h : MvPolynomial κ ℂ,
    h.IsHomogeneous J ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X, ε * ‖θ y‖ ^ J ≤ ‖eval (θ y) h‖ → y ∈ fixedFieldMemIcc Λ K := by
  obtain ⟨j, h, j0Impl, h1, h2, h3⟩ := B.mvPolynomialIffAeval x u
  refine ⟨j, j0Impl, ?_⟩
  rintro n _ n0 rfl
  exact ⟨h ^ n, h1.pow n, (map_pow _ h n).trans_ne (pow_ne_zero n h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w => b.2.2 y v (rtImpl n0.ne' ε0 (by positivity) (norm_nonneg _)
      (by rwa [map_pow, norm_pow, pow_mul] at w)) (mvPolynomialNeZero_2 B v)⟩⟩

def diagonalFMembership (E D : Dt) (p : Fin D.n → Fin E.n) : Prop :=
  ∀ z ∈ E.X, (fun i => z (p i)) ∈ D.X ∧ (fun i => E.co E.y₀ z (p i)) = D.co D.y₀ fun i => z (p i)
theorem diagonalFMembership.minpolyIdentity {p} (h : diagonalFMembership E D p) {f} (a : f ∈ D.castGtDet) : (fun z => f fun i => z (p i)) ∈ minpolyIdentity E :=
  let ⟨⟨φ, a1, a2⟩, C, k, a3⟩ := a
  ⟨⟨fun ξ => φ fun i => ξ (p i), a1.comp (differentiable_pi.2 fun i => differentiable_apply (p i)).differentiableOn
    (forall_mem_image.2 fun z u => ⟨_, (h z u).1, (h z u).2.symm⟩), fun z u => (a2 _ (h z u).1).trans
      (congrArg φ (h z u).2.symm)⟩, |C|, k, fun z u => (a3 _ (h z u).1).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (p i))) k) (by positivity) (abs_nonneg C))⟩
theorem diagonalFMembership.imm {p} (h : diagonalFMembership E D p) (B : SubgroupMemPtsMvPolynomialDerivData D M Λ k θ) {z} (a : E.MetricBallCondition z) {s : ℂ} (hd : ∀ i,
    deriv (fun t => θ (fun i => z t (p i)) i) 0 = s * θ (fun i => z 0 (p i)) i) (i) :
    deriv (fun t => E.co E.y₀ (z t) (p i)) 0 = 0 := by
  have e := fun i t u => congrFun (h _ (a.2.1 t u)).2 i
  by_cases c : ∃ t ∈ ball (0 : ℂ) 1, (fun i => z t (p i)) ≠ fun i => z 0 (p i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) (e i))).trans (B.imm (fun t i => z t (p i))
      ⟨fun j => (a.1 (p j)).congr fun t u => (e j t u).symm, fun t u => (h _ (a.2.1 t u)).1, c⟩ s hd i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => (e i t u).trans
      (congrArg (D.co D.y₀ · i) (by_contra fun n => c ⟨t, u, n⟩)))).trans (deriv_const 0 (D.co D.y₀ (fun i => z 0 (p i)) i))

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem inlIdentity_8 {R : Type} (x : MatrixMvPolynomialCondition D.n R) (x' : MatrixMvPolynomialCondition D'.n R) : (fun i => degreeOfEqMinpoly e x x' (e (.inl i))) = x :=
  _root_.funext fun i => by simp [degreeOfEqMinpoly]
theorem inrIdentity_3 {R : Type} (x : MatrixMvPolynomialCondition D.n R) (x' : MatrixMvPolynomialCondition D'.n R) : (fun i => degreeOfEqMinpoly e x x' (e (.inr i))) = x' :=
  _root_.funext fun i => by simp [degreeOfEqMinpoly]
theorem zIdentity_47 (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (z : MatrixMvPolynomialCondition E.n ℝ) : ∃ x x', z = degreeOfEqMinpoly e x x' :=
  ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), _root_.funext (e.surjective.forall.2 (Sum.rec (fun i => by simp [degreeOfEqMinpoly])
    fun i => by simp [degreeOfEqMinpoly]))⟩
omit [Fintype κ] [Fintype κ'] in
theorem mulIdentity_345 (x x') : intermediateFieldIdentity e θ θ' (degreeOfEqMinpoly e x x') = fun p => θ x p.1 * θ' x' p.2 := _root_.funext fun p => by
  rw [intermediateFieldIdentity, inlIdentity_8, inrIdentity_3]
theorem castIdentity_5 (R : Type) [CommRing R] (A : FlipCondition D.n ℤ) (B : FlipCondition D'.n ℤ) :
    (fromBlocksIdentity e A B).map (Int.cast : ℤ → R) = fromBlocksIdentity e (A.map Int.cast) (B.map Int.cast) := by
  simp [fromBlocksIdentity, submatrix_map, fromBlocks_map, ← submatrix_map, Matrix.map_zero _ Int.cast_zero]
theorem arithmeticActionIdentity_74 {γ : memPts E.n} {a : memPts D.n} {b : memPts D'.n} (h : γ.1 = fromBlocksIdentity e a.1 b.1) (x x') :
    arithmeticAction γ (degreeOfEqMinpoly e x x') = degreeOfEqMinpoly e (arithmeticAction a x) (arithmeticAction b x') := by
  rw [arithmeticAction, h, castIdentity_5, fromBlocksIdentity, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  exact congrArg (· ∘ e.symm) (congrArg₂ Sum.elim
    ((congrArg₂ (· + ·) (congrArg _ (inlIdentity_8 x x')) (zero_mulVec _)).trans (add_zero _))
    ((congrArg₂ (· + ·) (zero_mulVec _) (congrArg _ (inrIdentity_3 x x'))).trans (zero_add _)))
theorem inlGtInr (lp : SubMembershipMemPtsCondition) (p : SubgroupZModCondition_2 e) : (diagonalFMembership E D fun i => e (.inl i)) ∧ diagonalFMembership E D' fun i => e (.inr i) := by
  refine ⟨fun z u => ?_, fun z u => ?_⟩ <;> obtain ⟨x, x', rfl⟩ := zIdentity_47 e z <;> obtain ⟨a, b⟩ := (p.2.1 x x').1 u <;>
    simp only [((lp D D' E e p).2.2 x a x' b).1, inlIdentity_8, inrIdentity_3, a, b, and_self]
theorem mulMembership (lp : SubMembershipMemPtsCondition) (p : SubgroupZModCondition_2 e) (maxLeMaxRightMap : 3 ∣ M) (f : AddSubgroupEncardCondition D M Λ) (f' : AddSubgroupEncardCondition D' M Λ') : ∃ G, AddSubgroupEncardCondition E M G ∧
    ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = fromBlocksIdentity e a.1 b.1 := by
  obtain ⟨l, c, -⟩ := lp D D' E e p
  choose g hg using c
  let φ : D.subMembership M × D'.subMembership M →* E.subMembership M := MonoidHom.mk' (fun q => ⟨g q.1 q.2, (l M _ maxLeMaxRightMap).2 ⟨_, q.1.2, _, q.2.2, hg _ _⟩⟩)
    fun q q' => Subtype.ext (Units.ext (by simp [hg, fromBlocksIdentity, submatrix_mul_equiv, fromBlocks_multiply]))
  have s : Function.Surjective φ := fun γ => by
    obtain ⟨a, a1, b, b1Impl, h⟩ := (l M γ.1 maxLeMaxRightMap).1 γ.2
    exact ⟨(⟨a, a1⟩, ⟨b, b1Impl⟩), Subtype.ext (Units.ext ((hg a b).trans h.symm))⟩
  have : (((Λ.subgroupOf (D.subMembership M)).prod (Λ'.subgroupOf (D'.subMembership M))).map φ).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (by
      rw [Subgroup.index_prod]
      exact mul_ne_zero f.2.index_ne_zero f'.2.index_ne_zero) (Subgroup.index_map_dvd _ s)⟩
  refine ⟨(((Λ.subgroupOf (D.subMembership M)).prod (Λ'.subgroupOf (D'.subMembership M))).map φ).map (E.subMembership M).subtype,
    ⟨Subgroup.map_subtype_le _, Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)⟩, fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨q, u, rfl⟩, rfl⟩
    exact ⟨_, u.1, _, u.2, hg _ _⟩
  · rintro ⟨a, a1, b, b1Impl, h⟩
    exact ⟨_, ⟨(⟨a, f.1 a1⟩, ⟨b, f'.1 b1Impl⟩), ⟨a1, b1Impl⟩, rfl⟩, Units.ext ((hg a b).trans h.symm)⟩
theorem subgroupZModMem (lp : SubMembershipMemPtsCondition) (p : SubgroupZModCondition_2 e) {G} (l : ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = fromBlocksIdentity e a.1 b.1) {S S' T x x'}
    (a : x ∈ fixedFieldMemIcc Λ S) (b : x' ∈ fixedFieldMemIcc Λ' S') (h : ∀ y ∈ S, ∀ y' ∈ S', degreeOfEqMinpoly e y y' ∈ T) : degreeOfEqMinpoly e x x' ∈ fixedFieldMemIcc G T := by
  obtain ⟨α, a1, y, a2, rfl⟩ := a
  obtain ⟨β, b1Impl, y', b2Impl, rfl⟩ := b
  obtain ⟨γ, g⟩ := (lp D D' E e p).2.1 α β
  exact ⟨γ, (l γ).2 ⟨α, a1, β, b1Impl, g⟩, _, h y a2 y' b2Impl, (arithmeticActionIdentity_74 g y y').symm⟩
theorem mvPolynomialPolynomial_3 (lp : SubMembershipMemPtsCondition) (p : SubgroupZModCondition_2 e) (B : SubgroupMemPtsMvPolynomialDerivData D M Λ k θ) (B' : SubgroupMemPtsMvPolynomialDerivData D' M Λ' k θ') :
    ∃ G, SubgroupMemPtsMvPolynomialDerivData E M G k (intermediateFieldIdentity e θ θ') := by
  obtain ⟨mvPolynomialInProof, m0, maxLeMaxRightMap, mm, isHomogeneousIdentity⟩ := B.isHomogeneousIdentity
  have hUniformBoundsEqBy := B'.isHomogeneousIdentity.2.2.2.2
  obtain ⟨G, g1, g2⟩ := mulMembership lp p maxLeMaxRightMap mm B'.isHomogeneousIdentity.2.2.2.1
  obtain ⟨p1, p2⟩ := inlGtInr lp p
  have all : ∀ {Q : MatrixMvPolynomialCondition E.n ℝ → Prop}, (∀ x ∈ D.X, ∀ x' ∈ D'.X, Q (degreeOfEqMinpoly e x x')) → ∀ z ∈ E.X, Q z := fun h z u => by
    obtain ⟨x, x', rfl⟩ := zIdentity_47 e z
    exact h x ((p.2.1 x x').1 u).1 x' ((p.2.1 x x').1 u).2
  refine ⟨G, ⟨mvPolynomialInProof, m0, maxLeMaxRightMap, g1, fun I => ⟨mul_mem (p1.minpolyIdentity (isHomogeneousIdentity I.1).1) (p2.minpolyIdentity (hUniformBoundsEqBy I.2).1), fun γ g => all fun x u x' u' => ?_⟩⟩,
    all fun x u x' u' => all fun y v y' v' ⟨s, s0, h⟩ => ?_, fun z a s h => ?_, all fun x u x' u' => ?_⟩
  · obtain ⟨a, a1, b, b1Impl, g⟩ := (g2 γ).1 g
    have l : θ (arithmeticAction a x) I.1 = _ * θ x I.1 := (isHomogeneousIdentity I.1).2 a a1 x u
    have l' : θ' (arithmeticAction b x') I.2 = _ * θ' x' I.2 := (hUniformBoundsEqBy I.2).2 b b1Impl x' u'
    simp only [arithmeticActionIdentity_74 g, mulIdentity_345, AutomorphicForms.adjoinEqA, g, castIdentity_5, ((lp D D' E e p).2.2 x u x' u').2, l, l']
    ring
  · rw [mulIdentity_345, mulIdentity_345] at h
    obtain ⟨c, c0, -⟩ := valuationBound (mvPolynomialNeZero_2 B u)
    obtain ⟨c', hValueNonneg_32, -⟩ := valuationBound (mvPolynomialNeZero_2 B' u')
    exact subgroupZModMem lp p (fun γ => (lp D D' E e p).1 M γ maxLeMaxRightMap) (B.sep x u y v (evalIffAeval (g' := θ' y' c') (mvPolynomialNeZero_2 B u) hValueNonneg_32 s0 fun i =>
      congrFun h (i, c'))) (B'.sep x' u' y' v'
      (evalIffAeval (mvPolynomialNeZero_2 B' u') c0 s0 fun i => (mul_comm _ (θ y c)).trans ((congrFun h (c, i)).trans (congrArg (s * ·) (mul_comm _ _)))))
      fun _ a _ b => congrArg₂ (degreeOfEqMinpoly e) a b
  · have o := a.2.1 0 (mem_ball_self one_pos)
    obtain ⟨c, c0, -⟩ := valuationBound (mvPolynomialNeZero_2 B (p1 _ o).1)
    obtain ⟨c', hValueNonneg_32, -⟩ := valuationBound (mvPolynomialNeZero_2 B' (p2 _ o).1)
    have d := fun i => differentiableAtGt_2 a (p1.minpolyIdentity (isHomogeneousIdentity i).1).1
    have d' := fun i => differentiableAtGt_2 a (p2.minpolyIdentity (hUniformBoundsEqBy i).1).1
    exact e.surjective.forall.2 (Sum.rec (p1.imm B a (isHomogeneousEqEval _ d (d' c') hValueNonneg_32 fun i => h (i, c')))
      (p2.imm B' a (isHomogeneousEqEval _ d' (d c) c0 fun i => by simpa only [intermediateFieldIdentity, mul_comm (θ _ c)] using h (c, i))))
  obtain ⟨j, j0Impl, f⟩ := finrankEqSubmodule B u
  obtain ⟨j', hAlgebraMapNeMapNeZero_4, f'⟩ := finrankEqSubmodule B' u'
  obtain ⟨h, h1, h2, h3⟩ := f j' _ hAlgebraMapNeMapNeZero_4 rfl
  obtain ⟨h', h1Impl, h2', h3Impl⟩ := f' j _ j0Impl (mul_comm j j')
  obtain ⟨ι, _, c, a, n⟩ := existsNumberFieldFinrank h1
  obtain ⟨ι', _, c', a', n'⟩ := existsNumberFieldFinrank h1Impl
  obtain ⟨H, H1, H2⟩ := isHomogeneousEqSum (fun I : ι × ι' => c I.1 * c' I.2) fun I l => (a I.1 l, a' I.2 l)
  have H3Impl : ∀ y y', eval (intermediateFieldIdentity e θ θ' (degreeOfEqMinpoly e y y')) H = eval (θ y) h * eval (θ' y') h' := fun y y' => by
    rw [H2, n, n', Fintype.sum_mul_sum, Fintype.sum_prod_type, mulIdentity_345]
    simp only [Finset.prod_mul_distrib, mul_mul_mul_comm (c _)]
  obtain ⟨C, C0, hC⟩ := logHeightBound h1
  obtain ⟨C', C0', hC'⟩ := logHeightBound h1Impl
  refine ⟨_, H, mul_pos j0Impl hAlgebraMapNeMapNeZero_4, H1, (H3Impl x x').trans_ne (mul_ne_zero h2 h2'), fun ε ε0 => ?_⟩
  obtain ⟨K, k1Impl, k2Impl, k3⟩ := h3 _ (div_pos ε0 C0')
  obtain ⟨K', k1', matrixIdentity_41, hK1InProof_5⟩ := h3Impl _ (div_pos ε0 C0)
  refine ⟨(fun q => degreeOfEqMinpoly e q.1 q.2) '' K ×ˢ K', forall_mem_image.2 fun q v => (p.2.1 _ _).2 ⟨k1Impl v.1, k1' v.2⟩,
    (k2Impl.prod matrixIdentity_41).image (continuous_pi (e.surjective.forall.2 (Sum.rec (fun i => by simp only [congrFun (inlIdentity_8 _ _)]; fun_prop)
      fun i => by simp only [congrFun (inrIdentity_3 _ _)]; fun_prop))), all fun y v y' v' w _ => ?_⟩
  obtain ⟨i, -, i1Impl⟩ := valuationBound (mvPolynomialNeZero_2 B v)
  obtain ⟨i', -, i1'⟩ := valuationBound (mvPolynomialNeZero_2 B' v')
  have w' : ε * (‖θ y‖ ^ (j * j') * ‖θ' y'‖ ^ (j * j')) ≤ ‖eval (θ y) h‖ * ‖eval (θ' y') h'‖ := by
    rw [← norm_mul, ← H3Impl, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ε0.le) w
    rw [mulIdentity_345]
    exact (mul_le_mul i1Impl i1' (norm_nonneg _) (norm_nonneg _)).trans ((norm_mul _ _).ge.trans
      (norm_le_pi_norm (fun p : κ × κ' => θ y p.1 * θ' y' p.2) (i, i')))
  exact subgroupZModMem lp p g2 (k3 y v (natDegreeBound C0' (pow_pos (norm_pos_iff.2 (mvPolynomialNeZero_2 B' v')) _) (norm_nonneg _) w' (hC' _)))
    (hK1InProof_5 y' v' (natDegreeBound C0 (pow_pos (norm_pos_iff.2 (mvPolynomialNeZero_2 B v)) _) (norm_nonneg _)
      (by rwa [mul_comm (_ ^ _), mul_comm ‖_‖] at w') (hC _))) fun a s b t => ⟨(a, b), ⟨s, t⟩, rfl⟩
theorem mvPolynomialInProof_42 (lp : SubMembershipMemPtsCondition) : SubgroupZModCondition_3 := fun _ _ _ _ p _ _ _ k k' _ _ _ _ _ _ B B' =>
  mvPolynomialPolynomial_3 lp p (aevalIdentity_18 B B'.isHomogeneousIdentity.1) (mul_comm k' k ▸ aevalIdentity_18 B' B.isHomogeneousIdentity.1 :)

end PureShimura.AdelicGaloisAction.DeprecatedSepTheory
