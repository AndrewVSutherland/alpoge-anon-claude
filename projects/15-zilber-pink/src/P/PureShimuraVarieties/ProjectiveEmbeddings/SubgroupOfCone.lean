import P.PureShimuraVarieties.ProjectiveEmbeddings.ConstMulAtTopDiagPos
import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.repEqZero
open Set PureShimura.mvPolynomialInProof_2 MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData)
open PureShimura.AutomorphicForms (adjoinEqA Bd cardEqT)
section
variable {ι Q : Type} [Fintype ι] [Fintype Q] {w w' : Q → ι → ℂ}
def existsNumberFieldFinrank (w : Q → ι → ℂ) (a : ι → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * w q i
theorem evalIdentity_12 {M : Type} [CommMonoid M] (x : M) : x ^ Fintype.card Q = ∏ _ : Q, x := (Finset.prod_const x).symm
theorem normLePow {s : ℂ} (h : existsNumberFieldFinrank w' = s • existsNumberFieldFinrank w) (a : ι → ℂ) : ∏ q, ∑ i, a i * w' q i = s * ∏ q, ∑ i, a i * w q i := by
  classical
  have H : ∀ w : Q → ι → ℂ, (∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ).IsHomogeneous (Fintype.card Q) := fun w => by
    simpa using IsHomogeneous.prod Finset.univ (fun q => ∑ i, C (w q i) * X i) (fun _ => 1) fun q _ =>
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have := eq_zero_of_eval_zero_at_prod_finset ((∏ q, ∑ i, C (w' q i) * X i) - C s * ∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ)
    (fun _ => Finset.univ.image (Nat.cast ∘ Fin.val (n := Fintype.card Q + 1))) (fun i => by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective.comp Fin.val_injective), Finset.card_fin]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((H w').sub ((H w).C_mul s)).totalDegree_le)) fun x u => by
    choose a _ e using fun i => Finset.mem_image.1 (u i)
    simpa [existsNumberFieldFinrank, ← e, mul_comm, sub_eq_zero] using congrFun h a
  simpa [mul_comm, sub_eq_zero] using congrArg (eval a) this
theorem avImpl (H : Submodule ℂ (ι → ℂ)) (h : ∀ a ∈ H, ∏ q, ∑ i, a i * w q i = 0) : ∃ q, ∀ a ∈ H, ∑ i, a i * w q i = 0 := by
  obtain ⟨q, e⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun q => (Fintype.linearCombination ℂ (w q) ∘ₗ H.subtype).ker)
    (eq_univ_of_forall fun a => mem_iUnion.2 ((Finset.prod_eq_zero_iff.1 (h a a.2)).imp fun _ u => u.2))
  exact ⟨q, fun a u => e.ge (x := ⟨a, u⟩) trivial⟩
theorem valueNeZero_462 (h : ∀ q, w q ≠ 0) : existsNumberFieldFinrank w ≠ 0 := fun z => by
  classical
  obtain ⟨q, e⟩ := avImpl (w := w) ⊤ fun a _ => (normLePow (s := 0) (w := w) (by rw [z, smul_zero]) a).trans (zero_mul _)
  exact h q (funext fun i => by simpa [Pi.single_apply] using e (Pi.single i 1) trivial)
theorem existsLinearCombinationKer (h : ∀ q, w q ≠ 0) (q₀ : Q) (h' : w' q₀ ≠ 0) (p : IdealIndRenameBindData (existsNumberFieldFinrank w) (existsNumberFieldFinrank w')) : ∃ q, IdealIndRenameBindData (w q) (w' q₀) := by
  classical
  obtain ⟨s, s0, e⟩ := p
  obtain ⟨q, z⟩ := avImpl (w := w) (Fintype.linearCombination ℂ (w' q₀)).ker fun a u => (mul_eq_zero.1 ((normLePow e a).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q₀) u))).resolve_left s0
  obtain ⟨k, (mvPolynomialInProof : w' q₀ k ≠ 0)⟩ := Function.ne_iff.1 h'
  have r : ∀ i, w' q₀ k * w q i = w' q₀ i * w q k := fun i => by
    have : (Pi.single i (w' q₀ k) - Pi.single k (w' q₀ i)) ⬝ᵥ w q = 0 := z _ (by simp [mul_comm])
    rwa [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at this
  have k1Impl : w q k ≠ 0 := fun t => h q (funext fun i => (mul_eq_zero.1 ((r i).trans (by rw [t, mul_zero]))).resolve_left mvPolynomialInProof)
  exact ⟨q, w' q₀ k / w q k, div_ne_zero mvPolynomialInProof k1Impl, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, r, mul_div_cancel_right₀ _ k1Impl]⟩
def InrGtCondition (x : ι → ℂ) : Prop := ∃ s : ℂ, ∀ i, ∃ b ∈ algebraicClosure ℚ ℂ, x i = s * b
theorem InrGtCondition.existsNumberFieldFinrank (h : ∀ q, InrGtCondition (w q)) : InrGtCondition (existsNumberFieldFinrank w) := by
  choose s b m e using h
  exact ⟨∏ q, s q, fun a => ⟨repEqZero.existsNumberFieldFinrank b a, prod_mem fun q _ => sum_mem fun i _ => mul_mem (natCast_mem _ (a i)) (m q i), by
    simp only [repEqZero.existsNumberFieldFinrank, e, mul_left_comm _ (s _), ← Finset.mul_sum, Finset.prod_mul_distrib]⟩⟩
omit [Fintype ι] in
theorem InrGtCondition.evalLePow {x : ι → ℂ} (h : InrGtCondition x) (i j) : IsAlgebraic ℚ (x i / x j) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨b, m, e⟩ := h i
  obtain ⟨b', m', e'⟩ := h j
  rw [e, e', mul_div_mul_comm]
  refine mem_algebraicClosure_iff.1 (mul_mem ?_ (div_mem m m'))
  by_cases z : s = 0
  · rw [z, zero_div]; exact zero_mem _
  · rw [div_self z]; exact one_mem _
end
theorem rangeLePow {C : ℝ} (c : 0 < C) (n : ℕ) : ∃ B : ℝ, ∀ t, 0 ≤ t → Real.exp (-(t / C)) * (1 + t) ^ n ≤ B :=
  ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun t u => by
    have := Real.pow_div_factorial_le_exp ((1 + t) / C) (by positivity) n
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact this.trans_eq (by ring)⟩
variable {D : Dt} {Γ Λ : Subgroup (memPts D.n)} {k w : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
structure ValuationCondition (D : Dt) (Λ Γ : Subgroup (memPts D.n)) (w : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ) : Prop where
  isHomogeneousIdentity : ∀ i, D.OpensDifferentiableAtToMulData (f · i) ∧ matrixInProof_18 D Λ w (f · i) ∧ Bd D w (f · i)
  ne : ∀ y ∈ D.X, f y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, IdealIndRenameBindData (f x) (f y) → y ∈ fixedFieldMemIcc Γ {x}
  alg : ∀ y, D.FiniteDimensionalStarCondition y → InrGtCondition (f y)
theorem ValuationCondition.fin {f : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} (G : ValuationCondition D Λ Γ w f) : ∃ (r : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), ValuationCondition D Λ Γ w u :=
  have e := (Fintype.equivFin ι).symm
  ⟨_, fun y i => f y (e i), fun i => G.isHomogeneousIdentity (e i), fun y v z => G.ne y v (funext (e.surjective.forall.2 (congrFun z))),
    fun x u y v ⟨s, s0, r⟩ => G.sep x u y v ⟨s, s0, funext (e.surjective.forall.2 (congrFun r))⟩, fun y h => (G.alg y h).imp fun _ u i => u (e i)⟩
theorem subgroupEquivArithmeticAction (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (lieClosure : F.LieClosureCondition) {γ} (g : γ ∈ D.subMembership 1) (h : D.FiniteDimensionalStarCondition y) : D.FiniteDimensionalStarCondition (arithmeticAction γ y) := by
  obtain ⟨-, -, a, b, -⟩ := mulVecLinArithmeticAction D D _ _ y ((lv D 1).2 γ (subgroupEquiv_2 lv g)) (TorCondition.submoduleSpanInduction (addBound_3 D ⊥ y (TorCondition.submoduleMemBot h.1)).2.2.2.2.1)
  rw [TorCondition.matrixEqArithmeticAction] at a b
  rw [(lieClosure D).2.1 _ (arithmeticActionMembership lv g h.1), Dt.sd, b, a]
  exact ((lieClosure D).2.1 y h.1).1 h
theorem addBoundLieClosure (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (C : D.BaseBaseIsAlgebraicYData) {N : ℕ} (inlInr_2 : 0 < N) (onePoint_2 : 3 ∣ N) (h : D.FiniteDimensionalStarCondition y) : InrGtCondition (C.θ N y) := by
  obtain ⟨j, (z : C.θ N y j ≠ 0)⟩ := Function.ne_iff.1 ((C.base N inlInr_2 onePoint_2).1.model.ne y h.1)
  refine ⟨C.θ N y j, fun i => ⟨C.θ N y i / C.θ N y j, mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars (S := algebraicClosure ℚ ℂ) ℚ
    ((a2 (algebraicClosure ℚ ℂ).toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype).2.1 _
      (((lieClosure D).1.image fun y => C.θ N y i / C.θ N y j).mono ?_))), (mul_div_cancel₀ _ z).symm⟩⟩
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := C.ex N σ inlInr_2 onePoint_2 (f _ (mem_algebraicClosure_iff.2 (C.base N inlInr_2 onePoint_2).2))
  obtain ⟨y', u, m, c⟩ := a y h.1
  obtain ⟨s, s0, e⟩ := (b y y' u m c).2.2
  exact ⟨y', (mkHu D C σ y y' u m h).1, by simp only [e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0, map_div₀]⟩
variable (lv : F.CanonicalHeightsImpl) (ho : CastGtContinuousOnCondition) (nu : PrimrecPrimrecRelCondition_2)
include lv ho nu
theorem ValuationCondition.norm {f : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} (G : ValuationCondition D Λ Γ w f) (le : Γ ≤ D.subMembership 1) [(Λ.subgroupOf Γ).FiniteIndex]
    (cm : ∀ γ ∈ Γ, ∀ y, D.FiniteDimensionalStarCondition y → D.FiniteDimensionalStarCondition (arithmeticAction γ y)) : ∃ (N : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → (ι → Fin (N + 1)) → ℂ), ValuationCondition D Γ Γ (w * N) u := by
  have K := (nu D).2 Γ le
  have := Fintype.ofFinite (Γ ⧸ Λ.subgroupOf Γ)
  obtain ⟨sl, e⟩ : ∃ sl : Γ → MatrixMvPolynomialCondition D.n ℝ → ι → ℂ, ∀ γ y i, sl γ y i = f (arithmeticAction γ.1 y) i / D.castGt (adjoinEqA D γ.1) y ^ w := ⟨_, fun _ _ _ => rfl⟩
  have j0Impl := fun γ y (v : y ∈ D.X) => pow_ne_zero w (K.valueNeZero_11 γ v)
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl γ (arithmeticAction δ.1 y) i = D.castGt (adjoinEqA D δ.1) y ^ w * sl (γ * δ) y i := fun i γ δ y v => by
    rw [e, e, (K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.castGt _ y ^ _), mul_div_mul_right _ _ (j0Impl δ y v)]
  have s0 : ∀ i (s : Γ), s.1 ∈ Λ → ∀ y ∈ D.X, sl s y i = f y i := fun i s t y v =>
    (e _ _ _).trans ((div_eq_iff (j0Impl s y v)).2 (((G.isHomogeneousIdentity i).2.1 s.1 t y v).trans (mul_comm _ _)))
  have s2 : ∀ i (γ : Γ), ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf Γ).out⁻¹ y i = sl γ⁻¹ y i := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf Γ) γ
    refine mul_left_cancel₀ (j0Impl γ⁻¹ y v) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have s3Impl : ∀ γ y, sl γ y = (D.castGt (adjoinEqA D γ.1) y ^ w)⁻¹ • f (arithmeticAction γ.1 y) := fun γ y => funext fun i => (e _ _ _).trans (div_eq_inv_mul _ _)
  have s4Impl : ∀ γ, ∀ y ∈ D.X, sl γ y ≠ 0 := fun γ y v => s3Impl γ y ▸ smul_ne_zero (inv_ne_zero (j0Impl γ y v)) (G.ne _ (K.mem γ y v))
  choose B b using fun i => valuationLePow_6.1 (G.isHomogeneousIdentity i).2.2
  refine ⟨_, fun y => existsNumberFieldFinrank fun q : Γ ⧸ Λ.subgroupOf Γ => sl q.out⁻¹ y, fun a => ⟨prodDistinct (R := differentiableAtGtTop D) fun q _ => sumIdentity_5 fun i _ =>
    mul_mem (minpolyIdentityMembership _).1 ?_, fun δ t y v => ?_, valuationLePow_6.2 ⟨∏ _ : Γ ⧸ Λ.subgroupOf Γ, ∑ i, a i * B i, fun y v => ?_⟩⟩,
    fun y v => valueNeZero_462 fun q => s4Impl _ y v, fun x u y v p => ?_, fun y v => InrGtCondition.existsNumberFieldFinrank fun q => ?_⟩
  · simp only [e, div_eq_mul_inv]
    exact mul_mem (((ho D).2.1 _ (G.isHomogeneousIdentity i).1).2.2 _ (subgroupEquiv_2 lv (le q.out⁻¹.2))) (arithmeticGt_2 ((differentiableAtGtTop D).pow_mem ((ho D).1 _) w) (j0Impl q.out⁻¹))
  · simp only [existsNumberFieldFinrank]
    rw [pow_mul, evalIdentity_12, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : Γ)) _ _ fun q => ?_
    rw [Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, mul_left_comm]
  · rw [existsNumberFieldFinrank, norm_prod, pow_mul, evalIdentity_12, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ =>
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_natCast, mul_assoc, e]
    exact mul_le_mul_of_nonneg_left ((K.norm (h := (f · i)) w _ v).trans_le (b i _ (K.mem _ y v))) (Nat.cast_nonneg _)
  · obtain ⟨q, s, s0, r⟩ := existsLinearCombinationKer (fun q => s4Impl _ x u) ((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ) (s4Impl _ y v) p
    generalize q.out⁻¹ = γ at r
    generalize (((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ)).out⁻¹ = δ at r
    rw [s3Impl, s3Impl, inv_smul_eq_iff₀ (j0Impl δ y v), smul_smul, smul_smul] at r
    obtain ⟨ε, c, _, rfl, d⟩ := G.sep _ (K.mem γ x u) _ (K.mem δ y v)
      ⟨_, mul_ne_zero (mul_ne_zero (j0Impl δ y v) s0) (inv_ne_zero (j0Impl γ x u)), r⟩
    exact ⟨_, mul_mem (inv_mem δ.2) (mul_mem c γ.2), x, rfl, by rw [arithmeticActionIdentity, arithmeticActionIdentity, ← d, arithmeticActionIdentity_2]⟩
  · obtain ⟨s, h⟩ := G.alg _ (cm _ q.out⁻¹.2 y v)
    exact ⟨s / _, fun i => (h i).imp fun b u => ⟨u.1, by rw [e, u.2, div_mul_eq_mul_div]⟩⟩
theorem discriminantBound (cone : AutomorphicForms.BasisAevalIdentityCondition) (normLeSum_2 : H.BaseExpCondition) {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : AddSubgroupEncardCondition D 3 Λ) {h φ : MatrixMvPolynomialCondition D.n ℝ → ℂ} {a : ℕ}
    (l : matrixInProof_18 D (D.subMembership 3) k h) (s : ∀ y ∈ D.X, ‖h y‖ ≤ H.castSubsemiringDep D θ 𝒯 y * ‖θ y‖ ^ a) (m : φ ∈ minpolyIdentity D) (l' : matrixInProof_18 D Λ w φ) :
    Bd D (k + w) (h * φ) := by
  have K := (nu D).2 (D.subMembership 3) fun _ v => subMembershipMembership lv (subgroupEquiv_2 lv v)
  have := f.2
  have := Fintype.ofFinite (D.subMembership 3 ⧸ Λ.subgroupOf (D.subMembership 3))
  have nm : ∀ (k : ℕ) (u u' : ℂ) (γ : D.subMembership 3), ∀ y ∈ D.X, u' = D.castGt (adjoinEqA D γ.1) y ^ k * u →
      ‖u‖ * √(cardEqT D y) ^ k = ‖u'‖ * √(cardEqT D (arithmeticAction γ.1 y)) ^ k := fun k u u' γ y v e => by
    rw [e, ← K.aevalIdentity γ y v, norm_mul, norm_pow, mul_pow]; ring
  have g1 : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → ∀ y ∈ D.X, t * √(cardEqT D y) ^ k ≤ t := fun k t u y v => by
    obtain ⟨-, -, -, -, _, _, c, -⟩ := cone D
    exact mul_le_of_le_one_right u (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (c y v).2.1))
  have existsIsUnitFactorial_2 : ∀ u ∈ minpolyIdentity D, (fun y => ‖u y‖) ∈ subringInProof_22 D.X ℝ := fun u v => v.2.imp fun _ v => v.imp fun _ v y t => (norm_norm _).trans_le (v y t)
  obtain ⟨Z, n, z⟩ := mul_mem (pow_mem (sumIdentity_5 (s := Finset.univ) fun i _ => existsIsUnitFactorial_2 _ (B.differentiableAtGtTop i)) a) (sumIdentity_5 (s := Finset.univ)
    fun (q : D.subMembership 3 ⧸ Λ.subgroupOf (D.subMembership 3)) _ => existsIsUnitFactorial_2 _ (arithmeticActionMemMinpolyIdentity ho (subgroupEquiv_2 lv q.out⁻¹.2) m))
  choose C C0 c using normLeSum_2 D κ θ 𝒯 B
  choose E e using fun p => rangeLePow (C0 p) n
  obtain ⟨𝒞, singleMembership, comapIffValuation, -⟩ := B.low
  obtain ⟨R, r⟩ := (singleMembership.image fun p => C p * |Z| * E p).bddAbove
  refine valuationLePow_6.2 ⟨R, fun y v => ?_⟩
  obtain ⟨γ, g, p, p1, p2⟩ := comapIffValuation y v
  obtain ⟨t, o⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.subMembership 3)) ⟨γ, g⟩
  have v1 := arithmeticActionMembership lv g v
  have a1 := (nm k _ _ ⟨γ, g⟩ y v (l γ g y v)).trans_le ((g1 _ _ (norm_nonneg _) _ v1).trans ((s _ v1).trans (mul_le_mul (c p _ p2).2
    (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum
      (f := fun i => ‖θ (arithmeticAction γ y) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) a) (by positivity) (mul_pos (C0 p) (Real.exp_pos _)).le)))
  have a2 := (nm w _ _ t.1⁻¹ y v (l' _ (Λ.inv_mem t.2) y v)).trans_le ((g1 _ _ (norm_nonneg _) _ (K.mem _ y v)).trans ((le_of_eq (by
    rw [o, _root_.mul_inv_rev, Subgroup.coe_mul, arithmeticActionIdentity]; exact congrArg (fun x => ‖φ (arithmeticAction _ x)‖) (arithmeticActionIdentity_2 γ y).symm)).trans (Finset.single_le_sum
      (f := fun q : D.subMembership 3 ⧸ Λ.subgroupOf (D.subMembership 3) => ‖φ (arithmeticAction q.out⁻¹.1 (arithmeticAction γ y))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ((⟨γ, g⟩ : D.subMembership 3) : _ ⧸ Λ.subgroupOf (D.subMembership 3))))))
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  refine (mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)).trans (le_trans ?_ (r ⟨p, p1, rfl⟩))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((z _ v1).trans (mul_le_mul_of_nonneg_right (le_abs_self Z) (by positivity))))
    (mul_pos (C0 p) (Real.exp_pos _)).le).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (e p _ (norm_nonneg _)) (mul_nonneg (C0 p).le (abs_nonneg Z))
theorem algebIdentity (cone : AutomorphicForms.BasisAevalIdentityCondition) (normLeSum_2 : H.BaseExpCondition) {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {θ' : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} {𝒯 finiteSet M} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' finiteSet)
    (f : AddSubgroupEncardCondition D 3 (D.subMembership M)) (le : D.subMembership M ≤ Γ) (al : ∀ y, D.FiniteDimensionalStarCondition y → InrGtCondition (θ y) ∧ InrGtCondition (θ' y)) :
    ∃ (w : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → (𝒯 × κ) × ι → ℂ), ValuationCondition D (D.subMembership M) Γ w u := by
  obtain ⟨k, -, primeInProof⟩ := B.full
  obtain ⟨k', -, hMatrixNonnegIdentity⟩ := B'.full
  have cd : ∀ T : Finset κ, T.card + (Fintype.card κ - T.card) = Fintype.card κ := fun T => Nat.add_sub_cancel' T.card_le_univ
  obtain ⟨h, e⟩ : ∃ h : 𝒯 × κ → MatrixMvPolynomialCondition D.n ℝ → ℂ, ∀ t y, h t y = (∏ i ∈ t.1.1, θ y i) * θ y t.2 ^ (Fintype.card κ - t.1.1.card) := ⟨_, fun _ _ => rfl⟩
  have h0 : ∀ y ∈ D.X, ∃ t, h t y ≠ 0 := fun y v => by
    obtain ⟨T, t, p⟩ := B.model.aevalIdentity_3 y v
    obtain ⟨j, q⟩ := Function.ne_iff.1 (B.model.ne y v)
    exact ⟨(⟨T, t⟩, j), e _ _ ▸ mul_ne_zero p (pow_ne_zero _ q)⟩
  refine ⟨k * Fintype.card κ + k' * 1, fun y t => h t.1 y * θ' y t.2, fun ⟨t, i⟩ => ?_, fun y v => ?_, fun x u y v ⟨s, _, r⟩ => ?_, fun y v => ?_⟩
  · obtain ⟨a1, a2⟩ := (primeInProof (Fintype.card κ) (h t)).2 ⟨(∏ i ∈ t.1.1, X i) * X t.2 ^ (Fintype.card κ - t.1.1.card), by
      simpa [cd] using (IsHomogeneous.prod t.1.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul
        (isHomogeneous_X_pow t.2 (Fintype.card κ - t.1.1.card)), fun y _ => by simp [e]⟩
    obtain ⟨b1Impl, b2Impl⟩ := (hMatrixNonnegIdentity 1 (θ' · i)).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
    refine ⟨(differentiableAtGtTop D).mul_mem a1.1 b1Impl.1, fun γ g y v => ?_, discriminantBound lv ho nu cone normLeSum_2 B f (a := Fintype.card κ) a2 (fun y v => ?_) b1Impl b2Impl⟩
    · exact (congrArg₂ (· * ·) (a2 γ (f.1 g) y v) (b2Impl γ g y v)).trans (by rw [pow_add, mul_mul_mul_comm]; rfl)
    · have p := norm_pos_iff.2 (B.model.ne y v)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖)
        (fun _ _ => by positivity) t.1.2) (by positivity))
      rw [e, norm_mul, norm_prod, norm_pow, Finset.prod_div_distrib, Finset.prod_const, show ‖θ y‖ ^ Fintype.card κ = _ by
        rw [← cd t.1.1, pow_add], ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _) (by positivity)
  · obtain ⟨t, p⟩ := h0 y v
    obtain ⟨i, q⟩ := Function.ne_iff.1 (B'.model.ne y v)
    exact Function.ne_iff.2 ⟨(t, i), mul_ne_zero p q⟩
  · obtain ⟨t, p⟩ := h0 y v
    have q : θ' y = (s * h t x / h t y) • θ' x := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p, mul_comm, mul_assoc]; exact congrFun r (t, i)
    obtain ⟨γ, g, o⟩ := (B'.sep x u y v).1 ⟨_, fun z => B'.model.ne y v (by rw [q, z, zero_smul]), q⟩
    exact ⟨γ, le g, x, rfl, o⟩
  · obtain ⟨⟨s, p⟩, s', p'⟩ := al y v
    choose b m q using p
    refine ⟨s ^ Fintype.card κ * s', fun ⟨t, i⟩ => (p' i).elim fun b' u => ⟨_, mul_mem (mul_mem (prod_mem (t := t.1.1) fun i _ => m i)
      (pow_mem (m t.2) (Fintype.card κ - t.1.1.card))) u.1, ?_⟩⟩
    simp only [e, q, u.2, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    rw [show s ^ Fintype.card κ = _ by rw [← cd t.1.1, pow_add]]
    ring
end PureShimura.ProjectiveEmbedding.repEqZero
