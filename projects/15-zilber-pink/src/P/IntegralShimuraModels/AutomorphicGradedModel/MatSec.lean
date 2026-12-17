import P.IntegralShimuraModels.AutomorphicGradedModel.ValuationEqOneIffValuation
import P.PureShimuraBounds.CongruenceSpans.Tower
import P.MixedShimuraVarieties.MixedCaseAssembly.MvPolynomial
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicModel.B
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.MBImpl
open PureShimura.SubmoduleEqvCondition (existsNumberFieldFinrank aevalIdentity_61 aevalIdentity_18)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero isAlgebraicIff idealEqFinrank)
open AutomorphicForms.P (subalgebraInProof_6)
variable {T : subgroupInProof} {D D' : Dt} {o : SubgroupMatRangeMatData T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} {x x' : T.X} {g : T.G}
  {γ : memPts D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def subringInProof_9 (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem subringInProof_9.evalIffFilter {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : subringInProof_9 ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem subringInProof_9.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : subringInProof_9 ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem subringGt_13 {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    subringInProof_9 (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.valueNeZero_12 x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem stepMembershipMem (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem arithmeticActionIdentity_78 (h : α * o.mat g = isAlgebraicIff γ.1 * α) (x : T.X) : mvPolynomialEqAeval o α (g • x) = arithmeticAction γ (mvPolynomialEqAeval o α x) := (eqvMulIdentityEq h x).trans (arithmeticActionMulIdentity _ _)
theorem valueEqZero_875 (addBound_3 : F.LieSubmoduleCondition) {ι : Type} (s : Finset ι) (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (h : ∀ i, f i ∈ subalgebraInProof_6 D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ AutomorphicForms.P.mvPolynomialEqSum
  | insert i s n ih =>
    exact ((AdelicGaloisAction.DeprecatedSepTheory.submoduleSubmoduleIdentity_6 D.y₀ ▸ (addBound_3 D ⊤ _ (AdelicGaloisAction.DeprecatedSepTheory.submoduleInfEqRight AutomorphicForms.P.mvPolynomialEqSum)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem valueEqZero_1292 (lieClosure : F.LieClosureCondition) (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) {f} (h : f ∈ subalgebraInProof_6 D) (z : ∀ y, D.FiniteDimensionalStarCondition y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((lieClosure D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.yMemSubmodule⟩))
variable (h : DenEqvCondition D D' d α)
include h
theorem elimMemRange (x : T.X) : mvPolynomialEqAeval o α x ∈ D'.X := h.2.1.2 _ (stepMembershipMem x)
theorem yIdentity_24 (o : SubgroupMatRangeMatData T D) {y} (k : y ∈ D'.X) : ∃ x, mvPolynomialEqAeval o α x = y := by
  obtain ⟨β, hb, -, b⟩ := mulIdentity_101 h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (algebraicIndependentEqZero α) q).trans ((mulIdentity_6 α β y).symm.trans (by rw [b, adjoinIff]))
theorem wIdentity_15 (q : mvPolynomialEqAeval o α x = mvPolynomialEqAeval o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := mulIdentity_101 h
  exact (o.im.2 _ _).1 (by simpa only [mvPolynomialEqAeval, ← mulIdentity_6, b, adjoinIff] using congrArg (algebraicIndependentEqZero β) q)
theorem lift (o : SubgroupMatRangeMatData T D) (k : γ ∈ D'.subMembership M) : ∃ g, α * o.mat g = isAlgebraicIff γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := mulIdentity_101 h
  exact ((o.inj.2 _).2 (mulApplyOfRealAdd (mulApplyOfRealAdd h (existsRatLogSubsemiringDep k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem mulIdentityUnitsEq_2 {γ' : memPts D'.n} (e : isAlgebraicIff γ.1 * α = isAlgebraicIff γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := mulIdentity_101 h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem aMembership_30 (p : 0 < N) (l : MatrixZModCondition o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (AdelicGaloisAction.ShimuraDatumOperations.specIdentity_2 D D' α (subsemiringDep_5 h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem rationalPointIdentity (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ AlgebraicNumbersImpl) :
    ∃ x, mvPolynomialEqAeval o α x = y ∧ m.RationalPointInProof AlgebraicNumbersImpl x := by
  obtain ⟨x, rfl⟩ := yIdentity_24 h o k
  obtain ⟨a, e, v, -⟩ := is.aevalIdentity_18
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((subringGt_13 (v x)).evalIffFilter j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, depIdentityEq _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [renameEqAeval, (subringGt_13 (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem powIdentity_938 (pullIdentity : CharZeroIsAlgClosedCondition_3) (m : T.AlgebraicNumbersMatrixIntermediate) (p : 0 < M) (l : MatrixZModCondition o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.aevalEqU A, T.matrixInProof_16 n f → ∃ G, D'.subringInProof_4 M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (mvPolynomialEqAeval o α x)) ∧ ∀ G, D'.subringInProof_4 M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[AlgebraicNumbersImpl] AlgebraicNumbersImpl, ∃ f ∈ T.aevalEqU A, T.matrixInProof_16 n f ∧ ∀ x, m.RationalPointInProof AlgebraicNumbersImpl x → T.ev x f = Λ (μ x ^ n * G (mvPolynomialEqAeval o α x)) := by
  obtain ⟨β, hb, b1Impl, -⟩ := mulIdentity_101 h
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, -, hPowerSeriesGt, gcdCondition_10, -⟩ := pullIdentity D D' d α h
  obtain ⟨-, -, -, -, -, hMulLeMulOfNonnegLeftIdentity_7, -⟩ := pullIdentity D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (aMembership_30 h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (stepMembershipMem x)).1
  have ev : ∀ {n f}, T.matrixInProof_16 n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : memPts n), idealEqFinrank (isAlgebraicIff γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace gcdCondition_10 := fun g γ (k : γ ∈ D'.subMembership M) => gcdCondition_10 (o.mat g) (isAlgebraicIff γ.1) (subsemiringDep_5 ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (subsemiringDep_5 (existsRatLogSubsemiringDep k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.subMembership M, α * o.mat g = isAlgebraicIff γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.castGt (γ.1.map Int.cast) (mvPolynomialEqAeval o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (stepMembershipMem x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := unfoldEqInProof (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.mvPolynomialNeAeval, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, mvPolynomialEqAeval, eq_div_of_mul_eq (hValuationSubringGtPowerSeries _ (stepMembershipMem x)) (gcdCondition_10 g γ k r _ (stepMembershipMem x)), ← o.eqv]
    have := hValuationSubringGtPowerSeries _ (stepMembershipMem (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (hValuationSubringGtPowerSeries _ (stepMembershipMem x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (algebraicIndependentEqZero β (mvPolynomialEqAeval o α x))) f * j (algebraicIndependentEqZero β (mvPolynomialEqAeval o α x)) ^ (T.k * n)) := fun x => by
      have := hValuationSubringGtPowerSeries _ (stepMembershipMem (o := o) x)
      rw [mvPolynomialEqAeval, ← mulIdentity_6, b1Impl, adjoinIff, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨hMulLeMulOfNonnegLeftIdentity_7 _ ((subalgebraInProof_6 D).mul_mem ((o.isHomogeneousIdentity N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((subalgebraInProof_6 D).pow_mem j1Impl (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := yIdentity_24 h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← arithmeticActionIdentity_78 r, ← mul_assoc _ (_ ^ _), pow_mul (D'.castGt _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((matrixMembershipAlgebraicNumbersEq k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, i1Impl, i2Impl⟩ := (o.isHomogeneousIdentity N n _ p').1 ⟨(subalgebraInProof_6 D).mul_mem (hPowerSeriesGt G k.1) ((subalgebraInProof_6 D).pow_mem j2Impl (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (existsRatLogSubsemiringDep s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := gcdCondition_10 g γ' s' r' _ t
      have b := k.2 γ' s' _ (elimMemRange (o := o) h x)
      have c := hValuationSubringGtPowerSeries _ (stepMembershipMem (o := o) (g • x))
      rw [← arithmeticActionIdentity_78 r', ← zc, mvPolynomialEqAeval, mvPolynomialEqAeval, eq_div_of_mul_eq (hValuationSubringGtPowerSeries _ t) a] at b
      rw [← zc, ← arithmeticActionMulIdentity, show isAlgebraicIff γ.1 = o.mat g from r.symm, show AdelicGaloisAction.isAlgebraicIff γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (mvPolynomialEqAeval o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (i1Impl i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← i2Impl _ (stepMembershipMem x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, mvPolynomialEqAeval, pow_mul]; ring
    refine ⟨_, sumMembership_37 e (fun a s x => ?_) Λ, matrixMembership_10 _ fun i => (i1Impl i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [arithmeticActionIdentity_78 r, k.2 γ s _ (elimMemRange h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (isAlgebraicInProof_3 t (g i))⟩ (c i))).symm
omit h
theorem powIdentityPullIdentity (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (addBound_3 : F.LieSubmoduleCondition) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) (pullIdentity : CharZeroIsAlgClosedCondition_3) : DimRangeCondition := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, valueNeZero_2, mu⟩ := powIdentity_938 h pullIdentity m p l
  let v : MatrixMvPolynomialCondition D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have isHomogeneousIdentity : ∀ I, D'.subringInProof_4 M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, mvPolynomialIsHomogeneous ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.FiniteDimensionalStarCondition y → ∀ I, v y I / v y J ∈ AlgebraicNumbersImpl) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu C p t c _ _⟩
  have rtImpl := fun y (c : D'.FiniteDimensionalStarCondition y) => rationalPointIdentity h p₀ t₀ is c.1 (AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.FiniteDimensionalStarCondition y := by_contra fun n =>
    one_ne_zero (valueEqZero_1292 lieClosure hx (one_mem (subalgebraInProof_6 D')) (fun y c => (n ⟨y, c⟩).elim) _ AutomorphicForms.P.mvPolynomialEqSum)
  obtain ⟨x₀, rfl, r₀⟩ := rtImpl y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero AlgebraicNumbersImpl (mul_ne_zero (pow_ne_zero w (valueNeZero_2 x₀)) n₀)
  choose b b1Impl b2Impl b3Impl using fun I => (mu w).2 _ (isHomogeneousIdentity I) Λ
  choose G submonoidInProof G2 using fun I => (mu w).1 _ (b1Impl I) (b2Impl I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => valueEqZero_1292 lieClosure hx
    (sub_mem ((subalgebraInProof_6 D').mul_mem (submonoidInProof I).1 (isHomogeneousIdentity J).1) ((subalgebraInProof_6 D').mul_mem (submonoidInProof J).1 (isHomogeneousIdentity I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := rtImpl y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (mvPolynomialEqAeval o α x) = v (mvPolynomialEqAeval o α x) I / v (mvPolynomialEqAeval o α x) K * Λ (μ x ^ w * v (mvPolynomialEqAeval o α x) K) := fun I => by
        rw [← G2, b3Impl I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (valueNeZero_2 x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ submonoidInProof I)
    obtain ⟨ι, _, c, J, rfl⟩ := existsNumberFieldFinrank k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := valueEqZero_875 addBound_3 (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (submonoidInProof (I s)).1 ((subalgebraInProof_6 D').smul_mem (isHomogeneousIdentity (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (mvPolynomialEqAeval o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (elimMemRange h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((b3Impl I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨b2Impl I, b1Impl I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (valueNeZero_2 x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := aevalIdentity_18 k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, aevalIdentity_125, e, aevalIdentity_61 k', g2, q _ (elimMemRange h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := existsNumberFieldFinrank k'
  obtain ⟨P, i1Impl, i2Impl⟩ := (Submodule.span_eq ((homogeneousSubmodule _ AlgebraicNumbersImpl j).map (aeval b).toLinearMap)).le (fMemSubmodule_3 (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, mvPolynomialIsHomogeneous AlgebraicNumbersImpl (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, i1Impl, i2Impl.symm⟩

end PureShimura.AutomorphicModel.B
