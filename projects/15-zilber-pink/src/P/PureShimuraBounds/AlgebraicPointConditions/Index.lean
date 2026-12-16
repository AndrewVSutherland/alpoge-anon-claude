import P.PureShimuraBounds.AlgebraicPointConditions.Measure
import P.PureShimuraBounds.AlgebraicPointConditions.AbcStatementUniform
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict2
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.toLexInProof.intermediateFieldInProof_8
open Set Pointwise
theorem mvPolynomialEqAeval {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : intermediateFieldInProof_8 Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = rangeLeStar Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, CoeffConstantZeroCondition C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.toSubringInProof k) ▸ l⟩, (m.2 V (q.c.toSubringInProof k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.cardFactorial (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.isNonarchimedeanFactorial c).2, wInclusion_2 (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.selImpl s (q.c.toSubringInProof c) d
  refine e'.trans ((q.distIdentity_6 (q.t μ m') (q.c.toSubringInProof c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end PureShimuraBounds.B.toLexInProof.intermediateFieldInProof_8

namespace PureShimuraBounds.F
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix MvPolynomial PureShimuraBounds.B.toLexInProof Pointwise
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
def NumberFieldValuationSubringCondition_4 : Prop := BaseCondition fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.subringInProof_4 M k (θ' · i)) →
  UnivCastCondition D θ 𝔉 c → UnivCastCondition D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : PureShimura.F.CanonicalHeightsImpl) {D : Dt} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (MatrixMvPolynomialCondition D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : Index D.L D.y₀ (D.subMembership M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.subMembership 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => subgroupEquiv_2 lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨subgroupEquiv_2 lv (mul_mem (inv_mem (t1 a ⟨γ, subMembershipMembership lv u, e⟩)) (subMembershipMembership lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, subMembershipMembership lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : SubringAddSubgroupCondition) (ho : CastGtContinuousOnCondition)
include fr ho
theorem univInProof_6 (psImpl : SubMembershipClosedCondition) (B : D.Base M θ 𝒯) (h : CutOutInWeight D.L D.y₀ (D.subMembership M) δ V) : MvPolynomialEvalCondition_5 D.X θ Set.univ δ V := by
  have le : D.subMembership M ≤ D.subMembership 1 := fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  obtain ⟨d, d0, derivationRatFunc_2, up, -⟩ := AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho le
  obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, SubfieldWittVectorCondition Set.univ δ P ∧ ∀ y F, IsFrame D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (primeInProof j (φ ^ k)).1 ⟨(minpolyIdentity D).pow_mem ((psImpl D _ le).1 ⟨j, b⟩) k, matrixInProof_263 b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff mvPolynomialInProof.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (derivationRatFunc_2 y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem pNeNatDegree_2 (ch : BasisDifferentiableCondition) (nu : PrimrecPrimrecRelCondition_2) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.subringInProof_4 M k (θ · i))
    (h : MvPolynomialEvalCondition_5 D.X θ Set.univ δ V) : CutOutInWeight D.L D.y₀ (D.subMembership M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, derivationRatFunc_2, -, totalDegreeIffEval⟩ := AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho (Γ := D.subMembership M) fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), IsForm D.L D.y₀ (D.subMembership M) j f) ∧ ∀ y F, IsFrame D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : matrixInProof_18 D (D.subMembership M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (arithmeticAction γ y) = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, OptimalSubvarieties.mvPolynomialIdentity_2 p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := totalDegreeIffEval _ _ ((minpolyIdentity D).mul_mem (prodDistinct fun i _ => B.differentiableAtGtTop i) (mvPolynomialMemMinpolyIdentity B.differentiableAtGtTop P)).1 la
      (AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 lv ch nu M0 B v (mvPolynomialMemMinpolyIdentity B.differentiableAtGtTop P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.aevalIdentity_3 y u
  obtain ⟨F, x⟩ := derivationRatFunc_2 y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem subMembershipBound (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (subringInProof_18 : CharZeroFamCondition_2) (ch : BasisDifferentiableCondition) (nu : PrimrecPrimrecRelCondition_2) (psImpl : SubMembershipClosedCondition) (isHomogeneousIdentity : MatrixIsHomogeneousCondition) (evalEqOne : PureShimuraBounds.B.GaussianRealDistCondition) (finrankEqProd : PureShimuraBounds.B.SubgroupMemPtsCondition) : NumberFieldValuationSubringCondition_4 := by
  intro D M κ' _ θ' finiteSet M0 M3Impl B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u injectiveNeSubmatrix hS lt
  classical
  have le : D.subMembership M ≤ D.subMembership 1 := fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  obtain ⟨T, t, q⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨subgroupEquiv_2 lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 M3Impl).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (idealEqLog lv)
  rw [show Closed D.L D.y₀ (D.subMembership M) = SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ') from funext fun W => propext
    ((isHomogeneousIdentity D _ le W).trans (((psImpl D _ le).2.1 W).trans (subringInProof_18 D M _ _ _ M0 M3Impl B' W).symm))] at q
  let := measureInProof_2 D.n
  have submatrixEqMul := pNeNatDegree_2 lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.mvPolynomialEqAeval (B := A) submatrixEqMul (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, y1Impl, y2, rfl, hRLeY, maxInProof, ofRealInv⟩ := h _ e _ e0 (univInProof_6 lv fr ho psImpl B (pt p₀ m₀).1) X _ u injectiveNeSubmatrix
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := PureShimura.SubmoduleCondition_4.M.isGaloisLeFinrank k2Impl B' y1Impl
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, y1Impl, y2, rfl, hRLeY, maxInProof, fun s o =>
    ⟨(pt _ m).2.2 W w1Impl (w2Impl 0 (Metric.mem_ball_self one_pos)) (submoduleExpSym _ (q.comapIdentity (q.c'.toSubringInProof (pt _ m).1)) fun s o => (ofRealInv s o).1) (w2Impl s o), (ofRealInv s o).2⟩⟩

end PureShimuraBounds.F
