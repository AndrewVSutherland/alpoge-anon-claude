import P.PureShimuraVarieties.ProjectiveEmbeddings.MatrixCons
import P.PureShimuraVarieties.ProjectiveEmbeddings.NumberFieldHeight
import P.PureShimuraVarieties.ProjectiveEmbeddings.MaximalCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction MvPolynomial
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open PureShimura.AutomorphicForms (adjoinEqA Bd)
variable {D : Dt} {Γ Λ : Subgroup (memPts D.n)} {k w : ℕ} {u f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {V : Set (MatrixMvPolynomialCondition D.n ℝ)}

theorem mulLeAdd_19 (a : matrixInProof_18 D Γ k u) (b : matrixInProof_18 D Γ w f) : matrixInProof_18 D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def MatrixSubMembershipCondition_2 : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.castGtDet, matrixInProof_18 D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : padicAlgCl)
include v
theorem arithmeticActionDen_2 (le : Λ ≤ D.subMembership 1) (nm : ∀ γ ∈ D.subMembership 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.subMembership 1) (m : u ∈ D.castGtDet)
    (l : matrixInProof_18 D Λ w u) : ∃ f ∈ D.castGtDet, matrixInProof_18 D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (arithmeticAction γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (arithmeticAction γ y)) * (D.castGt (adjoinEqA D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.valueNeZero_11 ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (arithmeticActionMemMinpolyIdentity v.ho (subgroupEquiv_2 v.lv g) m) (pow_mem (fMemMinpolyIdentity (k := 1) v.nu (arithmeticGt_2 ((v.ho D).1 _) fun y b => K.valueNeZero_11 ⟨γ, g⟩ b)
      (valuationLePow_6.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.aevalIdentity ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.valueNeZero_11 ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (arithmeticActionMembership v.lv g b)
    have e1 : D.castGt (adjoinEqA D (γ * s)) y = D.castGt (adjoinEqA D γ) (arithmeticAction s y) * D.castGt (adjoinEqA D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.castGt (adjoinEqA D (γ * s * γ⁻¹ * γ)) y = D.castGt (adjoinEqA D (γ * s * γ⁻¹)) (arithmeticAction γ y) * D.castGt (adjoinEqA D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.castGt (adjoinEqA D γ) y ≠ 0 := K.valueNeZero_11 ⟨γ, g⟩ b
    have n2Impl : D.castGt (adjoinEqA D γ) (arithmeticAction s y) ≠ 0 := K.valueNeZero_11 ⟨γ, g⟩ (arithmeticActionMembership v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [arithmeticActionIdentity, arithmeticActionIdentity_2, arithmeticActionIdentity, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem existsCutOutInWeightSubMembership (finrankEqProd : PtsTailGtCondition) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : AddSubgroupEncardCondition D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, MatrixSubMembershipCondition_2 D Λ w V → CutOutInWeightImpl D.X θ N (fixedFieldMemIcc (D.subMembership 3) V) := by
  classical
  obtain ⟨N, h⟩ := finrankEqProd D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := submoduleZModEqAlg f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ fixedFieldMemIcc (D.subMembership 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ arithmeticActionMembership v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 primrecGtUnpair wittVector u4 using fun s : T => b _ (arithmeticActionMembership v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (arithmeticActionIdentity_2 _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, primrecGtUnpair i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := arithmeticActionEqZero_4 v (u := fun y i => u i y) f primrecGtUnpair m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ arithmeticActionMembership v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, arithmeticActionIdentity_2, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, arithmeticActionIdentity,
    primrecGtUnpair _ s j _ (arithmeticActionMembership v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).valueNeZero_11 ⟨s, subMembershipMembership v.lv (subgroupEquiv_2 v.lv (f.1 j))⟩
    (arithmeticActionMembership v.lv (t β i) m.1))) (wittVector ⟨β, i⟩) this

theorem iocLeB (zp : ZilberPink) (fb : IdealMvPolynomialCondition_3) (sc : SubsemiringDepAlgebraMapCondition) (comapIffValuation : SubringCharZeroCondition) (finrankEqProd : PtsTailGtCondition) (supportEqUpdate : SubMembershipIsFormCondition) (dg : BinaryPolynomialIsAlgClosedCondition) (c2 : SubgroupInrBoundCondition) (toAffinePoint : BaseCutOutInWeightCondition)
    (S : EvenAevalIdentityValuationData) (ar : DimCondition D.L D.y₀ Γ) : UniformImpl D.L D.y₀ Γ := by
  have h := maxIdentity v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm D.L D.y₀ Γ k f},
      ∀ B, IsFrame D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, expLeNorm, le, ltAckRightAck, nm, c, c', -, n, -⟩ := evalEqPow v.n1 v.kroneckerMapEqTrace v.p2 v.lv v.subringInProof_18 v.ixImpl v.ho v.psImpl v.isHomogeneousIdentity v.sp B ar
  have a := maxIdentity v (isIntegralDistinct v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.ixImpl D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, Special D.L D.y₀ Λ S → ∀ γ ∈ D.subMembership 1, Special D.L D.y₀ Λ (arithmeticAction γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := subIdentity_15 v.lv g a
    exact ⟨U', a', e ▸ b.image _, (subgroupIdentity_2 nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, mvPolynomialInProof, primeInProof⟩ := B.full
  obtain ⟨N, hN⟩ := existsCutOutInWeightSubMembership v finrankEqProd B ⟨ltAckRightAck, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (mvPolynomialLeFinrank v zp fb B) N
  obtain ⟨C', up⟩ := (comapIffValuation _ _ _ _ _ _ _ _ D.subMembershipSubalgebra c n (fun S h γ => mv S h _ (expLeNorm γ.2))
    (fun S => by simpa only [topIdentity_2] using isSymmPowBound ltAckRightAck S) (a.snd v)).2 C
  have kkImpl : ∀ V ∈ {V | MatrixSubMembershipCondition_2 D Λ (k₀ * δ) V}, SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Λ) V ∧ (∀ γ : D.subMembership 3, MatrixSubMembershipCondition_2 D Λ (k₀ * δ) (arithmeticAction γ.1 '' V)) ∧
      ∀ V' ∈ {V | MatrixSubMembershipCondition_2 D Λ (k₀ * δ) V}, MatrixSubMembershipCondition_2 D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨closedIffMvPolynomial.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, inrBoundIdentity.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, primrecGtUnpair, wittVector, u4⟩ := b.2 _ (arithmeticActionMembership v.lv (ltAckRightAck g) (b.1 i)) j
      wittVector ((primrecGtUnpair γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => arithmeticActionMembership v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, primrecGtUnpair, wittVector, u4⟩ := b.2 _ (arithmeticActionMembership v.lv γ⁻¹.2 i) fun z => j ⟨_, z, arithmeticActionIdentity_2 γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, f3Impl⟩ := arithmeticActionDen_2 v a.g1 nm (expLeNorm γ⁻¹.2) u1 primrecGtUnpair
      exact ⟨f, f1, f2, mt (f3Impl y i).1 wittVector, forall_mem_image.2 fun x z => (f3Impl _ (arithmeticActionMembership v.lv γ.2 (b.1 z))).2
        ((congrArg u (arithmeticActionIdentity_2 γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(kkImpl V b).1, (kkImpl V b).2.1, (kkImpl V b).2.2, (topIdentity_2 _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (mvPolynomialLeFinrank v zp fb B) N
  obtain ⟨-, u1, primrecGtUnpair, -⟩ := c2 _ _ _ _ _ _ _ _ D.subMembershipSubalgebra c n (fun S h γ => mv S h _ (expLeNorm γ.2))
    (fun S => by simpa only [topIdentity_2] using isSymmPowBound ltAckRightAck S) (a.snd v)
  obtain ⟨wittVector, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (Special D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [topIdentity_2] using isSymmPowBound le S) (a.snd v)
  have := c'.fin
  choose b toAffinePoint using toAffinePoint D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := supportEqUpdate D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have submatrixEqMul : MatrixSubMembershipCondition_2 D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, f3Impl⟩ : ∃ f ∈ T, ∃ G, IsFrame D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨b1Impl, b2Impl, b3Impl⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, x2Impl⟩ := (primeInProof m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (fMemMinpolyIdentity v.nu b1Impl b3Impl) k₀) (show _ ∈ minpolyIdentity D from x1), mul_add k₀ k m ▸ mulLeAdd_19
        (matrixInProof_263 (fun γ g => b2Impl γ (le g)) k₀) fun γ g => x2Impl γ (ltAckRightAck g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ f3Impl))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff mvPolynomialInProof.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold Optimal defect dim chains Subvariety
  rw [h.e]
  refine ⟨(((comapIffValuation _ _ _ _ _ _ _ _ (Special D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [topIdentity_2] using isSymmPowBound le S) (a.snd v)).1 V cl).trans (up V submatrixEqMul)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := wittVector V W cl w
  obtain ⟨V', i, j⟩ := u1 _ kkImpl V submatrixEqMul Y y
  obtain ⟨Z, z1Impl, z2Impl⟩ := dg _ ((topIdentity_2 _ V').symm ▸ hN V' i) _ j
  have z : SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := z1Impl; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (primrecGtUnpair Z Y z y.1 z2Impl)
  obtain ⟨R, r1, r2⟩ := toAffinePoint s Z z1Impl
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (topIdentity_2 _ _).trans r2⟩, o⟩

end PureShimura.ProjectiveEmbedding
