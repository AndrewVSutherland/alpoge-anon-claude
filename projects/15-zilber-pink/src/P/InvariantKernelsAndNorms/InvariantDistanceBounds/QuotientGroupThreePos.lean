import P.InvariantKernelsAndNorms.TraceFormEmbeddings.Term

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int AlgebraicIndependentIntermediate IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2 BsImpl RankMatrixCondition idealEqLog SecNilIsNilpotentSecData submoduleResidueField subgroupRingAut idealMvPolynomial_8 PolynomialEvalCondition aevalIff_2 matrixInProof_6 DenMatrixCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelModularVarieties.IntegralClosureBounds
variable {D : Dt} {w k c δ Y : ℕ} {s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {Γ : Subgroup (memPts D.n)}
abbrev expAevalIdentity (D : Dt) := MvPolynomial (Fin (existsFderivContDiff D + 1)) ℂ

theorem cardLeRelIndex_2 {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem mulMembership_3 {k' : ℕ} (a : mvPowerSeries_2 D Γ 1 k f) (b : mvPowerSeries_2 D Γ 1 k' g) : mvPowerSeries_2 D Γ 1 (k + k') fun x => f x * g x :=
  arithmeticActionIff.2 ⟨(subalgebraInProof_6 D).mul_mem (arithmeticActionIff.1 a).1 (arithmeticActionIff.1 b).1, fun γ i y m => by
    simp only [(arithmeticActionIff.1 a).2 γ i y m, (arithmeticActionIff.1 b).2 γ i y m]; ring⟩
theorem powMembership_7 (a : mvPowerSeries_2 D Γ 1 k f) (n : ℕ) : mvPowerSeries_2 D Γ 1 (n * k) fun x => f x ^ n :=
  arithmeticActionIff.2 ⟨(subalgebraInProof_6 D).pow_mem (arithmeticActionIff.1 a).1 n, fun γ i y m => by simp only [(arithmeticActionIff.1 a).2 γ i y m]; ring⟩
theorem sumMembership_13 {ι : Type} [Fintype ι] {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : ∀ i, mvPowerSeries_2 D Γ 1 k (F i)) (u : ι → ℂ) :
    mvPowerSeries_2 D Γ 1 k fun x => ∑ i, u i * F i x :=
  arithmeticActionIff.2 ⟨sumIdentity_5 _ fun i => (subalgebraInProof_6 D).smul_mem (arithmeticActionIff.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (arithmeticActionIff.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem subringIdentitySubMembership (l : Γ ≤ D.subMembership 3) (h : D.subringInProof_4 3 k f) : mvPowerSeries_2 D Γ 1 k f := arithmeticActionIff.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem subringIdentity_9 (cn : BasisAevalIdentityCondition) (l : Γ ≤ D.subMembership 3) (a : mvPowerSeries_2 D Γ 1 k f) {γ β : memPts D.n} (i : β ∈ D.subMembership 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    AutomorphicForms.idealInProof D γ k f x = AutomorphicForms.idealInProof D β k f x := by
  have m' := arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) m
  rw [← inv_mul_cancel_right γ β, ← GaloisActionOnPoints.K.subringIdentity_14 cn _ i m, AutomorphicForms.idealInProof, AutomorphicForms.idealInProof, AutomorphicForms.idealInProof, (arithmeticActionIff.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (l q)) m').1)]

theorem pNeNatDegree_10 (fs : ∀ i, D.subringInProof_4 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.subringInProof_4 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * existsFderivContDiff D + 1))
    (hδ : δ = C * (w * (c + existsFderivContDiff D) + 1) ^ (2 * existsFderivContDiff D + 1)) (h : D.subringInProof_4 3 (w * c) f) : ∃ P : Polynomial (expAevalIdentity D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (existsFderivContDiff D) → Fin (δ + 1)) → Fin (existsFderivContDiff D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + existsFderivContDiff D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have existsSubalgebraIsAlgebraic : ∀ α, (t α).degree + c * α.1 = (c + existsFderivContDiff D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + existsFderivContDiff D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← existsSubalgebraIsAlgebraic ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact subringGtMul (subringGtMvPolynomial fs (hm _ 1)) (subringGtPow_2 h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + existsFderivContDiff D) * δ) + 1 ≤ (w * (c + existsFderivContDiff D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + existsFderivContDiff D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ existsFderivContDiff D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * existsFderivContDiff D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + existsFderivContDiff D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, RelAevalAllRelData.mvPolynomialIdentity_2 (hm α _), ← existsSubalgebraIsAlgebraic α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (expAevalIdentity D) B] [IsScalarTower ℂ (expAevalIdentity D) B] [Algebra.IsIntegral (expAevalIdentity D) B]
  [FaithfulSMul (expAevalIdentity D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (expAevalIdentity D) B Q) = eval (t ^ w • s x) Q) (finsuppStrictBound : 0 < w)
  (e3Impl : ∀ k f, mvPowerSeries_2 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : MatrixZModCondition D Γ Y)
include e2 in
theorem evalIdentity_19 {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (expAevalIdentity D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 finsuppStrictBound e3Impl l
theorem ringHomBound (mulIdentity_28 : ∀ y ∈ D.X, ∃ f, D.subringInProof_4 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.subMembership 3, x = arithmeticAction γ y)
    (re : ∀ f, D.subringInProof_4 3 (w * c) f → ∃ P : Polynomial (expAevalIdentity D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (existsFderivContDiff D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.subMembership 3, (x b).1 = arithmeticAction γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 f3Impl using fun a : T => mulIdentity_28 _ (x a).2
  have o := arithmeticActionIff.1 (sumMembership_13 (fun a => subringIdentitySubMembership le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := e3Impl _ _ (subringIdentitySubMembership l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (expAevalIdentity D)) b
  refine (Finset.card_le_card (t := ((minpoly (expAevalIdentity D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (evalIdentity_19 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) finsuppStrictBound
  have := evalIdentity_19 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (expAevalIdentity D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((f3Impl a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem minpolyLeMul (lv : F.CanonicalHeightsImpl) (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (boundedDegreePolynomial : SubringBaseCondition) (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) (fs : ∀ i, D.subringInProof_4 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.subMembership 3, (x b).1 = arithmeticAction γ (x a) → b = a) → T.card ≤ δ) (a : mvPowerSeries_2 D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (expAevalIdentity D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := boundedDegreePolynomial D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, mvPolynomialInProof_2.submoduleInProof_3 D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => e3Impl _ _ (subringIdentitySubMembership l.1 (subringGt wt i))
  have hEqInProof_53 : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (aevalIdentity_41 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := cardLeRelIndex_2 l.2.1
  have a' : mvPowerSeries_2 D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact mulMembership_3 a (powMembership_7 (subringIdentitySubMembership l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := subIsSymm D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (AutomorphicForms.idealInProof D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((addBoundIdeal cn addBound_2 lv D).2.2 β _ _
      (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (d2 β q))).1 (arithmeticActionIff.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((GaloisActionOnPoints.K.subringIdentity_14 cn β i x.2).trans (subringIdentity_9 cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := submoduleMemSubring (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have p3Impl : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (expAevalIdentity D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => hEqInProof_53 Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (subringIdentity_9 cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [AutomorphicForms.idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from idealIdentityEqOne, castGtEqOne cn x.2, one_pow, div_one]
  choose Q q1Impl q2Impl using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact subringGtMul (subringGtPow_2 (fs 0) _) (fs i))
  have q3Impl : ∀ i, algebraMap (expAevalIdentity D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, hEqInProof_53, RelAevalAllRelData.mvPolynomialIdentity_2 (q1Impl i), ← q2Impl i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.aevalIdentity_3 _ mvPolynomialEqSum
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ mvPolynomialEqSum)
  obtain ⟨v, S, s1, s2⟩ := cardEqMinpoly (e := existsFderivContDiff D) b (h := algebraMap (expAevalIdentity D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := hEqInProof_53 (.X i₀ * ∏ i ∈ T, .X i) ⟨_, mvPolynomialEqSum⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.subMembership 3, a = u ^ k * AutomorphicForms.idealInProof D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (aevalIdentity_41 ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [hEqInProof_53, RelAevalAllRelData.mvPolynomialIdentity_2 q, z x x.2, mul_zero, map_zero], map_zero])
    have hValueEqZero_31 : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (aevalIdentity_41 ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have condInr : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (q3Impl i)
      rw [c, hValueEqZero_31, RelAevalAllRelData.mvPolynomialIdentity_2 (q1Impl i), ← q2Impl i x m] at this
      simpa using this
    have valueNeZero_2 : μ ^ w ≠ 0 := left_ne_zero_of_mul ((condInr 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ p3Impl).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext hValueEqZero_31, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ valueNeZero_2)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ valueNeZero_2), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← condInr, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (arithmeticAction β x) * s (arithmeticAction β x) 0 ^ (k₀ * k) / D.castGt (adjoinEqA D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (arithmeticAction β x) 0 = D.castGt (adjoinEqA D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ valueNeZero_2), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (arithmeticAction β x) / D.castGt (adjoinEqA D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, mvPolynomialEqSum⟩⟩
  choose! x u v0 hvImpl γ g1 g2 using key
  have sumMemMulCommMem : ∀ y y', fixedFieldMemIcc (D.subMembership 3) {y'} = fixedFieldMemIcc (D.subMembership 3) {y} → ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (TorCondition.xInclusion _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, t3Impl⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => fixedFieldMemIcc (D.subMembership 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => fixedFieldMemIcc (D.subMembership 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => fixedFieldMemIcc (D.subMembership 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * AutomorphicForms.idealInProof D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (t3Impl ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [hvImpl a (t1 m), z, zero_smul]; rfl), hvImpl a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := sumMemMulCommMem _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (hvImpl a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (hvImpl a₁ m₁) 0
    rw [e, show s (arithmeticAction β (x a₀)) 0 = D.castGt (adjoinEqA D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← subringIdentity_9 cn l.1 a (d2 _ q') r (x a₀).2, ← GaloisActionOnPoints.K.subringIdentity_14 cn _ i (x a₀).2, AutomorphicForms.idealInProof, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, arithmeticActionIdentity]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← arithmeticActionIdentity, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) (boundedDegreePolynomial : SubringBaseCondition) (bp : SubmoduleSubmoduleSubringCondition) (fs : FixedLocusForms.SubringMatrixCondition_4) (mulIdentity_28 : MvPolynomialSpanBoundCondition)
    (d0 : SubringLinearIndependentCondition_2) (h0 : E.submoduleField) : LieCardCondition := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := mulIdentity_28 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : PbImpl fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f siImpl hn toAffinePoint l a li => ?_⟩
  obtain ⟨w, r, finsuppStrictBound, w1Impl, z, f₁, b₁⟩ := H₁ D X hn siImpl toAffinePoint.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, s3Impl, s4Impl⟩ := existsSubringUniv lv fs three_pos dvd_rfl finsuppStrictBound f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, e3Impl⟩ := powIdentity_161 addBound_3 finsuppStrictBound (fun i => (s1 i).1) s2
  replace e3Impl := fun k f (q : mvPowerSeries_2 D Γ 1 k f) => e3Impl k f (arithmeticActionIff.1 q).1 (s3Impl Γ Y k _ l (powMembership_7 q w))
  have dg := fun f => @minpolyLeMul D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 finsuppStrictBound e3Impl l lv cn addBound_2 boundedDegreePolynomial subIsSymm s1 (ringHomBound e1 e2 finsuppStrictBound e3Impl l (c := c₂) (fun y m =>
    (H₂ D X hn siImpl toAffinePoint.2.2.2.2.1 3 w s three_pos dvd_rfl finsuppStrictBound s1 (fun k f => s4Impl 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((subalgebraInProof_6 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => pNeNatDegree_10 s1 (fun k j f => H₃ D ι X k j f siImpl hn toAffinePoint) rfl)
  have en : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | j0Impl
  · exact Nat.zero_le _
  have a' : ∀ i, mvPowerSeries_2 D Γ 1 (w * k) fun x => f i x * f ⟨0, j0Impl⟩ x ^ (w - 1) := fun i => by
    rw [mulEqAdd finsuppStrictBound]; exact mulMembership_3 (a i) (powMembership_7 (a _) _)
  choose b hb using fun i => e3Impl _ _ (a' i)
  have evalIdentity : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, j0Impl⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (finrankBound_2 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((vanishingIdealEqIdeal addBound_3 _ (arithmeticActionIff.1 (sumMembership_13 a u)).1 _ (arithmeticActionIff.1 (powMembership_7 (a ⟨0, j0Impl⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (evalIdentity u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, j0Impl⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sumMembership_13 a' u) (evalIdentity u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (w1Impl.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, p3Impl⟩ := s3Impl Γ Y k _ l (sumMembership_13 a' u)
  have := e1 _ 0 fun x t => (evalIdentity_19 (f := fun x => ∑ i, u i * (f i x * f ⟨0, j0Impl⟩ x ^ (w - 1))) e2 (evalIdentity u) P x t).trans
    ((submoduleMemSubring (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (p3Impl x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end PureShimura.InvariantKernel.J
