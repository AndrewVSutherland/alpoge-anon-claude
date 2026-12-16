import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.subgroupInProof_12
open Matrix Complex Filter Topology PureShimura.GaloisActionOnPoints.Ab
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.P (arithmeticActionMembership)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
variable {D : Dt} (K : HasDerivAtCondition D) (H : filterInProof_5) {k w r : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ} {T : numberFieldHeight D} {β : memPts D.n} {e : FlipCondition D.n ℝ}
  {θ η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {h h' : FlipCondition D.n ℂ}

def Q (k : ℕ) (e : FlipCondition D.n ℝ) (η θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (h : FlipCondition D.n ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ T : numberFieldHeight D, T.σ = .refl ℂ ∧ T.y = x ∧ K.idealInProof_4 T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem ofRealIdentity_31 (cm : SubsemiringDepMatrixCondition_4) (subIdentity_4 : SubmoduleSpanCondition_4 D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (memPts D.n)} (i : Γ.relIndex (D.subMembership 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.subMembership 3 → ∃ β ∈ D.subMembership 3, T.h * adjoinEqA D γ * e.map ofReal = adjoinEqA D β * T.h * e.map ofReal) :
    ∃ a, SubsemiringDepSubringCondition D a ∧ idealEqFinrank D a * e.map ofReal = T.h * e.map ofReal ∧ matrixInProof_4 a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, a4Impl, -⟩ := (H.matrixIdentityEqToP D K T).2.2.2.2.2.2.1
  rw [s] at a1 a4Impl
  replace a4Impl : c.h = T.h⁻¹ := a4Impl
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.subMembership 3, adjoinEqA D γ * e.map ofReal = e.map ofReal * adjoinEqA D γ := fun γ m => matrixMatrixEq_3 γ ▸ ofRealIdentity_5 K H T subIdentity_4 (subringMatrix_11 H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ subIdentity_4 a1 (ofRealIdentity_6 H subIdentity_4 a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * adjoinEqA D γ * e.map ofReal) * T.h⁻¹ := by rw [a4Impl, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (adjoinEqA D β), ofRealIdentity_6 H subIdentity_4 s, ← mul_assoc (adjoinEqA D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← a4Impl, ofRealIdentity_6 H subIdentity_4 a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have i1Impl := GaloisActionOnPoints.K.matrixEqOne_35 q.1
  replace p1 : e.map ofReal * idealEqFinrank D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 i1Impl, one_mulVec, a2]⟩
  have i2Impl : idealEqFinrank D a * idealEqFinrank D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) i1Impl).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← i2Impl, ← mul_assoc, mul_assoc T.h, p1, a4Impl, ← mul_assoc, ofRealIdentity_6 H subIdentity_4 s, mul_nonsing_inv_cancel_right _ _ u,
    ofRealIdentity_5 K H T subIdentity_4 q']

variable {K} (B : BsImpl 3 k θ)
include H B
theorem cardBound (s : T.σ = .refl ℂ) (j : K.idealInProof_4 T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.matrixIdentityEqToP D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.ofRealIdentity D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, mulLePow, -, valueEqZero_18⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.matrixIdentityEqToP D K T).1
  exact ⟨d, d1, d2, fun i => valueEqZero_18 _ _ _ (differentiableAtGtTop H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [mulLePow]⟩
theorem shift (subIdentity_4 : SubmoduleSpanCondition_4 D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, c3Impl, ofNatCond⟩ := a
  obtain ⟨d, d1, d2, d3, mulLePow⟩ := b
  obtain ⟨T, t1, t2, t3Impl, univPiFinset⟩ := p
  obtain ⟨β, m, -, q, -⟩ := subringIff_16 H B subIdentity_4 c3Impl (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, primrecGtUnpair, -, u4, hNLeT_2⟩ := post K H T (subringMatrix_11 H m)
  exact ⟨u, u1.trans t1, primrecGtUnpair.trans t2, fun i => (hNLeT_2 _ _ _ (B.2.2.1 i).1).2 (eventuallyMemNhdsWithinMono H (t3Impl i) (fun _ _ => rfl) fun x hx => by
    rw [idealEqSubring, subringIdentity_5 H.cn (B.2.2.1 i) m hx]), by rw [u4, matrixMatrixEq_3, mul_assoc, univPiFinset, ← mulLePow, q c1, mul_assoc, ofNatCond]⟩
theorem const (subIdentity_4 : SubmoduleSpanCondition_4 D e) (a : ∀ x ∈ D.X, ∃ T : numberFieldHeight D, T.σ = .refl ℂ ∧ T.y = x ∧ K.idealInProof_4 T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, t3Impl⟩ := a x hx
    exact (cardBound H B t1 t3Impl).mono fun y p => ⟨fun q => shift H B subIdentity_4 ⟨T, t1, rfl, t3Impl, rfl⟩ q p,
      fun q => shift H B subIdentity_4 p q ⟨T, t1, rfl, t3Impl, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem subIdentityEval_2 (la : ProConditionRelativeInequalityAt) (cm : SubsemiringDepMatrixCondition_4) : PlaceMaxPrimeCondition := by
  intro D K k r θ B e c subIdentity_4 he evalInProof t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p jd => ?_⟩
  · exact (up H B evalInProof (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (transitionMapImpl H B evalInProof t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B evalInProof (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => idealGt (K := K) H B dvd_rfl (finiteSingletonSubset H B i) q
  obtain ⟨T, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10⟩ := fIffIdeal K H q s p
  have ballInProof : K.idealInProof_4 T k (fun y i => η i y) θ := fun i => (powBoundInProof_10 _ _ _ _ (jd i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := adjoinLeSubmodule H fun i => (e1 i).1
  obtain ⟨a, matrixInProof_10, a1, a2⟩ := ofRealIdentity_31 K H cm subIdentity_4 t1 i fun γ m maxLeMaxRightMap => by
    obtain ⟨v, v1, v2, v3, gLePow⟩ := const H B subIdentity_4 (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, ofNatCond⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((aevalMemSubmodule H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, powBoundInProof_10⟩ := fIffIdeal K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (powBoundInProof_10 _ _ _ _ (d3 i)).2 (ofNatCond i)⟩) T.ok.1 ((aevalMemSubmodule H (subringMatrix_11 H maxLeMaxRightMap)).2 _ T.ok.1) ⟨T, t1, rfl, ballInProof, rfl⟩
    obtain ⟨u, u1, primrecGtUnpair, -, u4, -, hSupportEqSumLeCardNsmul⟩ := pre K H (subringMatrix_11 H maxLeMaxRightMap) T.ok.1 v2
    obtain ⟨β, b1Impl, -, b2Impl, -⟩ := subringIff_16 H B subIdentity_4 ballInProof (u1.trans (v1.trans t1.symm)) primrecGtUnpair fun i =>
      eventuallyMemNhdsWithinMono H (hSupportEqSumLeCardNsmul _ _ _ (v3 i)) (fun x hx => by rw [idealEqSubring]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, b1Impl, by rw [← b2Impl t1, u4, ← matrixMatrixEq_3, mul_assoc, mul_assoc, ofRealIdentity_5 K H T subIdentity_4 (subringMatrix_11 H maxLeMaxRightMap), ← mul_assoc, ← mul_assoc, gLePow]⟩
  have ch := (H.epImpl D e subIdentity_4).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.matrixIdentityEqToP D K c).1) (by
    rw [← mul_pow, ltOfLeOfNeSubAddCancel, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, jd⟩ ⟨rfl, rfl, evalInProof⟩)
  refine ⟨a, matrixInProof_10, by rw [← t2, a2, t3Impl], by rw [← univPiFinset, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (powBoundInProof_10 _ _ _ _ J).1 ((((H.matrixIdentityEqToP D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨t3Impl ▸ (fIff H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨z1Impl, z2Impl⟩ := ((H.epImpl D e subIdentity_4).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← idealIdentity_65 K H matrixInProof_10 hx, isHomogeneousEqEval_3, isHomogeneousEqEval_3, z1Impl, z2Impl]

omit H B in
theorem ballContinuousAt (cn : AutomorphicForms.BasisAevalIdentityCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition) (epImpl : OfRealCondition) (it : DifferentiableAnalyticOnNhdCondition) (rk : ProConditionIdealCondition) (un : MatrixIsNilpotentCondition) (natDegreeEqQ : ProConditionSubmoduleCondition) (fromBlocksIdentity : ContractibleSpaceIsPreconnected) (el : IsAlgebraicSubDepCondition)
    (la : ProConditionRelativeInequalityAt) (cm : SubsemiringDepMatrixCondition_4) : PlaceMaxPrimeCondition := subIdentityEval_2 ⟨cn, ofRealIdentity, matrixIdentityEqToP, epImpl, it, rk, un, natDegreeEqQ, fromBlocksIdentity, el⟩ la cm

end PureShimura.GaloisActionOnPoints.subgroupInProof_12
