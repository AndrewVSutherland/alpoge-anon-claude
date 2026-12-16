import P.PadicFrobeniusMethod.WeightSupportedMatrices.ToLocS
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubringCardCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices K A MvPowerSeries
open matrixInProof_3 (EtaleCoordinates)
section
variable {n l p : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : FlipCondition n A}
theorem gInProof (h : CommuteIsHomogeneousCondition φ G G' k) (h' : CommuteIsHomogeneousCondition φ G' G'' k') : CommuteIsHomogeneousCondition φ G G'' (k' * k) := by
  rw [CommuteIsHomogeneousCondition, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem mulNonsingInvCancelRightMulAssoc (h : CommuteIsHomogeneousCondition φ G G' k) (u : IsUnit k.det) : CommuteIsHomogeneousCondition φ G' G k⁻¹ := by
  rw [CommuteIsHomogeneousCondition, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem adjoinEqTop_4 {Λ} {S : Subring A} (h : k ∈ ChevalleyGroups.G H Λ S) : k ∈ ChevalleyGroups.G H ⊤ ⊤ := (sup_le (ChevalleyGroups.maxBound fun ν _ _ _ => ChevalleyGroups.gMembership
  (ChevalleyGroups.submonoidSubsetClosureMem ν trivial trivial)) (ChevalleyGroups.monotoneLe fun _ a _ _ _ => ChevalleyGroups.leSupRightMvPolynomialMem (Λ := ⊤) (A := ⊤) a trivial trivial) : ChevalleyGroups.T H S ⊔ ChevalleyGroups.U H S Λ ≤ ChevalleyGroups.G H ⊤ ⊤) h
theorem powIdentity_141 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.finrankEqSubmodule μ ϖ * derivationSubmodule p H μ A = (p : A) • 1 ∧
    derivationSubmodule p H μ A * H.finrankEqSubmodule μ ϖ = (p : A) • 1 := by
  rw [derivationSubmodule, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem supportEqUpdate {R : Type} [CommRing R] (h : IsRegularIsAdicCompleteCondition p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : KillKillData R) (x : A) :
    d (ι x) = 0 := isHausdorff h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem adjoinEqTop_5 {Λ} (h : DerivationSubmoduleDiagonalCondition H Λ k) : DerivationSubmoduleDiagonalCondition H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q : Pt e} {η : FlipCondition D.n (expAevalIdentity p)} {Λ : ChevalleyGroups.LtImpl e.l}
  {c c' : EtaleCoordinates e.w C e.s 3} {h h' b b' g : FlipCondition e.s.N e.K} {k k' : FlipCondition e.s.N ℂ} {G G' j : FlipCondition e.s.N e.W} {Y : FlipCondition e.s.N e.w.V}
variable (e) in
abbrev matrixInProof_23 : FlipCondition e.s.N e.K →+* FlipCondition e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev padicIntDistinct : FlipCondition e.s.N e.W →+* FlipCondition e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev starIdentity_4 : FlipCondition e.s.N e.K →+* FlipCondition e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem injectiveMatrix_2 : Function.Injective (matrixInProof_23 e) := Matrix.map_injective Subtype.val_injective
theorem resInProof_10 {x x'} (r : KillingFormToSubmoduleCondition P Q) (u : RelativeInequalityAt P c x (k * comapIffValuation e Y)) (v : RelativeInequalityAt Q c x' k) (t : T e.toLoc (subMemSubmodule c) x x' Y) : subringInProof_13 P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem existsRelativeInequalityAtToLoc (n : subringInProof_13 P Q) : ∃ c x x' k Y, RelativeInequalityAt P c x (k * comapIffValuation e Y) ∧ RelativeInequalityAt Q c x' k ∧ T e.toLoc (subMemSubmodule c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, nilCons y _ _⟩
theorem relativeInequalityAtFinrank {x} (u : RelativeInequalityAt P c x k) (g) : RelativeInequalityAt (P.finrankIdentity g) c x (matrixInProof_23 e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := mulMemExistsSingle_2 u; relativeInequalityAt u.1 (by rw [Matrix.mul_assoc]; exact finrankIdentity_5 w g) k o
theorem powEqFinrankIdentity (r : KillingFormToSubmoduleCondition P Q) (g) : KillingFormToSubmoduleCondition P (Q.finrankIdentity g) ∧ KillingFormToSubmoduleCondition (P.finrankIdentity g) (Q.finrankIdentity g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.finrankIdentity g, u, finrankIdentity_5 v g, w⟩, P'.finrankIdentity g, Q'.finrankIdentity g, finrankIdentity_5 u g, finrankIdentity_5 v g, w⟩
theorem polynomialIdentityIffValuation {S : Pt e} (r : KillingFormToSubmoduleCondition P Q) (u : Eq Q S) : KillingFormToSubmoduleCondition P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, mulLeftMulIdentity (mulIdentityAdjoinIff u) v, w⟩
theorem subringInProof_140 {S : Pt e} (n : subringInProof_13 P Q) (u : Eq Q S) : subringInProof_13 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := existsRelativeInequalityAtToLoc n; resInProof_10 (polynomialIdentityIffValuation n.1 u) a (relativeInequalityAtIff b u) t
theorem differentiableAtEqToP (q : b * starIdentity_4 e h * padicIntDistinct e G = (p : e.K) • h) (u : CommuteIsHomogeneousCondition e.toRingHomSubtype G' G j) :
    b * starIdentity_4 e (h * padicIntDistinct e j) * padicIntDistinct e G' = (p : e.K) • (h * padicIntDistinct e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (padicIntDistinct e G), ← map_mul (padicIntDistinct e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem isRegularInProof : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def continuousMultilinearMap (x : c.R →+* e.W) : Prop := h ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ RelativeInequalityAt P c (e.ι.comp x) (matrixInProof_23 e h) ∧ repEqZero p e.H (subMemSubmodule c) e.toRingHomSubtype x G ∧
  b * starIdentity_4 e h * padicIntDistinct e G = (p : e.K) • h
theorem continuousMultilinearMap.mk {x} (m : continuousMultilinearMap P c h b G x) : intermediateFieldMatrix P h b := ⟨m.1, c, x, m.2.1, _, G, natDegreeEqQ m.2.1.1, m.2.2⟩

variable (E : ackIterateSuccApply e)
include E
theorem ackIterateSuccApply.toSubmoduleInProof_3 (m : intermediateFieldMatrix P h b) : ∃ c G x, continuousMultilinearMap P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.adjoinEqTop a.1 f).1 v, w⟩
theorem ackIterateSuccApply.subgroupEquiv_2 {R : Type} [CommRing R] (τ : e.W →+* R) {g : FlipCondition e.s.N R} (m : g ∈ ChevalleyGroups.G e.H Λ ⊤) : DerivationSubmoduleDiagonalCondition e.H Λ g ∧ g⁻¹ ∈ ChevalleyGroups.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ ChevalleyGroups.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => ChevalleyGroups.mapMatrixMemTop φ (a.two u) m⟩
theorem ackIterateSuccApply.subInProof_6 : g ∈ ChevalleyGroups.G e.H Λ e.W.toSubring ↔ ∃ j ∈ ChevalleyGroups.G e.H Λ ⊤, padicIntDistinct e j = g :=
  let ⟨_, a, u⟩ := E.G; (ChevalleyGroups.subringIdentity_2 (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem ackIterateSuccApply.algebraMapIdentity_4 (a : DerivationSubmoduleDiagonalCondition e.H ⊤ j) (m : matrixInProof_23 e (padicIntDistinct e j) ∈ ChevalleyGroups.G e.H ⊤ ⊤) : j ∈ ChevalleyGroups.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem ackIterateSuccApply.isOpenMemTarget {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : PrimrecPrimrecRelCondition e.H (subMemSubmodule c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ ChevalleyGroups.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (subalgebraSubring m) _ _ _ _ _ E.pderivEqTotalDegree y.1).2 j y; b.isOpenMemTarget u s (E.valuationBound ▸ t)
theorem ackIterateSuccApply.mulIdentity_493 {R : Type} [CommRing R] {m} {a : HasDerivAtCondition e.s.N m R} (o : a.SubringLamCondition p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * comapIffValuation e Y⁻¹ * comapIffValuation e Y = k ∧ k * comapIffValuation e Y * comapIffValuation e Y⁻¹ = k := by
  have u := analyticAtGtDet (t.subgroupEquiv_2 E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem ackIterateSuccApply.valuationStrictBound {u} (n : subringInProof_13 P Q) (v : RelativeInequalityAt (Q.existsDetNatAbs η) c' u k) : ∃ u' Y, RelativeInequalityAt (P.existsDetNatAbs η) c' u' (k * comapIffValuation e Y) ∧ T e.toLoc (subMemSubmodule c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := existsRelativeInequalityAtToLoc n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.colIdentity a' v
  obtain ⟨z', Z, rfl, s, q1Impl⟩ := t.up E.v (E.K ⊤) (subalgebraSubring m) o.sumLeMul o.ul
  obtain ⟨Y', s', q2Impl⟩ := s.transitionMapImpl E.v (E.K ⊤) (subalgebraSubring v.1) o'.sumLeMul
  exact ⟨_, Y', r P z' _ _ n.1 ((subIff_9.1 s.valuationStrictBound_2).euclideanSpace_2 rangeIoiDivisorsImage_2.reflImpl) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, q1Impl, q2Impl, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem ackIterateSuccApply.existsMatrixPts {u} (n : subringInProof_13 P Q) (v : RelativeInequalityAt Q c' u k) : ∃ u' Y, RelativeInequalityAt P c' u' (k * comapIffValuation e Y) ∧ T e.toLoc (subMemSubmodule c') u' u Y :=
  hk1Impl P ▸ E.valuationStrictBound n ((hk1Impl Q).symm ▸ v)
theorem ackIterateSuccApply.trans {S : Pt e} (n : subringInProof_13 P Q) (n' : subringInProof_13 Q S) : subringInProof_13 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := existsRelativeInequalityAtToLoc n'; let ⟨_, _, a', t'⟩ := E.existsMatrixPts n a
  resInProof_10 (powBoundInProof_82 E.submoduleSubgroup n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (subalgebraSubring a.1) t)
theorem ackIterateSuccApply.uniformPoints_7 {x x'} (n : subringInProof_13 P Q) (u : RelativeInequalityAt P c x k) (v : RelativeInequalityAt Q c x' k') (t : T e.toLoc (subMemSubmodule c) x x' Y) : k = k' * comapIffValuation e Y := by
  obtain ⟨z, Z, a, s⟩ := E.existsMatrixPts n v
  obtain ⟨rfl, rfl⟩ := E.relativeInequalityAtIff u a (((subIff_9.1 t.valuationStrictBound_2).euclideanSpace_2 rangeIoiDivisorsImage_2.reflImpl).euclideanSpace_2 ((subIff_9.1 s.valuationStrictBound_2).euclideanSpace_2 rangeIoiDivisorsImage_2.reflImpl))
  rw [s.toPIdentity E.v (E.K ⊤) (subalgebraSubring v.1) t]
theorem ackIterateSuccApply.uEqSubalgebra {x u} (m : continuousMultilinearMap P c h b G x) (i : η ∈ e.subfieldOneMem) (v : RelativeInequalityAt (P.existsDetNatAbs η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ continuousMultilinearMap (P.existsDetNatAbs η) c' (h * padicIntDistinct e j) b G' x' := by
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := m
  obtain ⟨k₁, k1Impl, -, k2Impl⟩ := (E.hk P c _ _ prodEqMul η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.colIdentity prodEqMul v
  obtain ⟨w, rfl, rfl⟩ := E.zIdentity_42 m prodEqMul.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := aevalIdentity_7 o'.aut w
  obtain rfl : k = matrixInProof_23 e (h * padicIntDistinct e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show matrixInProof_23 e h * matrixInProof_23 e (padicIntDistinct e (Γ.map w)) = k * matrixInProof_23 e (padicIntDistinct e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (analyticAtGtDet a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at k2Impl
  have j := E.algebraMapIdentity_4 (addMemIsUnitNonsingInvIff (aevalIdentity_7 o.aut w) (isAlgebraicValuation a)) (inv_eq_left_inv (((E.subgroupEquiv_2 e.W.subtype m1).1.1.1.map (matrixInProof_23 e)).mul_left_cancel
    (k2Impl.symm.trans (mul_one _).symm)) ▸ (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) (adjoinEqTop_4 k1Impl)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.subgroupEquiv_2 (.id _) j).2.2 _), v, f2,
    differentiableAtEqToP modelInProof (gInProof (mulNonsingInvCancelRightMulAssoc (o'.fb w F G' f1 f2) (analyticAtGtDet a)) (o.fb w F G f1 maxLeMaxRightMap))⟩
theorem ackIterateSuccApply.subInProof {x} (m : continuousMultilinearMap P c h b G x) : ∃ j ∈ ChevalleyGroups.G e.H ⊤ ⊤, h⁻¹ * b * starIdentity_4 e h = padicIntDistinct e j * e.H.finrankEqSubmodule e.μ e.ϖ := by
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c prodEqMul.1 x).2 G maxLeMaxRightMap).1
  obtain ⟨Y, y, q'⟩ := maxLeMaxRightMap
  obtain ⟨g₀, g1, g2⟩ := e.matrixInProof_50.inr 3 c prodEqMul.1 _ (e.ι.comp x) (natDegreeEqQ prodEqMul.1)
  obtain ⟨d1, d2⟩ := powIdentity_141 (eNNRealLeMul e.tosubmoduleInProof_7) e.hϖ
  have q1Impl : padicIntDistinct e G = derivationSubmodule p e.H e.μ e.K * padicIntDistinct e g := by rw [q, map_mul, ← derivationSubmoduleIdentity e.W.subtype]; rfl
  have : matrixInProof_23 e (padicIntDistinct e g) = matrixInProof_23 e (e.H.finrankEqSubmodule e.μ e.ϖ * padicIntDistinct e Y) * g₀ := gIdentity_2 (.of_ne_zero (Nat.cast_ne_zero.2 (mvPolynomialIsHomogeneous (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • matrixInProof_23 e (padicIntDistinct e g) = matrixInProof_23 e ((p : e.K) • padicIntDistinct e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← q1Impl, q', map_mul (padicIntDistinct e), ← mul_assoc, map_mul]
    rfl)
  have j := E.algebraMapIdentity_4 a (this ▸ mul_mem ((E.subgroupEquiv_2 e.W.subtype (mul_mem (ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem _ trivial trivial))
    ((E.subgroupEquiv_2 (.id _) (E.isOpenMemTarget prodEqMul.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.subgroupEquiv_2 (.id _) j).2.1, gIdentity_2 isRegularInProof ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (derivationSubmodule _ _ _ _), ← map_one (padicIntDistinct e), ← mul_nonsing_inv _ (analyticAtGtDet a), map_mul, ← mul_assoc (derivationSubmodule _ _ _ _),
    ← q1Impl, mul_assoc (padicIntDistinct e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, modelInProof, mul_smul_comm,
    nonsing_inv_mul _ (analyticAtGtDet (E.subgroupEquiv_2 e.W.subtype m1).1), smul_one_mul]
theorem ackIterateSuccApply.mvPolynomialNeAeval {x x'} (m : continuousMultilinearMap P c h b G x) (m' : continuousMultilinearMap Q c' h' b' G' x') (r : KillingFormToSubmoduleCondition P Q) : ∃ z, ∃ j ∈ ChevalleyGroups.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ ChevalleyGroups.G e.H ⊤ ⊤,
    continuousMultilinearMap Q c (h' * padicIntDistinct e j) b' F z ∧ T e.toLoc (subMemSubmodule c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ CommuteIsHomogeneousCondition e.toRingHomSubtype G F Y := by
  obtain ⟨u, k, v, n⟩ := existsXH E.submoduleSubgroup m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, j1Impl, w⟩ := E.uEqSubalgebra m' oneMembership_2 ((hk1Impl Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (subalgebraSubring v.1) _ _ _ _ _ E.pderivEqTotalDegree (E.isIntegralIdeal n)).1
  exact ⟨z, j, j1Impl, F, Y, E.isOpenMemTarget v.1 y, hk1Impl Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem ackIterateSuccApply.overEqLift (m : h ∈ ChevalleyGroups.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.subgroupEquiv_2 e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (auImpl : ChevalleyGroups.SubfieldCountableCondition) (elimBound : SubringCountableCondition) (red : SubmoduleIsHomogeneousCondition)
include ty nat idealIdentity fb auImpl elimBound red
theorem natIdealIdentity : SubringFinrankIdentityCondition := fun D C g s => (algebraMapIdentity_6 ty nat idealIdentity fb auImpl elimBound red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := existsRelativeInequalityAtToLoc n
    refine ⟨resInProof_10 (powBoundCoprimeMatrix E.submoduleSubgroup n.1) ((E.mulIdentity_493 (subalgebraSubring u.1) t).2.symm ▸ v) u (t.symm E.v K (subalgebraSubring u.1)), fun S w => w.elim (E.trans n) (subringInProof_140 n),
      fun η i => ?_, fun g => resInProof_10 (powEqFinrankIdentity n.1 g).2 (by rw [mul_assoc]; exact relativeInequalityAtFinrank u g) (relativeInequalityAtFinrank v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.valuationStrictBound n w
      exact resInProof_10 (E.comapInProof_2 P Q n.1 η (subgroupZModMembership i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.existsMatrixPts n a'
    obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := (E.hk P c _ _ a 1 oneMembership_2).2 _ _ _ ((hk1Impl P).symm ▸ w)
    have r : h⁻¹ * h' * (comapIffValuation e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← hValuationSubringGtPowerSeries, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := aIdentityAddMem j2Impl (analyticAtGtDet (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) (adjoinEqTop_4 j1Impl)).1).isRegular
      (inv_eq_right_inv r ▸ insertDistinct f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.normLePadicAlgCl E.v K (subalgebraSubring w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact coprimeMatrix_2 E.submoduleSubgroup w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.toSubmoduleInProof_3 m
  have u := m.2.1
  have o := subalgebraSubring u.1
  have d := fun {g} (m : g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring e.K)) => analyticAtGtDet (E.subgroupEquiv_2 e.W.subtype m).1
  refine ⟨resInProof_10 ?_ (by rwa [map_one, mul_one]) u (.reflImpl E.v K o _), (E.subInProof m).elim fun j w => ⟨_, E.subInProof_6.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => continuousMultilinearMap.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact relativeInequalityAtFinrank u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := mulMemExistsSingle_2 u
    exact polynomialIdentityEqIdeal (coprimeMatrix w) (coprimeMatrix w) k (intermediateFieldFrame.reflImpl (subringMatrix_2 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, j1Impl, w⟩ := E.uEqSubalgebra m i w
    exact ⟨_, w.mk, _, E.subInProof_6.2 ⟨j, j1Impl, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = starIdentity_4 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.subgroupEquiv_2 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.toSubmoduleInProof_3 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, j1Impl, F, Y, y1Impl, w, t, q⟩ := E.mvPolynomialNeAeval m m' n.1
      obtain rfl : h = h' * padicIntDistinct e j * padicIntDistinct e Y := injectiveMatrix_2 ((E.uniformPoints_7 n u w.2.1 t).trans (map_mul (matrixInProof_23 e) _ (padicIntDistinct e Y)).symm)
      have s := differentiableAtEqToP w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.subgroupEquiv_2 (.id _) (mul_mem j1Impl y1Impl)
      exact ⟨(E.overEqLift m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.subInProof_6.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (analyticAtGtDet i.1), map_one, mul_one]⟩
    obtain ⟨z, j, j1Impl, F, Y, y1Impl, w, t, -⟩ := E.mvPolynomialNeAeval m m' r
    have i := mul_mem w.1 ((E.subgroupEquiv_2 (.id _) y1Impl).2.2 e.W.subtype)
    have s : ∀ g, matrixInProof_23 e g * matrixInProof_23 e (h' * padicIntDistinct e j) * comapIffValuation e (Y.map e.ι) = matrixInProof_23 e (g * (h' * padicIntDistinct e j * padicIntDistinct e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (padicIntDistinct e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.subgroupEquiv_2 e.W.subtype i).2.1, resInProof_10 (powEqFinrankIdentity r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (relativeInequalityAtFinrank w.2.1 _) t⟩, fun g n => by
        rw [injectiveMatrix_2 ((E.uniformPoints_7 n.2 u (relativeInequalityAtFinrank w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.idealIdentity E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 t.valuationStrictBound_2) (matrixInProof_23 e h * comapIffValuation e Y⁻¹)
  refine ⟨Q, c, x', _, resInProof_10 r ((E.mulIdentity_493 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = matrixInProof_23 e h * comapIffValuation e Y⁻¹ * comapIffValuation e Y from (E.mulIdentity_493 o t).1.symm, mul_assoc _ (comapIffValuation e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.subgroupEquiv_2 e.W.subtype m.1).1.1.1.map (matrixInProof_23 e)).mul ((isAlgebraicValuation (t.subgroupEquiv_2 E.v K o).1).1.1.map (comapIffValuation e))))]⟩

theorem metricStrictBound (algebIdentityImp : LiftBijectiveCondition) (bothIdealIdentity : DerivationConditionMvPowerSeries) : SubsemiringDepCondition := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := algebraMapIdentity_6 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := algebIdentityImp _ _ g.H g.hH.1
  obtain ⟨c3Impl, -, h3⟩ := bothIdealIdentity _ _ g.H g.hH.1
  refine ⟨c1 + c2 + c3Impl, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, mvPolynomialInProof, rfl⟩ i ⟨j, j0Impl, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, maxLeMaxRightMap, modelInProof⟩ := E.toSubmoduleInProof_3 m
  obtain ⟨k, k1Impl, rfl⟩ := E.subInProof_6.1 mvPolynomialInProof
  obtain ⟨j, j1Impl, rfl⟩ := E.subInProof_6.1 j0Impl
  have w := elimBound.2 p e.toLoc
  have ackBound_6 := (E.subgroupEquiv_2 (.id _) k1Impl).1
  have evalFderiv := (E.subgroupEquiv_2 (.id _) j1Impl).1
  obtain ⟨n, a, o, finrankEqSubmodule, polynomialInProof, g0Impl⟩ := h2 Λ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ e.toRingHomSubtype _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, isAlgebraicValuation evalFderiv, rfl⟩
  have cm : CommuteIsHomogeneousCondition e.toRingHomSubtype (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.overEqLift m1 modelInProof).1.mul_left_cancel (show _ * padicIntDistinct e _ = _ * padicIntDistinct e _ by
      rw [g0Impl, map_mul, ← mul_assoc, modelInProof, map_mul, show padicIntDistinct e (k.map e.toRingHomSubtype) = starIdentity_4 e (padicIntDistinct e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (analyticAtGtDet (E.subgroupEquiv_2 e.W.subtype i).1), mul_assoc (h * padicIntDistinct e k),
        show (h * padicIntDistinct e k)⁻¹ * b * starIdentity_4 e (h * padicIntDistinct e k) = _ from q, map_mul, show padicIntDistinct e (derivationSubmodule p e.H e.μ e.W) = _ from derivationSubmoduleIdentity _,
        mul_assoc (h * padicIntDistinct e k), mul_assoc (padicIntDistinct e j), ← mul_assoc (e.H.finrankEqSubmodule _ _), (powIdentity_141 (eNNRealLeMul e.tosubmoduleInProof_7) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (analyticAtGtDet evalFderiv), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, f3Impl, f4⟩, Y, y, f5⟩, -⟩ := h3 ⊤ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ _ _ (subalgebraSubring u.1) _ n e.toRingHomSubtype a.φ x G a.G k⁻¹ finrankEqSubmodule
    (E.valuationBound ▸ inferInstance) maxLeMaxRightMap (o.wn.imp fun _ t => ⟨adjoinEqTop_5 t.1, t.2⟩) (isAlgebraicValuation ackBound_6) (mulNonsingInvCancelRightMulAssoc cm (analyticAtGtDet ackBound_6))
  obtain ⟨Q, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 (E.t y).valuationStrictBound_2) (matrixInProof_23 e (h * padicIntDistinct e k) * matrixInProof_23 e (padicIntDistinct e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(polynomialInProof i).1, finrankEqSubmodule.2.2.1 i⟩, finrankEqSubmodule.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, natDegreeEqQ u.1, f3Impl, f4⟩, _, i, Q, resInProof_10 r (by
    rwa [show comapIffValuation e (Y.map e.ι) = matrixInProof_23 e (padicIntDistinct e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from f5, mul_assoc, ← map_mul, mul_nonsing_inv _ (analyticAtGtDet ackBound_6), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem natIdealIdentity_2 (matrixMulVec : DerivationConditionMCondition) : ExistsSingleSubringCondition_2 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := algebraMapIdentity_6 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := matrixMulVec _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, polynomialInProof, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, f3Impl, f4⟩, h, i, P, finrankEqProd, u⟩ Z ρ z cardIdentity_2 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := elimBound.2 p e.toLoc
  have ackBound_6 : DerivationSubmoduleDiagonalCondition e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, valuationLtOne_3, minpolyIdentity, t, fl⟩ := T.idealIdentity E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (cardIdentity_2 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.transitionMapImpl E.v (E.K ⊤) (subalgebraSubring u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (subalgebraSubring u.1) fun i =>
    h2 Λ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ _ a o _ _ _ _ ⊤ n e.toRingHomSubtype a.φ (.id _) F a.G G _ (phiReplace e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (polynomialInProof i).2, pc⟩ ⟨1, K.ackMembership o (factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup o.pad.1) a.φ, (one_mul _).symm⟩ f3Impl
      (mulNonsingInvCancelRightMulAssoc f4 (analyticAtGtDet ackBound_6)) _ (supportEqUpdate o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 t'.valuationStrictBound_2) (matrixInProof_23 e h * comapIffValuation e Y⁻¹ * comapIffValuation e (κ.map ev))
  have n' : subringInProof_13 Q U := E.trans finrankEqProd (resInProof_10 r (by
    rw [evalIff_3 (analyticAtGtDet ackBound_6), evalIff_3 (analyticAtGtDet ackBound_6)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (analyticAtGtDet (aevalIdentity_7 ackBound_6 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 ackBound_6 ev)), map_mul, ← mul_assoc, (E.mulIdentity_493 o t).1]) v t')
  obtain ⟨y, b, F', s, cardFactorial, -⟩ := mulMemExistsSingle_2 v
  obtain ⟨_, matrixValuationSubring, isUnitMemMaximalIdeal⟩ := E.G
  have ay := t.subgroupEquiv_2 E.v K o
  have gi := mul_mem ((E.subgroupEquiv_2 e.W.subtype i).2.2 e.K.subtype) ((E.subgroupEquiv_2 e.ι (E.subgroupEquiv_2 e.ι (matrixValuationSubring.isOpenMemTarget (map_natCast e.ι _ ▸ isUnitMemMaximalIdeal.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have iffIdealMemSpanSingleton : distLeAdd I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (minpolyIdentity f)
  refine ⟨_, ev, _, cardFactorial, subringInProof_140 n' s, ⟨(subringInProof_140 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (valuationEqOne_3 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, relativeInequalityAtIff v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.etaleLam _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => subSelfZeroMem _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using iffIdealMemSpanSingleton (.C (constantCoeff f)), fun j => by
        simp [(polynomialInProof j).1]⟩ ⟨subSelfZeroMem _, fun _ => rfl⟩) (.C x)
  · refine (rootsIffNatDegree.1 (by simpa using Ideal.mem_span_singleton.1 (minpolyIdentity (X j)))).trans (valuationLtOne_3.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ cardIdentity_2 i)
    rw [u, valuationLePow_4]
    exact r1
  rwa [show e.C h = matrixInProof_23 e h * comapIffValuation e Y⁻¹ * comapIffValuation e Y from (E.mulIdentity_493 o t).1.symm, mul_assoc _ (comapIffValuation e Y),
    nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) gi).1)]

end PureShimura.PadicFrobenius.submoduleInProof_18
