import P.IntegralShimuraModels.IntegralAffineCharts.IffMat

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.logLeSubmodule
open PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData Subring
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is)
open GradedRingModels.subgroupInProof (injectiveInProof_4 isFractionRingRingEquivOfRingEquivEq smulInvSmulMulIdentityEq mulIdentity_26 fIdentity_3 totalDegreeLeC diagonalIdentity matrixInProof_130 matrixAlgebraMap matrixGam gamEqMonomial gamEqF gEqZero_2 fIdentity_2 subgroupRingAut)
open IntegralLieConnections (Val)
open MBImpl (MatrixZModCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem stepMembershipMem (o : SubgroupMatRangeMatData T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem placeULiftGt (o : SubgroupMatRangeMatData T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem secAdjoinIffEq (o : SubgroupMatRangeMatData T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem qEqP {k : m.κ} (o : SubgroupMatRangeMatData T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, secAdjoinIffEq o _ _, by rw [GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.renameEqAeval]; simp [n]⟩
variable (t : periodPair_4 o m ε W ψ)
include t
theorem subringInProof_273 {c : ℂ} (d : T.matrixInProof_16 j f) (d' : T.matrixInProof_16 j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.subringInProof_10 (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, fMemBot_4 _, f', fMemBot_4 _, d, d', n, u, v⟩
theorem mulIdentity_41 : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.valueNeZero_12 (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem natDegreeNeEval (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := mulIdentity_41 t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (stepMembershipMem o x)).1
  have h := h _ (stepMembershipMem o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.renameEqAeval, ← r]⟩
theorem iffMulDivMulLeftApplySymmApply : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := natDegreeNeEval t x; by simp [h, n]
theorem polynomialIdentity_65 (h : MatrixIffCondition ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.matrixInProof_16 j f) :
    W.subringInProof_10 (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  subringInProof_273 t d (matrixInProof_301 (m.z1Impl _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem subringInProof_387 (h : MatrixIffCondition ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.subringInProof_10 (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.grImpl f
  rw [map_sum, map_sum]
  exact ringHomEqCoeff (stepMembershipMem o x) _ fun j _ => by simpa only [n, one_pow, div_one] using polynomialIdentity_65 t h (n.trans_ne one_ne_zero) (u j)
theorem valueNeZero_100 (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.valueNeZero_12 x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (polynomialIdentityEqResidue_2 (stepMembershipMem o x) ⟨_, u (ε k)⟩)
  rw [rangeIdentity_3 t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (valueNeZero_63 ((iffMapNeZeroIffMulIdentity t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, injectiveInProof_4 w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem subringMat {c : ℂ} (u : W.subringInProof_10 (o.pr (g • x)) a c) : W.subringInProof_10 (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact subringInProof_273 t (matrixInProof_130 dp) (matrixInProof_130 dq) (by rwa [smulInvSmulMulIdentityEq, inv_inv]) (matIdentity_6 t w g) (by rwa [smulInvSmulMulIdentityEq, smulInvSmulMulIdentityEq, inv_inv])
theorem matEqA (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := mvPolynomialEqEval (ψ a)
  have := matIdentity_6 t (matIdentity_6 t w g) g⁻¹
  rw [inv_inv, fIdentity_3, fIdentity_3, ← w] at this
  exact inj ψ (mul_right_cancel₀ (valueNeZero_63 q0) this)
theorem aevalIdentity_3 {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.aevalIdentity_18
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (fIdentity_2 fun x => by
      obtain ⟨c, -, w⟩ := natDegreeNeEval t x
      obtain ⟨b, w'⟩ := h1 x
      rw [adjoinIff] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem prodEqZero : W.SubmoduleParSubalgebraMatrixBindData o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (algebraMapNeZero_6 (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (polynomialIdentityEqResidue_2 (stepMembershipMem o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (valueNeZero_63 (algebraMapNeZero_6 q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(iffMulDivMulLeftApplySymmApply t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, z1Impl t, div_mul_cancel₀ _ (valueNeZero_63 (algebraMapNeZero_6 ((iffMulDivMulLeftApplySymmApply t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.subringInProof_10 y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => mvPolynomialEqEval (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt gEqZero_2 (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, stepMembershipMem o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, depEqConstantCoeff (stepMembershipMem o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, subringInProof_273 t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem idealEqLog (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral AlgebraicNumbersImpl a := isIntegral_trans (A := integralClosure AlgebraicNumbersImpl W.F) a (isIntegralInProof_6 (sBound_2 (S := (integralClosure AlgebraicNumbersImpl W.F).toSubring)
      (powLeAdd_2 fun c _ => isIntegral_algebraMap) fun l => by simp [DetIdentityAlgAlgebraicNumbersToData.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one AlgebraicNumbersImpl a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := coeffEqSupport _ _) (supportedMembership trivial)
  obtain ⟨e, h⟩ := inlEqOne t n
  obtain ⟨j, f, p, -, rfl⟩ := toSubringMatrix (V := ⊤) t h valuationSubringLePow t.is.1.subMembership u
  exact toSubringMembership_6 (V := ⊤) t h f (m.lieEqTop (m.valuationBound_12.1 p).1)
omit t
theorem hasDerivAtGtAeval : submoduleMatrix_10 := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, idealEqLog t, prodEqZero t⟩
  · obtain ⟨x, rfl⟩ := placeULiftGt o k
    refine ⟨fun c => subringInProof_273 t (matrixAlgebraMap c) singleEqDiagonal_2 (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (polynomialIdentityEqResidue_2 k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (subringInProof_273 t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ valueNeZero_63 (algebraMapNeZero_6 p0)))])
      (div_mul_cancel₀ _ p0)).zModIff
  · obtain ⟨x, rfl⟩ := placeULiftGt o k
    obtain ⟨g, rfl⟩ := matIdentity_7 o h
    rw [← o.eqv]
    exact ⟨fun u => matEqA t g a ▸ subringMat t ((inv_smul_smul g x).symm ▸ u), subringMat t⟩
  · obtain ⟨g, rfl⟩ := matIdentity_7 o h
    have q : ∀ {e}, MatrixIffCondition ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (matrixInProof_130 (m.z1Impl _)), z1Impl t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := inlEqOne t n
      exact q h ▸ toSubringMembership_5 (V := ⊤) t h (m.isIntegralInProof_2 _)
    obtain ⟨c, r⟩ := mulIdentity_41 t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := inlEqOne t ((iffMapNeZeroIffMulIdentity t).2 (algebraMapNeZero_6 n'))
    have a := polynomialIdentity_65 t h' n' (matrixInProof_130 (g := g⁻¹) (m.z1Impl (ε.symm l)))
    have b := polynomialIdentity_65 t h' n' (m.z1Impl (ε.symm l))
    have r' := (r _ (memPtsSubMembershipMem h k)).2 l
    rw [v, GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.renameEqAeval, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', smulInvSmulMulIdentityEq, inv_inv, r', div_div] at a
    rw [injRangeIdentityEq t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := matIdentity_7 o h
    obtain ⟨g', rfl⟩ := matIdentity_7 o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (valueNeZero_63 T.hNeInProof_2.1) ?_)⟩
    · rw [← map_mul, zzImpl t, t.pi, z1Impl t, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, mul_inv_rev, mulIdentity_26]; rfl
    · obtain ⟨c, u, w⟩ := maxIdentitySubgroup t.is.1.subMembership k
      rw [← w, ← map_mul, t.subringInProof_18, t.subringInProof_18, mul_inv_rev, mulIdentity_26, m.fMembership_2 _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := mvPolynomialEqEval (ψ a)
    obtain ⟨A, v, r⟩ := m.intCard ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, subringBound_3 (dvd_mul_left _ _) (subringIffSubMembership.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := matIdentity_7 o (subMembershipAddIff k)
    have := matIdentity_6 t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (valueNeZero_63 q0) this)
  · obtain ⟨x, rfl⟩ := placeULiftGt o k
    rw [← iffMulDivMulLeftApplySymmApply t]
    refine ⟨fun n => ⟨(iffMapNeZeroIffMulIdentity t).2 (algebraMapNeZero_6 n), fun a u => ?_⟩, fun n => valueNeZero_100 t n.1 fun l => n.2 (sBound_4 (leSupRightSubsetClosureMem l))⟩
    obtain ⟨e, h⟩ := inlEqOne t ((iffMapNeZeroIffMulIdentity t).2 (algebraMapNeZero_6 n))
    obtain ⟨j, f, -, q, rfl⟩ := isIntegralEqA (V := ⊤) t h u
    exact (polynomialIdentity_65 t h n q).zModIff
  · obtain ⟨e, h⟩ := inlEqOne t n
    obtain ⟨A, L⟩ := existsSubMembershipMat o M
    have l := subringSubMembership t.is.1 v L
    let p : subgroupRingAut A →+* ℂ := η.comp (e.restrict _ _ fun f r => toSubringValuationBound (V := ⊤) t h v L f (GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.fMemTop_3 r))
    let y : m.κ → subgroupRingAut A := fun k => ⟨_, fun g r => m.fMembership_2 k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.ackMembership (m.z1Impl _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.polynomialEqEval (subgroupRingAut A).val ⟨p, fun b => c _ b (algebraMapIdentity_203 t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((aevalIdentity_3 t k i (subgroupRingAut A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (injRangeIdentityEq t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := toSubringMatrix (V := ⊤) t h v L w
    exact (r ⟨f, (m.valuationBound_12.1 q).1⟩ : η _ = T.ev x f).symm ▸ subringInProof_387 t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := inlEqOne t n
    obtain ⟨A, L⟩ := existsSubMembershipMat o M
    have l := subringSubMembership t.is.1 v L
    have b := toSubringValuationBound (V := ⊤) t h v L
    have q : ∀ {y}, W.Pt y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := placeULiftGt o p.zModIff
      obtain ⟨x', r, w⟩ := qEqP o (valueNeZero_100 t n fun k => p.le (injRangeIdentityEq t h k ▸ b _ (m.topBound l.le (m.lamMembership _ _))))
      exact ⟨x', r, fun f u => (r ▸ subringInProof_387 t h w f).toPIdentity (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.fMemTop_3 k)).trans (r f (GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.fMemTop_3 k)).symm
    obtain ⟨γ, w, c⟩ := (subMembershipMat L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, arithmeticActionMulIdentity]⟩
  · obtain ⟨x, rfl⟩ := placeULiftGt o k
    obtain ⟨g, r, w⟩ := maxIdentitySubgroup t.is.1.subMembership h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, arithmeticActionMulIdentity, u])
    rw [m.free g r x c q, map_one, ← matrixEqOne_5] at w
    exact Units.ext (injectiveInProof_5 w).symm

end PureShimura.IntegralAffineCharts.logLeSubmodule
