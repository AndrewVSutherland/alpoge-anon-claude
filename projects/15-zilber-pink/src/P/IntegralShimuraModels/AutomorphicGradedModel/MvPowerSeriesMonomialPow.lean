import P.IntegralShimuraModels.AutomorphicGradedModel.LinearIndepOnIffRingEquivOfRingEquiv

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AutomorphicModel.W.S2Impl
open Polynomial Set Function PureShimura.SubmoduleEqvCondition PureShimura.GradedRingModels
variable {a : MvPolynomialTotalDegreeCondition_5} {k j : ℕ} {h : a.H} {γ : a.G} {S : S2Impl a k} {x : S.F} {P : S.R} {κ : Type} {Z : κ → a.H} {V : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {e : ℕ} {χ : Finset (κ →₀ ℕ)}

theorem algebraicNumbersEqP (u : S.MapMulMapPCondition (k * j) x h) (f : a.j γ ^ (k * j) * a.π γ h = h) (e : P.1 = monomial j x) : S.algebraicNumbers_3 γ P = P :=
  Subtype.ext ((S.algebraicNumbersEqMonomial γ e).trans (by rw [((u.idealInProof γ).eq u).1 f, e]))
theorem subringCoeff {A : Subgroup a.G} (f : ∀ γ ∈ A, S.algebraicNumbers_3 γ P = P) (i : ℕ) : a.subringInProof_4 A (k * i) ((S.r P).coeff i) := fun γ m =>
  (((coeffInProof_20 P i).idealInProof γ).eq (coeffInProof_20 P i)).2 (by
    rw [pow_mul, ← coeffIdentity_132]; exact congrArg (fun Q : S.R => Q.1.coeff i) (f γ m))
theorem mulZeroMapDivEq {u : S.F} (h : ∀ i, π (V i) * u = V i) (i l : κ) : π (V i / V l) = V i / V l := by
  by_cases z : u = 0
  · simp [show V l = 0 by rw [← h l, z, mul_zero]]
  rw [map_div₀, ← mul_div_mul_right _ _ z, h, h]
theorem MapMulMapPCondition.evalLePow {w : ℕ} {y : S.F} {g : a.H} (u : S.MapMulMapPCondition w x h) (v : S.MapMulMapPCondition w y g) (n : g ≠ 0) : S.ψ (x / y) * S.ι g = S.ι h := by
  rw [u, v, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (mt v.z.2 n)]
variable (S) in
def subringInProof_54 (y : a.Y) : Subring S.M where
  carrier := {m | ∃ j b g f, S.MapMulMapPCondition (k * j) b g ∧ a.ev y g ≠ 0 ∧ m * S.ι g = S.ι f}
  mul_mem' := by
    rintro _ _ ⟨_, _, _, f, u, n, p⟩ ⟨_, _, _, f', v, n', q⟩
    exact ⟨_, _, _, f * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by rw [map_mul, map_mul, ← p, ← q]; ring⟩
  add_mem' := by
    rintro _ _ ⟨_, _, g, f, u, n, p⟩ ⟨_, _, g', f', v, n', q⟩
    exact ⟨_, _, _, f * g' + g * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by simp only [map_mul, map_add, ← p, ← q]; ring⟩
  one_mem' := ⟨0, 1, 1, 1, by simp [MapMulMapPCondition], by simp, one_mul _⟩
  zero_mem' := ⟨0, 1, 1, 0, by simp [MapMulMapPCondition], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨_, _, _, f, u, n, p⟩
    exact ⟨_, _, _, -f, u, n, by rw [neg_mul, p, map_neg]⟩
theorem subringIdentityMemSubring {y : a.Y} {t : Fin a.n → S.M} (h : ∀ b, t b ∈ S.subringInProof_54 y) : S.subringIdentity t ∈ S.subringInProof_54 y := by
  rw [mvPolynomialInProof_2.subringIdentity, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
  obtain ⟨_, _, g, f, u, n, p⟩ := h b
  refine ⟨_, _, _, a.d (σ b) f * g - f * a.d (σ b) g, mul_add k _ _ ▸ u.mul u, by simp [n], ?_⟩
  simp only [map_mul, map_sub, ← (S.aevalEqPolynomial _).2, ← p, (S.aevalEqPolynomial _).1.2, Matrix.of_apply, RingHom.id_apply]
  ring
variable (S) in
def idealMvPowerSeries (y : a.Y) : Subalgebra AlgebraicNumbersImpl S.F :=
  { (S.subringInProof_54 y).comap S.ψ with algebraMap_mem' := fun c => ⟨0, 1, 1, _, by simp [MapMulMapPCondition], by simp, by simpa [MapMulMapPCondition] using (S.algebraMapAlgebraicNumbers_3 c).symm⟩ }
theorem detLog {N : Type} [CommRing N] [Algebra AlgebraicNumbersImpl N] (y : S.X) (τ : S.R →ₐ[AlgebraicNumbersImpl] N) (u : ∀ g, ev y g ≠ 0 → IsUnit (τ g)) :
    (∀ c : S.idealMvPowerSeries y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1) ∧
      ∃ θ : S.idealMvPowerSeries y.2 →ₐ[AlgebraicNumbersImpl] N, ∀ c (f g : S.R), C c.1 * g.1 = f.1 → θ c * τ g = τ f := by
  have q : ∀ c : S.idealMvPowerSeries y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1 := fun ⟨c, j, b, g, f, v, n, p⟩ =>
    ⟨MapMulMapPCondition.optionEquivLeftEqZero (j := j) (x := c * b) (h := f) (by rw [MapMulMapPCondition, ← p, v, map_mul, mul_assoc]), v.optionEquivLeftEqZero, (powIdentity_136 v rfl y).trans_ne
      (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero)), C_mul_monomial⟩
  obtain ⟨θ, t⟩ := mulIdentity_221 (i := S.R.val.toRingHom) Subtype.val_injective (C.comp (S.idealMvPowerSeries y.2).val.toRingHom) τ.toRingHom
    fun c => (q c).imp fun f => .imp fun g w => ⟨u g w.1, w.2⟩
  exact ⟨q, ⟨θ, fun c => by simpa using t (algebraMap AlgebraicNumbersImpl _ c) (algebraMap AlgebraicNumbersImpl _ c) 1 (mul_one _)⟩, t⟩
theorem powGtSucc (r : ∀ i, S.MapMulMapPCondition (k * 1) (V i) (Z i)) {I : Fin (a.n + 1) → κ} (n : Z (I 0) ≠ 0) : S.MapMulMapPCondition (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.vandermondeGtDet (fun b => V (I b.succ) / V (I 0)) ^ k) (a.pderivDivisibility (Z ∘ I) ^ k) := by
  rw [MapMulMapPCondition, map_pow, S.pderivDivisibilityEqSubring (f := Z ∘ I) n fun i => (r (I i)).evalLePow (r _) n, S.subringIdentityEqMul_2, comp_apply, r, map_mul, map_pow, map_pow]
  ring
theorem aevalIdentity_6 (r : ∀ i, S.MapMulMapPCondition (k * 1) (V i) (Z i)) (y : S.X) {I : Fin (a.n + 1) → κ} (n : a.ev y.2 (Z (I 0)) ≠ 0)
    (n' : a.ev y.2 (a.pderivDivisibility (Z ∘ I)) ≠ 0) : ∃! τ : S.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin a.n) ℂ,
      (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧ τ (r (I 0)).optionEquivLeftEqZero = .C (ev y (r (I 0)).optionEquivLeftEqZero) ∧
        ∀ b, τ (r (I b.succ)).optionEquivLeftEqZero = .C (ev y (r (I b.succ)).optionEquivLeftEqZero) + .X b := by
  have z0 : Z (I 0) ≠ 0 := fun z => n (by rw [z, map_zero])
  have v0 := mt (r _).z.2 z0
  have w := S.pderivDivisibilityEqSubring (f := Z ∘ I) z0 fun i => (r (I i)).evalLePow (r _) z0
  have o := right_ne_zero_of_mul (w.symm.trans_ne (S.evalIffFilter fun z => n' (by rw [z, map_zero])))
  obtain ⟨D, co⟩ := S.coordImpl S.cof o
  have m : ∀ {j x h}, S.MapMulMapPCondition (k * j) x h → x / V (I 0) ^ j ∈ S.idealMvPowerSeries y.2 := fun {j} _ _ u =>
    have := (mul_one k ▸ r (I 0) :).pow j
    ⟨j, _, _, _, this, by simp [n], u.evalLePow this (pow_ne_zero _ z0)⟩
  have h1 := fun b : Fin a.n => (pow_one (V (I 0)) ▸ m (r (I b.succ)) :)
  have s0 := (powIdentity_136 (P := (r (I 0)).optionEquivLeftEqZero) (r _) rfl y).trans_ne (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero))
  have e1 : ∀ b : Fin a.n, C (V (I b.succ) / V (I 0)) * (r (I 0)).optionEquivLeftEqZero.1 = (r (I b.succ)).optionEquivLeftEqZero.1 := fun b =>
    C_mul_monomial.trans (congrArg _ (div_mul_cancel₀ _ v0))
  have e2 : ∀ {j x h} (u : S.MapMulMapPCondition (k * j) x h), C (x / V (I 0) ^ j) * ((r (I 0)).optionEquivLeftEqZero ^ j).1 = u.optionEquivLeftEqZero.1 := fun u => by
    simp [MapMulMapPCondition.optionEquivLeftEqZero, monomial_pow, C_mul_monomial, v0]
  obtain ⟨q, ε, hε⟩ := detLog y (ev y) fun _ => Ne.isUnit
  obtain ⟨θ, ⟨t0, t1, t2⟩, un⟩ := co.algebraMapEqAdd_4 (S.idealMvPowerSeries y.2) h1 (fun b c u => by
    have := co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.aevalEqPolynomial p).1.1], by simp [(S.aevalEqPolynomial p).1.2]⟩) S.ψ.injective
      (update (fun b => V (I b.succ) / V (I 0)) b c)
    rw [show (Matrix.of fun p l => D p (update (fun b => V (I b.succ) / V (I 0)) b c l)) =
      (1 : Matrix _ _ _).updateCol b fun p => D p c from Matrix.ext fun p l => by
        simp only [Matrix.of_apply, update_apply, Matrix.updateCol_apply, apply_ite (D p), co.dt, Matrix.one_apply, eq_comm],
      ← Matrix.cramer_apply, Matrix.cramer_one] at this
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 S.isUnitIffEval.1
    refine (congrArg (· ∈ S.subringInProof_54 y.2) ((inv_mul_eq_iff_eq_mul₀ o).2 this)).mp (mul_mem ⟨_, _, _, Z (I 0) ^ (a.n + 1) *
      a.pderivDivisibility (Z ∘ I) ^ l, powGtSucc r z0, by simp [n'], ?_⟩ (subringIdentityMemSubring fun i => ?_))
    · rw [inv_mul_eq_iff_eq_mul₀ o, congrArg (a.pderivDivisibility (Z ∘ I) ^ ·) hl, pow_succ', map_mul, w, map_mul, map_pow _ (Z _), comp_apply]
      ring
    · rw [update_apply]
      split_ifs
      exacts [u, h1 i]) ε (inv_ne_zero s0)
  have key : ∀ τ : S.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin a.n) ℂ, (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧
      τ (r (I 0)).optionEquivLeftEqZero = .C (ev y (r (I 0)).optionEquivLeftEqZero) ∧ (∀ b, τ (r (I b.succ)).optionEquivLeftEqZero = .C (ev y (r (I b.succ)).optionEquivLeftEqZero) + .X b) →
      ∀ {j x h} (u : S.MapMulMapPCondition (k * j) x h), τ u.optionEquivLeftEqZero = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).optionEquivLeftEqZero) ^ j := fun τ ⟨p1, p2, p3Impl⟩ _ _ _ u => by
    obtain ⟨-, θ', t⟩ := detLog y τ fun g n => MvPowerSeries.isUnit_iff_constantCoeff.2 ((p1 g).trans_ne n).isUnit
    rw [← t ⟨_, m u⟩ _ _ (e2 u), map_pow, p2, ← un θ'.toRingHom ⟨fun c => (θ'.commutes c).trans
      (show algebraMap ℂ _ c.1 = _ from MvPowerSeries.algebraMap_apply), fun c => (q c).elim fun f ⟨g, n, e⟩ => mul_right_cancel₀ n (by
      rw [hε c f g e, ← p1, ← p1, ← map_mul, ← t c f g e]; rfl), fun b => (s0.isUnit.map MvPowerSeries.C).mul_right_cancel (by
      rw [add_mul, mul_right_comm, ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul, ← p3Impl,
        ← p2, ← t ⟨_, h1 b⟩ _ _ (e1 b)]; rfl)⟩]
    rfl
  refine existsUnique_of_exists_of_unique ?_ fun τ τ' u v => AlgHom.ext fun f => by
    rw [pEqRange f, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (key τ u _).trans (key τ' v _).symm
  have subringInProof_24 := map_injective (S.idealMvPowerSeries y.2).val.toRingHom Subtype.val_injective
  obtain ⟨μ, hμ⟩ := cardEqAlgebraMap (α := mapRingHom (S.idealMvPowerSeries y.2).val.toRingHom) subringInProof_24 ((aevalEqPolynomial_2 (.id _) (V (I 0))⁻¹).comp S.R.val.toRingHom) fun P =>
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, m (coeffInProof_20 P i)⟩, ((coeffIdentity_132 _ _ _ _).trans (by rw [inv_pow, ← div_eq_mul_inv]; rfl)).symm⟩
  obtain ⟨τ, p⟩ : ∃ τ : S.R →+* MvPowerSeries (Fin a.n) ℂ, ∀ {j x h} (u : S.MapMulMapPCondition (k * j) x h),
      τ u.optionEquivLeftEqZero = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).optionEquivLeftEqZero) ^ j :=
    ⟨(eval₂RingHom θ (.C (ev y (r (I 0)).optionEquivLeftEqZero))).comp μ, fun {j} _ _ u => (congrArg (eval₂ _ _) (show μ u.optionEquivLeftEqZero =
      monomial j ⟨_, m u⟩ from subringInProof_24 ((hμ _).trans ((monomialIdentity_8 _ _ _ _).trans (by simp [div_eq_mul_inv]))))).trans
        (eval₂_monomial _ _)⟩
  refine ⟨⟨τ, fun c => (p (S.algebraMapAlgebraicNumbers_3 c)).trans ?_⟩, fun f => ?_, (p _).trans ?_, fun b => (p _).trans ?_⟩
  · rw [pow_zero (MvPowerSeries.C _), mul_one]
    exact (congrArg θ (Subtype.ext (by simp))).trans ((t0 c).trans (MvPowerSeries.algebraMap_apply (R := ℂ)).symm)
  · rw [pEqRange f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (p _)).trans (by simp [t1, ← hε ⟨_, m (coeffInProof_20 f i)⟩ _ _ (e2 _)])
  · rw [show (⟨_, m (r (I 0))⟩ : S.idealMvPowerSeries y.2) = 1 from Subtype.ext (by simp [v0]), map_one, one_mul, pow_one]
  · rw [show (⟨_, m (r (I b.succ))⟩ : S.idealMvPowerSeries y.2) = ⟨_, h1 b⟩ from Subtype.ext (by simp), t2, pow_one, add_mul, mul_right_comm,
      ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul]

variable [Fintype κ]
theorem mvPolynomialEqMonomial_6 (r : ∀ i, S.MapMulMapPCondition (k * 1) (V i) (Z i)) {Q : MvPolynomial κ AlgebraicNumbersImpl} (q : Q.IsHomogeneous j) :
    (MvPolynomial.aeval (fun i => (r i).optionEquivLeftEqZero) Q).1 = monomial j (MvPolynomial.aeval V Q) := by
  rw [← C_mul_X_pow_eq_monomial, show C (MvPolynomial.aeval V Q) = _ from MvPolynomial.comp_aeval_apply V CAlgHom Q, ← aevalIdentity_61 q]
  exact (MvPolynomial.comp_aeval_apply _ S.R.val Q).trans (congrArg (MvPolynomial.aeval · Q)
    (funext fun i => C_mul_X_eq_monomial.symm))
theorem mvPolynomialIdentity_513 (r : ∀ i, S.MapMulMapPCondition (k * 1) (V i) (Z i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j)
    (u : S.MapMulMapPCondition (k * j) x (MvPolynomial.aeval Z Q)) (Λ : ℂ →ₗ[AlgebraicNumbersImpl] AlgebraicNumbersImpl) : MvPolynomial.aeval V (prodGt Λ Q) = Λ 1 • x := by
  obtain ⟨L, l⟩ := S.inlGtInr Λ
  rw [MapMulMapPCondition, aevalIdentity_359 r q, mul_one, mul_left_inj' (pow_ne_zero _ S.hSubringIdentityDistinct.1)] at u
  rw [← l.aevalEqSupport, u, ← l, map_one, one_mul]
variable (Γ Z V e χ) in
structure M1Impl : Prop where
  re : ∀ i, S.MapMulMapPCondition (k * 1) (V i) (Z i)
  op : Γ ∈ a.Op ∧ ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  isHomogeneousIdentity : ∀ i, a.subringInProof_4 Γ (k * 1) (Z i)
  full : ∀ j f, a.subringInProof_4 Γ (k * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ f = MvPolynomial.aeval Z P
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  psImpl : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.subringInProof_4 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  wz : ∀ y, ∃ I, a.ev y (Z (I 0)) ≠ 0 ∧ a.ev y (a.pderivDivisibility (Z ∘ I)) ≠ 0
  hDegreeEqE : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  p1 : ∀ y, ∃ c ∈ χ, ∀ i ∈ c.support, a.ev y (Z i) ≠ 0
  p2 : ∀ w : κ → ℂ, (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) → (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j →
    MvPolynomial.aeval Z P = 0 → MvPolynomial.aeval w P = 0) → ∃ y : S.X, ∀ i, w i = a.ev y.2 (Z i) * y.1.1 ^ 1
namespace M1Impl
variable (m : M1Impl Z V Γ e χ)
include m
theorem aevalEqU (g : γ ∈ Γ) (i : κ) : S.algebraicNumbers_3 γ (m.re i).optionEquivLeftEqZero = (m.re i).optionEquivLeftEqZero := algebraicNumbersEqP (m.re i) (m.isHomogeneousIdentity i γ g) rfl
theorem algebraicNumbersIffAdjoin (f : S.R) : (∀ γ ∈ Γ, S.algebraicNumbers_3 γ f = f) ↔ f ∈ Algebra.adjoin AlgebraicNumbersImpl (range fun i => (m.re i).optionEquivLeftEqZero) := by
  refine ⟨fun u => ?_, fun u γ g => Algebra.adjoin_le (S := AlgHom.equalizer (S.algebraicNumbers_3 γ).toAlgHom (.id _ _))
    (range_subset_iff.2 (m.aevalEqU g)) u⟩
  obtain ⟨Λ, l⟩ := (Algebra.linearMap AlgebraicNumbersImpl ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap AlgebraicNumbersImpl ℂ).injective)
  rw [pEqRange f]
  refine sum_mem fun i _ => (m.full i _ (subringCoeff u i)).elim fun Q q => adjoinIffMvPolynomial.2 ⟨prodGt Λ Q, Subtype.ext ?_⟩
  rw [mvPolynomialEqMonomial_6 m.re (prodGtIsHomogeneous Λ q.1), mvPolynomialIdentity_513 m.re q.1 (q.2 ▸ coeffInProof_20 f i), show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul]
  rfl
theorem totalDegreeEqAeval_2 {A : Subgroup a.G} (o : A ∈ a.Op) (l : A ≤ Γ) (y y' : S.X) (u : ∀ f, (∀ γ ∈ A, S.algebraicNumbers_3 γ f = f) → ev y' f = ev y f) :
    ∃ g ∈ A, y' = g • y := by
  obtain ⟨g, b, p⟩ : ∃ g ∈ A, y'.2 = g • y.2 := by_contra fun n => by
    obtain ⟨i, f, f1, f2, f3Impl⟩ := m.psImpl A l _ _ fun g b p => n ⟨g, b, p⟩
    obtain ⟨_, c, x, h, q, w⟩ := S.finrankBound_21 o (mul_comm i k ▸ subringGtPow f1 k)
    have : ∀ y : S.X, a.ev y.2 f ^ k * y.1.1 ^ i = ∑ l, c l * ev y (q l).1.optionEquivLeftEqZero := fun y => by
      simp only [← map_pow, w, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc, fun l => powIdentity_136 (q l).1
        (P := (q l).1.optionEquivLeftEqZero) rfl y]
    refine mul_ne_zero (pow_ne_zero k f2) (pow_ne_zero i y'.1.ne_zero) ?_
    rw [this, Finset.sum_congr rfl fun l _ => congrArg _ (u _ fun γ g => Subtype.ext ((S.algebraicNumbersEqMonomial γ rfl).trans
      (congrArg _ ((q l).2 γ g)))), ← this, f3Impl, zero_pow S.isUnitIffEval.1.ne', zero_mul]
  obtain ⟨I, n, -⟩ := m.wz y'.2
  have := (u _ fun γ g => m.aevalEqU (l g) (I 0)).trans (S.algebraicNumbersIdentity g _ y).symm
  rw [m.aevalEqU (l b), powIdentity_136 (m.re _) rfl, powIdentity_136 (m.re _) rfl, pow_one, pow_one] at this
  exact ⟨g, b, Prod.ext (Units.ext (mul_left_cancel₀ n (this.trans (congrArg (a.ev · _ * _) p.symm)))) p⟩
theorem pts (w : κ → ℂ) : (∃ y, w = fun i => ev y (m.re i).optionEquivLeftEqZero) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ AlgebraicNumbersImpl, MvPolynomial.aeval (fun i => (m.re i).optionEquivLeftEqZero) P = 0 → MvPolynomial.aeval w P = 0 := by
  refine ⟨?_, fun ⟨c, u⟩ => (m.p2 w c fun j P p z => by_contra fun n => (aevalNeZero_16 n).elim fun Λ t => t (u _ (Subtype.ext ?_))).imp
    fun y t => funext fun i => (t i).trans (powIdentity_136 (m.re i) rfl y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(m.p1 y.2).imp fun c u => ⟨u.1, fun i v => (powIdentity_136 (m.re i) rfl y).trans_ne (mul_ne_zero (u.2 i v)
      (pow_ne_zero _ y.1.ne_zero))⟩, fun P p => (MvPolynomial.comp_aeval_apply _ (ev y) P).symm.trans (by rw [p, map_zero])⟩
  · rw [mvPolynomialEqMonomial_6 m.re (prodGtIsHomogeneous Λ p), mvPolynomialIdentity_513 m.re p (x := 0) (by simp [MapMulMapPCondition, z]), smul_zero, map_zero]
    rfl
theorem powGtSucc_2 (I : Fin (a.n + 1) → κ) : ∃ h, S.MapMulMapPCondition (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.vandermondeGtDet (fun b => V (I b.succ) / V (I 0)) ^ k) h := by
  by_cases z : Z (I 0) = 0
  exacts [⟨0, by simp [MapMulMapPCondition, (m.re _).z.1 z, S.isUnitIffEval.1.ne']⟩, ⟨_, powGtSucc m.re z⟩]
theorem algebraicNumbersIdentity_12 (I : Fin (a.n + 1) → κ) (g : γ ∈ Γ) : S.algebraicNumbers_3 γ (m.powGtSucc_2 I).choose_spec.optionEquivLeftEqZero = (m.powGtSucc_2 I).choose_spec.optionEquivLeftEqZero := by
  have u := fun i => (((m.re i).idealInProof γ).eq (m.re i)).1 (m.isHomogeneousIdentity i γ g)
  have := S.ringHomMapDetEq (S.π γ) fun b => V (I b.succ) / V (I 0)
  simp only [mulZeroMapDivEq u] at this
  refine Subtype.ext ((S.algebraicNumbersEqMonomial γ rfl).trans (congrArg _ (Eq.trans ?_ (congrArg₂ (· ^ _ * · ^ k) (u (I 0)) this.symm))))
  simp only [map_mul, map_pow]
  ring
def minpolyIdentity : S.T.AlgebraicNumbersMatrixIntermediate where
  κ := κ
  z i := (m.re i).optionEquivLeftEqZero
  z1Impl i := ringHomEqSupport.2 ⟨_, _, m.re i, rfl⟩
  Γ := Γ
  op := m.op
  full := m.algebraicNumbersIffAdjoin
  free g b x _ h := m.free g b x.2 (congrArg Prod.snd h)
  sep _ := m.totalDegreeEqAeval_2
  e := e
  χ := χ
  hDegreeEqE := m.hDegreeEqE
  pts := m.pts
  J I := (m.powGtSucc_2 I).choose_spec.optionEquivLeftEqZero
  jac I t h := by
    obtain rfl : t = fun b => V (I b.succ) / V (I 0) := funext fun b => (S.e.comp C).injective ((h b).trans (S.monomialIdentity_37 1 _ _))
    refine Eq.trans ?_ (congrArg (S.e (monomial 1 (V (I 0))) ^ (k * (a.n + 1)) * ·) (S.integralIdentity _).symm)
    simp only [← map_pow, ← map_mul, monomial_pow, monomial_mul_monomial, one_mul]
    rfl
  matrixMorGt I _ := m.algebraicNumbersIdentity_12 I
  imm y := (m.wz y.2).imp fun I n => ⟨(map_mul (ev y) _ _).trans_ne (mul_ne_zero ((powIdentity_136 (m.re _) rfl y).trans_ne
    (mul_ne_zero n.1 (pow_ne_zero _ y.1.ne_zero))) ((powIdentity_136 (powGtSucc m.re fun z => n.1 (by rw [z, map_zero])) rfl y).trans_ne
    (mul_ne_zero (by simp [n.2]) (pow_ne_zero _ y.1.ne_zero)))), aevalIdentity_6 m.re y n.1 n.2⟩
theorem minpolyIdentityEqE : m.minpolyIdentity.e = e := rfl
end M1Impl

end PureShimura.AutomorphicModel.W.S2Impl
