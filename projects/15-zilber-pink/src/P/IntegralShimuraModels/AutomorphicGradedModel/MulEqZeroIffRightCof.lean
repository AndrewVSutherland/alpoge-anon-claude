import P.IntegralShimuraModels.AutomorphicGradedModel.DomSubgroup
import P.IntegralShimuraModels.AutomorphicGradedModel.CenterInvariant

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AutomorphicModel.W
open MvPolynomial Set Function Matrix PureShimura.SubmoduleEqvCondition PureShimura.GradedRingModels
variable {a : MvPolynomialTotalDegreeCondition_5} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed AlgebraicNumbersImpl := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem evalIffAeval_2 (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem isUnitEqResidue (a : MvPolynomialTotalDegreeCondition_5) : Nonempty a.Y := by_contra fun n => one_ne_zero (evalIffAeval_2 (f := 1) fun y => (n ⟨y⟩).elim)
theorem subringGtMul (u : a.subringInProof_4 A w f) (v : a.subringInProof_4 A w' g) : a.subringInProof_4 A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem subringGtPow (u : a.subringInProof_4 A w f) (n : ℕ) : a.subringInProof_4 A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem subringInProof_174 (u : a.subringInProof_4 A w f) (l : B ≤ A) : a.subringInProof_4 B w f := fun γ m => u γ (l m)
theorem subringAeval_2 [Finite κ] (u : ∀ i, a.subringInProof_4 A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.subringInProof_4 A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← aevalIdentity_61 p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem subringInProof_226 (b : a.BsImpl A w θ) (i : κ) : a.subringInProof_4 A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def intermediateFieldInProof_8 (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.subringInProof_4 A w g ∧ g ≠ 0) ∧ a.subringInProof_4 A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ AlgebraicNumbersImpl
theorem intermediateFieldInProof_8.mul (u : intermediateFieldInProof_8 A w f g) (v : intermediateFieldInProof_8 B w' f' g') : intermediateFieldInProof_8 (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, subringGtMul (subringInProof_174 u.1.2.1 inf_le_left) (subringInProof_174 v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    subringGtMul (subringInProof_174 u.2.1 inf_le_left) (subringInProof_174 v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem intermediateFieldInProof_66 (u : A ∈ a.Op ∧ a.subringInProof_4 A w g ∧ g ≠ 0) : intermediateFieldInProof_8 A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem intermediateFieldInProof_8.add (u : intermediateFieldInProof_8 A w f g) (v : intermediateFieldInProof_8 A w f' g) : intermediateFieldInProof_8 A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure mvPolynomialInProof_2 (a : MvPolynomialTotalDegreeCondition_5) where
  M : Type
  [ptsImage : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [ofRealIdentity_2 : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [submoduleZMod_2 : Field F]
  [relIntermediateField : Algebra AlgebraicNumbersImpl F]
  [elimInProof_8 : Algebra F M]
  [t2 : IsScalarTower AlgebraicNumbersImpl F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, intermediateFieldInProof_8 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  aevalEqPolynomial : ∀ p, PolynomialIdentityCondition (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  hAlgebraMapIdentity_4 : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] mvPolynomialInProof_2.ptsImage mvPolynomialInProof_2.aH mvPolynomialInProof_2.fr mvPolynomialInProof_2.ofRealIdentity_2 mvPolynomialInProof_2.t1 mvPolynomialInProof_2.submoduleZMod_2 mvPolynomialInProof_2.relIntermediateField mvPolynomialInProof_2.elimInProof_8 mvPolynomialInProof_2.t2
theorem existsDerivationMvPolynomial (o : A ∈ a.Op) : Nonempty (mvPolynomialInProof_2 a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => PolynomialIdentityCondition.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => existsSubringIsIntegralElem n (ψ p) fun f => (e p f).1
  let F : Subalgebra AlgebraicNumbersImpl M :=
    { carrier := {x | ∃ A w f g, intermediateFieldInProof_8 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (intermediateFieldInProof_66 v.1)).add ((intermediateFieldInProof_66 u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace mvPolynomialInProof_2
variable (S : mvPolynomialInProof_2 a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem evalIffFilter (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.subringInProof_4 A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, intermediateFieldInProof_8 A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((intermediateFieldInProof_66 u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (intermediateFieldInProof_66 u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (intermediateFieldInProof_66 v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem algebraMapIdentity_81 (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem algebraMapIdentity_157 (c : AlgebraicNumbersImpl) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom AlgebraicNumbersImpl S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem inlGtInr (Λ : ℂ →ₗ[AlgebraicNumbersImpl] AlgebraicNumbersImpl) : ∃ L : S.M →ₗ[S.F] S.F, diagonalFMembership Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.algebraMapIdentity_81, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v hvImpl using fun i (b : i ∈ s) => show ∃ v : AlgebraicNumbersImpl, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, hvImpl i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.evalIffFilter u.2.2)).1 ?_)
  simp only [map_sum, algebraMapIdentity_157, ← r, this, map_zero, zero_mul]) Λ
theorem aevalIdentity_592 (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem mvPolynomialEqZero (c : a.AtTopCondition_4 k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent AlgebraicNumbersImpl x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := aevalNeZero_16 (k := AlgebraicNumbersImpl) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.inlGtInr Λ
  refine aevalNeZero (prodGtIsHomogeneous Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.aevalEqSupport, (mul_eq_zero_iff_right (pow_ne_zero j (S.evalIffFilter u.2.2))).1 ((aevalIdentity_61 p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.aevalIdentity_592 _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def subringIdentity (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem coordImpl (c : a.AtTopCondition_4 k) {t : Fin a.n → S.F} (h : S.subringIdentity (fun b => S.ψ (t b)) ≠ 0) : ∃ D, LstSubgroupCondition AlgebraicNumbersImpl t D := by
  have i : AlgebraicIndependent AlgebraicNumbersImpl t := .of_comp (IsScalarTower.toAlgHom AlgebraicNumbersImpl S.F S.M) (algebraicIndependentElim_2
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.aevalEqPolynomial _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.aevalEqPolynomial _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.aevalEqPolynomial p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => PolynomialIdentityCondition.hom (i := (aeval (R := AlgebraicNumbersImpl) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => existsSubringIsIntegralElem (i := (aeval (R := AlgebraicNumbersImpl) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.mvPolynomialEqZero c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem subringIdentityIdentity_98 (γ : a.G) (t : Fin a.n → S.M) : S.subringIdentity (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.subringIdentity t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [subringIdentity, subringIdentity, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (PolynomialIdentityCondition.vanishingIdealIff (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.aevalEqPolynomial _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.aevalEqPolynomial _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.hAlgebraMapIdentity_4, (S.aevalEqPolynomial _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem pderivDivisibilityEqSubring {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.pderivDivisibility f) = S.ι (f 0) ^ (a.n + 1) * S.subringIdentity fun b => S.ψ (u b.succ) := by
  rw [subringIdentity, ← consEqSucc S.δ (fun p => (S.aevalEqPolynomial p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.evalIffFilter n)).1 (h 0)), MvPolynomialTotalDegreeCondition_5.pderivDivisibility, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.aevalEqPolynomial _).2])
theorem totalDegreeEqAeval (b : a.BsImpl A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, subringInProof_226 b l, n⟩, subringInProof_226 b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.evalIffFilter n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.evalIffFilter n)]
end mvPolynomialInProof_2

structure S2Impl (a : MvPolynomialTotalDegreeCondition_5) (k : ℕ) extends mvPolynomialInProof_2 a where
  cof : a.AtTopCondition_4 k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : LstSubgroupCondition AlgebraicNumbersImpl t D
  ω : M
  hSubringIdentityDistinct : ω ≠ 0 ∧ ω = tomvPolynomialInProof_2.subringIdentity fun b => tomvPolynomialInProof_2.ψ (t b)
  castGtDistinct : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  hEqInProof_29 : ∀ γ x, tomvPolynomialInProof_2.ψ (π γ x) = ρ γ (tomvPolynomialInProof_2.ψ x)
theorem pderivDivisibilityDistinct (b : a.BsImpl A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.pderivDivisibility (θ ∘ I) ≠ 0 := (isUnitEqResidue a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem cardConditionCardNe (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem smulInvSmulRightNeZeroOfMulEq (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.hEqInProof_14 γ f, smul_inv_smul]
theorem rightNeZeroOfMulTransNe (c : a.AtTopCondition_4 k) : Nonempty (S2Impl a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := existsDerivationMvPolynomial b.op.1
  obtain ⟨I, n, n'⟩ := pderivDivisibilityDistinct b
  choose u hu using S.totalDegreeEqAeval b n
  have o := right_ne_zero_of_mul ((S.pderivDivisibilityEqSubring (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.evalIffFilter n'))
  obtain ⟨D, co⟩ := S.coordImpl c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.subringIdentityIdentity_98 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.subringIdentityIdentity_98, map_mul S.ρ, map_mul, ← S.hAlgebraMapIdentity_4, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.subringIdentityIdentity_98, ← S.subringIdentityIdentity_98]
      rfl))⟩
  have s : ∀ γ A w f, a.subringInProof_4 A w f → a.subringInProof_4 (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => cardEqAlgebraMap S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (isUnitEqResidue a).elim fun y => cardConditionCardNe q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (cardConditionCardNe q γ y)), smulInvSmulRightNeZeroOfMulEq, smulInvSmulRightNeZeroOfMulEq]
      exact v.2.2 _ (a.hMem_13 _ y m)
    · rw [map_mul, map_mul, ← S.hAlgebraMapIdentity_4, ← S.hAlgebraMapIdentity_4, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace S2Impl
variable (S : S2Impl a k)
def vandermondeGtDet (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def arithmeticEqMvPolynomial (π : S.F →+* S.F) : S.F := S.vandermondeGtDet fun b => π (S.t b)
theorem ringHomMapDetEq (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.vandermondeGtDet (fun b => π (y b)) = S.arithmeticEqMvPolynomial π * π (S.vandermondeGtDet y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.aevalEqPolynomial p).1], by simp [(S.co.aevalEqPolynomial p).2]⟩) π.injective y
theorem oneIdentity_177 {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.arithmeticEqMvPolynomial π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem subringIdentityEqMul_2 (y : Fin a.n → S.F) : S.subringIdentity (fun b => S.ψ (y b)) = S.ω * S.ψ (S.vandermondeGtDet y) := S.hSubringIdentityDistinct.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.aevalEqPolynomial p).1.1], by simp [(S.aevalEqPolynomial p).1.2]⟩) S.ψ.injective y
def MapMulMapPCondition (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem MapMulMapPCondition.mul (u : S.MapMulMapPCondition w x f) (v : S.MapMulMapPCondition w' x' g) : S.MapMulMapPCondition (w + w') (x * x') (f * g) := by
  rw [MapMulMapPCondition, map_mul, map_mul, u, v]; ring
theorem MapMulMapPCondition.pow (u : S.MapMulMapPCondition w x f) (n : ℕ) : S.MapMulMapPCondition (w * n) (x ^ n) (f ^ n) := by rw [MapMulMapPCondition, map_pow, map_pow, u]; ring
theorem MapMulMapPCondition.intermediateFieldGt (u : S.MapMulMapPCondition w x f) (v : S.MapMulMapPCondition w x' g) : S.MapMulMapPCondition w (x - x') (f - g) := by rw [MapMulMapPCondition, map_sub, map_sub, u, v, sub_mul]
theorem MapMulMapPCondition.eq (u : S.MapMulMapPCondition w x f) (v : S.MapMulMapPCondition w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.hSubringIdentityDistinct.1), S.ψ.injective.eq_iff]
theorem MapMulMapPCondition.z (u : S.MapMulMapPCondition w x f) : f = 0 ↔ x = 0 := u.eq (by simp [MapMulMapPCondition])
theorem sumEqAlgebraMap_6 (u : ∀ i, S.MapMulMapPCondition w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.algebraMapIdentity_81, u, mul_assoc]
theorem sumMemAlgebraMap (u : ∀ i, S.MapMulMapPCondition w (v i) (θ i)) (s : Finset κ) (c : κ → AlgebraicNumbersImpl) :
    S.MapMulMapPCondition w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap AlgebraicNumbersImpl ℂ (c i) • θ i) := (sumEqAlgebraMap_6 u s _).trans (by
  simp only [map_sum, S.algebraMapIdentity_157]; rfl)
theorem aevalIdentity_359 [Finite κ] (u : ∀ i, S.MapMulMapPCondition w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.aevalIdentity_592, pow_mul, ← aevalIdentity_61 p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem aevalIdentity_712 (v : κ → S.F) (Q : MvPolynomial κ AlgebraicNumbersImpl) : aeval (fun i => S.ψ (v i)) (map (algebraMap AlgebraicNumbersImpl ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom AlgebraicNumbersImpl S.F S.M) Q).symm
theorem MapMulMapPCondition.idealInProof (u : S.MapMulMapPCondition w x f) (γ : a.G) : S.MapMulMapPCondition w (S.π γ x * S.arithmeticEqMvPolynomial (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.subringIdentityIdentity_98 γ fun b => S.ψ (S.t b)
  simp only [← S.hEqInProof_29, S.subringIdentityEqMul_2 fun b => S.π γ (S.t b), ← S.hSubringIdentityDistinct.2] at this
  rw [MapMulMapPCondition, map_mul, map_pow, ← S.hAlgebraMapIdentity_4, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.hEqInProof_29, arithmeticEqMvPolynomial]
  ring
theorem valuationLtOne_5 (u : ∀ i, S.MapMulMapPCondition w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[AlgebraicNumbersImpl] AlgebraicNumbersImpl) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.inlGtInr Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.hSubringIdentityDistinct.1)).1
    ((sumEqAlgebraMap_6 u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem powIdentity_2 [Finite κ] (b : a.BsImpl A w θ) : ∃ v : κ → S.F, (∀ i, S.MapMulMapPCondition w (v i) (θ i)) ∧ ∃ E : Finset AlgebraicNumbersImpl, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap AlgebraicNumbersImpl _ c) = algebraMap AlgebraicNumbersImpl _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.arithmeticEqMvPolynomial π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := pderivDivisibilityDistinct b
  choose u hu using S.totalDegreeEqAeval b n
  obtain ⟨Q, q, e⟩ := b.mvPolynomialEqEval_3 I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.pderivDivisibilityEqSubring (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.aevalIdentity_592, ← _root_.funext hu, aevalIdentity_61 (q.map _), aevalIdentity_712, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.evalIffFilter n')))
  rw [e1, S.subringIdentityEqMul_2, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.evalIffFilter n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.vandermondeGtDet (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [MapMulMapPCondition, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.arithmeticEqMvPolynomial π), ← S.ringHomMapDetEq, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem isUnitIffEval : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.MapMulMapPCondition k x h ∧ a.subringInProof_4 Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.powIdentity_2 b
  obtain ⟨I, n, -⟩ := pderivDivisibilityDistinct b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, subringGtPow (subringInProof_226 b _) _⟩
theorem aevalIdentity_5 (o : A ∈ a.Op) (m : a.subringInProof_4 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.MapMulMapPCondition (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.isUnitIffEval
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.powIdentity_2 b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := subringInProof_174 m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ subringGtPow m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert subringGtMul m (subringGtPow (subringInProof_174 m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have hSubringIdentityDistinct := S.hSubringIdentityDistinct.1
  have := valuationBound_5 S.inlGtInr (G := {x | ∃ h, S.MapMulMapPCondition (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (aevalIdentity_359 u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hSubringIdentityDistinct) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) hSubringIdentityDistinct) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, aevalIdentity_359 u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ hSubringIdentityDistinct), q.aevalEqSupport] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← aevalIdentity_712, ← aevalIdentity_359 u ((prodGtIsHomogeneous Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [sumEqAlgebraMap_6 q, ← div_eq_iff (pow_ne_zero _ hSubringIdentityDistinct), ← z]
  simp only [q', Algebra.smul_def]
theorem finrankBound_21 (o : A ∈ a.Op) (m : a.subringInProof_4 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.MapMulMapPCondition (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.arithmeticEqMvPolynomial (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.aevalIdentity_5 o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (sumMemSubmodule (k := AlgebraicNumbersImpl) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨sumMemAlgebraMap q Finset.univ fun l => Λ i (c l), fun γ u => (((sumMemAlgebraMap q _ _).idealInProof γ).eq
    (sumMemAlgebraMap q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).idealInProof γ).intermediateFieldGt (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (sumMemAlgebraMap r _ _).z.2
    (valuationLtOne_5 r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem sumProd (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.MapMulMapPCondition (k * j) b h) ∧ ∃ h, S.MapMulMapPCondition (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.isUnitIffEval.1
  obtain ⟨l, c, y, h, q, z⟩ := S.aevalIdentity_5 u.1.1 (j := w) (mul_comm w _ ▸ subringGtPow u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.aevalIdentity_5 u.1.1 (j := w) (f := f * g ^ k) (by
    convert subringGtMul u.2.1 (subringGtPow u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := algebraMapNeZero_8 (k := AlgebraicNumbersImpl) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.inlGtInr Λ
  refine ⟨w, _, mt (sumMemAlgebraMap q _ _).z.2 n, ⟨_, sumMemAlgebraMap q _ _⟩, _, (congrArg (S.MapMulMapPCondition _ · _) ?_).mp (sumMemAlgebraMap q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.hSubringIdentityDistinct.1) ?_)
  rw [mul_assoc, ← sumEqAlgebraMap_6 q, ← sumEqAlgebraMap_6 q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end S2Impl

end PureShimura.AutomorphicModel.W
