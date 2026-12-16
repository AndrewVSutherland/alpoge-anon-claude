import P.IntegralShimuraModels.AutomorphicGradedModel.NodalMvPowerSeries
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction

set_option autoImplicit false

noncomputable section
namespace PureShimura.HeckeFrobenius.KerIsOfFinAddOrderRangeKerData
open Polynomial PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

variable {T : subgroupInProof}
structure submoduleZModIdentity (m : T.AlgebraicNumbersMatrixIntermediate) where
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [idealEqLog : IsIntegrallyClosed H]
  ev : T.X → H →ₐ[ℂ] ℂ
  inj : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  grImpl : ∀ f, ∃ (N : ℕ) (g : ℕ → H), (∀ j, MvPolynomialIsHomogeneousCondition j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  inc : ∀ f, ∃ F, ∀ x, ev x F = T.ev x f
  matrixEqExp : ∀ (g : T.G) f, ∃ F, ∀ x, ev x F = ev (g⁻¹ • x) f
  full : ∀ j f, MvPolynomialIsHomogeneousCondition j (ev · f) → (∀ g ∈ m.Γ, ∀ x, ev (g • x) f = ev x f) →
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, ev x f = ∑ i, c i * T.ev x (b i)
  psImpl : ∀ A ≤ m.Γ, ∀ x, ∀ g ∈ m.Γ, g ∉ A → ∃ f, (∀ a ∈ A, ∀ y, ev (a • y) f = ev y f) ∧ ev (g • x) f ≠ ev x f
attribute [instance] submoduleZModIdentity.ring submoduleZModIdentity.dom submoduleZModIdentity.alg submoduleZModIdentity.idealEqLog
namespace submoduleZModIdentity
variable {m : T.AlgebraicNumbersMatrixIntermediate} (h : submoduleZModIdentity m)

theorem existsIncInj : ∃ i : T.R →+* h.H, ∀ f x, h.ev x (i f) = T.ev x f := by
  choose i e using h.inc
  exact ⟨⟨⟨⟨i, h.inj _ _ (by simp [e])⟩, fun a b => h.inj _ _ (by simp [e])⟩, h.inj _ _ (by simp [e]),
    fun a b => h.inj _ _ (by simp [e])⟩, e⟩

theorem existsMulSemiringAction : ∃ _ : MulSemiringAction T.G h.H, ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := by
  choose i e using h.matrixEqExp
  let _ : SMul T.G h.H := ⟨i⟩
  replace e : ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := e
  exact ⟨{ one_smul f := h.inj _ _ (by simp [e]), mul_smul a b f := h.inj _ _ (by simp [e, mul_smul])
           smul_zero g := h.inj _ _ (by simp [e]), smul_add g a b := h.inj _ _ (by simp [e])
           smul_one g := h.inj _ _ (by simp [e]), smul_mul g a b := h.inj _ _ (by simp [e]) }, e⟩

instance : Algebra T.R h.H := h.existsIncInj.choose.toAlgebra
instance : MulSemiringAction T.G h.H := h.existsMulSemiringAction.choose

theorem algebraMapIdentity_259 (f : T.R) (x : T.X) : h.ev x (algebraMap T.R h.H f) = T.ev x f :=
  h.existsIncInj.choose_spec f x

theorem renameEqAeval (g : T.G) (f : h.H) (x : T.X) : h.ev x (g • f) = h.ev (g⁻¹ • x) f :=
  h.existsMulSemiringAction.choose_spec g f x

instance : IsScalarTower AlgebraicNumbersImpl T.R h.H := .of_algebraMap_eq fun c => h.inj _ _ fun x =>
  ((h.ev x).commutes c.1).trans (((T.ev x).commutes c).symm.trans (h.algebraMapIdentity_259 _ x).symm)
instance : SMulCommClass T.G ℂ h.H := ⟨fun g c f => h.inj _ _ fun x => by simp [renameEqAeval]⟩
instance : FaithfulSMul T.R h.H := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e => fIdentity_2 fun x => by
  rw [← h.algebraMapIdentity_259, e, h.algebraMapIdentity_259]

theorem algebraMapIdentity_230 (g : T.G) (f : T.R) : g • algebraMap T.R h.H f = algebraMap T.R h.H (T.ρ g f) :=
  h.inj _ _ fun x => by rw [renameEqAeval, algebraMapIdentity_259, algebraMapIdentity_259, smulInvSmulMulIdentityEq]

theorem fIdentity_14 {P Q : h.H[X]} (e : ∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = Q.eval₂ (h.ev x : h.H →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => h.inj _ _ fun x => by
    have := eq_of_infinite_eval_eq (P.map (h.ev x : h.H →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((e x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this

theorem gam : ∃ γ : h.H →+* h.H[X], (∀ j f, MvPolynomialIsHomogeneousCondition j (h.ev · f) → γ f = monomial j f) ∧ (∀ f, γ (algebraMap T.R _ f) =
    (T.gam f).map (algebraMap T.R _)) ∧ ∀ f, (∀ g : T.G, γ (g • f) = g • γ f) ∧ (∀ j, MvPolynomialIsHomogeneousCondition j (h.ev · ((γ f).coeff j))) ∧
      f = ∑ j ∈ Finset.range ((γ f).natDegree + 1), (γ f).coeff j := by
  have : ∀ f, ∃ P : h.H[X], (∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = h.ev (s • x) f) ∧ ∀ j, MvPolynomialIsHomogeneousCondition j (h.ev · (P.coeff j)) :=
    fun f => by
      obtain ⟨N, g, a, rfl⟩ := h.grImpl f
      refine ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => ?_, fun j => ?_⟩
      · simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl
      · simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
        split_ifs
        exacts [a j, fun _ _ => by simp]
  choose γ e d using this
  refine ⟨⟨⟨⟨γ, h.fIdentity_14 fun x s => by simp [e]⟩, fun a b => h.fIdentity_14 fun x s => by simp [e]⟩, h.fIdentity_14 fun x s => by simp [e],
    fun a b => h.fIdentity_14 fun x s => by simp [e]⟩, fun j f k => h.fIdentity_14 fun x s => (e f x s).trans ?_,
    fun f => h.fIdentity_14 fun x s => (e _ x s).trans ?_, fun f => ⟨fun g => h.fIdentity_14 fun x s => (e _ x s).trans ?_, d f, h.inj _ _ fun x => ?_⟩⟩
  · rw [eval₂_monomial, mul_comm]; exact k s x
  · rw [algebraMapIdentity_259, eval₂_map, ← gamIdentity_3, show (h.ev x : h.H →+* ℂ).comp (algebraMap T.R h.H) = T.ev x from RingHom.ext (h.algebraMapIdentity_259 · x)]
  · rw [renameEqAeval, T.mvPolynomialNeAeval, ← e, smul_eq_map, eval₂_map, show (h.ev x : h.H →+* ℂ).comp (MulSemiringAction.toRingHom T.G h.H g) =
      h.ev (g⁻¹ • x) from RingHom.ext (h.renameEqAeval g · x)]
    rfl
  · simpa [eval₂_eq_sum_range] using (e f x 1).symm

theorem fMemSubmodule_14 {f : h.H} (k : ∀ g : m.Γ, g • f = f) : f ∈ Submodule.span ℂ (Set.range (algebraMap T.R h.H)) := by
  obtain ⟨γ, -, -, e⟩ := h.gam
  rw [(e f).2.2]
  refine sum_mem fun j _ => ?_
  obtain ⟨l, c, b, q⟩ := h.full j _ ((e f).2.1 j) fun g a x => by
    rw [← inv_inv g, ← renameEqAeval, ← coeff_smul, ← (e f).1, show g⁻¹ • f = f from k ⟨_, inv_mem a⟩]
  rw [h.inj ((γ f).coeff j) (∑ i, c i • algebraMap T.R h.H (b i)) fun x => by simp [q, algebraMapIdentity_259]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

abbrev subsemiringMvPolynomial := integralClosure T.R h.H
instance : MulSemiringAction T.G h.subsemiringMvPolynomial where
  smul g f := ⟨g • f.1, IsIntegral.map_of_comp_eq (T.ρ g : T.R →+* T.R) (MulSemiringAction.toRingHom T.G h.H g)
    (RingHom.ext fun a => (h.algebraMapIdentity_230 g a).symm) f.2⟩
  one_smul f := Subtype.ext (one_smul T.G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g a.1 b.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g a.1 b.1)
instance : SMulCommClass T.G AlgebraicNumbersImpl h.subsemiringMvPolynomial := ⟨fun g c f => Subtype.ext (smul_comm g c.1 f.1)⟩
instance : IsIntegrallyClosed h.subsemiringMvPolynomial := .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ h.H
def matrixDep : h.subsemiringMvPolynomial →ₐ[AlgebraicNumbersImpl] h.H := h.subsemiringMvPolynomial.val.restrictScalars AlgebraicNumbersImpl
def evalIdentity_62 (x : T.X) : h.subsemiringMvPolynomial →ₐ[AlgebraicNumbersImpl] ℂ := ((h.ev x).restrictScalars AlgebraicNumbersImpl).comp h.matrixDep

theorem isIntegralInProof_15 (f : h.subsemiringMvPolynomial) : IsIntegral (m.A ⊤ ⊤) f.1 :=
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.isIntegralInProof_2⟩
  isIntegral_trans _ f.2

theorem fixedFieldMemIcc (f : h.subsemiringMvPolynomial) : (MulAction.orbit m.Γ f.1).Finite := by
  obtain ⟨P, p1, p2⟩ := h.isIntegralInProof_15 f
  refine (P.rootSet_finite h.H).subset fun _ ⟨g, e⟩ => e ▸ p1.mem_rootSet.2 ?_
  have := hom_eval₂ P (algebraMap _ _) (MulSemiringAction.toRingHom T.G h.H g.1) f.1
  rw [p2, map_zero, show RingHom.comp _ _ = algebraMap (m.A ⊤ ⊤) h.H from RingHom.ext fun a =>
    (h.algebraMapIdentity_230 g.1 a.1).trans (congrArg _ (m.fMembership_3 a.2 _ g.2))] at this
  exact this.symm

theorem isUnitEqResidue (T : subgroupInProof) : Nonempty T.X :=
  by_contra fun n => T.hNeInProof_2.1 (gEqZero_2 fun x => (n ⟨x⟩).elim)

theorem den {f : h.subsemiringMvPolynomial} (k : ∀ x, m.RationalPointInProof AlgebraicNumbersImpl x → h.evalIdentity_62 x f = 0) : f = 0 := by_contra fun n => by
  obtain ⟨a, a0, b, e⟩ := (h.isIntegralInProof_15 f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun z => n (Subtype.ext z))
  obtain ⟨P, p⟩ := (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).le ((m.full _).1 (m.fMembership_3 a.2))
  obtain ⟨x₀⟩ := isUnitEqResidue T
  obtain ⟨c, hc, u⟩ := ((m.pts _).1 ⟨x₀, rfl⟩).1
  obtain ⟨w, w1Impl, w2Impl⟩ := pt' m.z (P := P * ∏ i ∈ c.support, .X i) (by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun z => a0 (Subtype.ext (p.symm.trans z))) (Finset.prod_ne_zero_iff.2 fun i hi z => u i hi (by
      rw [MvPolynomial.aeval_X] at z; simp [z])))
  have caImpl : ∀ Q : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval (fun i => (w i : ℂ)) Q = algebraMap AlgebraicNumbersImpl ℂ (MvPolynomial.aeval w Q) :=
    MvPolynomial.aeval_algebraMap_apply ℂ w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at w1Impl
  obtain ⟨x, hx⟩ := (m.pts fun i => (w i : ℂ)).2 ⟨⟨c, hc, fun i hi => by simpa using w1Impl.2 i hi⟩, fun Q q => by rw [caImpl, w2Impl Q q, map_zero]⟩
  have z : h.ev x f.1 = 0 := k x fun i => congrFun hx i ▸ (w i).2
  refine w1Impl.1 ((map_eq_zero (algebraMap AlgebraicNumbersImpl ℂ)).1 ?_)
  rw [← caImpl, hx, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval m.z P = a.1 from p, ← h.algebraMapIdentity_259,
    show algebraMap T.R h.H a.1 = _ from e, map_mul, z, zero_mul]

theorem valuationLtOne_5 (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.subsemiringMvPolynomial) (e : ∑ i ∈ s, c i • h.matrixDep (y i) = 0) (Λ : ℂ →ₗ[AlgebraicNumbersImpl] AlgebraicNumbersImpl) :
    ∑ i ∈ s, Λ (c i) • y i = 0 := h.den fun x k => by
  have l : m.A ⊤ ⊤ ≤ AlgebraicNumbersImpl.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ) :=
    m.powBoundInProof_5 (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ AlgebraicNumbersImpl)) c.2) k
  have v : ∀ f, ∃ a : AlgebraicNumbersImpl, h.evalIdentity_62 x f = a := fun f => ⟨⟨_, mem_algebraicClosure_iff.2 ((IsIntegral.map_of_comp_eq (T := AlgebraicNumbersImpl)
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbersImpl fun a => l a.2) (h.ev x : h.H →+* ℂ)
    (RingHom.ext fun a => (h.algebraMapIdentity_259 a.1 x).symm) (h.isIntegralInProof_15 f)).isAlgebraic.restrictScalars ℚ)⟩, rfl⟩
  choose v hvImpl using v
  have z : ∑ i ∈ s, v (y i) • c i = 0 := by
    have := congrArg (h.ev x) e
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, show h.ev x (h.matrixDep _) = _ from hvImpl _]; exact mul_comm _ _).trans this
  rw [map_sum, ← show algebraMap AlgebraicNumbersImpl ℂ (Λ (∑ i ∈ s, v (y i) • c i)) = 0 by rw [z, map_zero, map_zero], map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hvImpl, smul_eq_mul, map_mul, mul_comm]; rfl

theorem fMemRange {f : h.subsemiringMvPolynomial} (k : ∀ g : m.Γ, g • f = f) : f ∈ Set.range (algebraMap T.R h.subsemiringMvPolynomial) := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.fMemSubmodule_14 (f := f.1) fun g => congrArg Subtype.val (k g))
  obtain ⟨Λ, l⟩ := (Algebra.linearMap AlgebraicNumbersImpl ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := h.valuationLtOne_5 _ c.support.insertNone (·.elim 1 c) (·.elim (-f) (algebraMap T.R h.subsemiringMvPolynomial)) (by
    rw [Finset.sum_insertNone]; exact (congrArg₂ (· + ·) (one_smul _ _) e).trans (neg_add_cancel _)) Λ
  rw [Finset.sum_insertNone, Option.elim_none, show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul, Option.elim_none,
    neg_add_eq_zero] at this
  exact ⟨∑ a ∈ c.support, Λ (c a) • a, ((map_sum (IsScalarTower.toAlgHom AlgebraicNumbersImpl T.R h.subsemiringMvPolynomial) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)).trans this.symm⟩

def submoduleInProof_28 : Set (Subgroup T.G) := {A | ∃ B ∈ T.Op, ∃ E : Finset h.subsemiringMvPolynomial, B ⊓ ⨅ f : E, MulAction.stabilizer T.G f.1 ≤ A}
variable {A : Subgroup T.G}

theorem comapDistinct (o : A ∈ h.submoduleInProof_28) : A.relIndex m.Γ ≠ 0 := fun z => by
  obtain ⟨B, b, E, l⟩ := o
  refine Subgroup.relIndex_inf_ne_zero (m.op.2 B b) (Subgroup.relIndex_iInf_ne_zero fun f : E => ?_)
    (Subgroup.relIndex_eq_zero_of_le_left l z)
  rw [Subgroup.relIndex, show (MulAction.stabilizer T.G f.1).subgroupOf m.Γ = MulAction.stabilizer m.Γ f.1.1 from
    Subgroup.ext fun g => Subtype.ext_iff (a1 := g.1 • f.1) (a2 := f.1), MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (h.fixedFieldMemIcc _)

theorem gen (o : A ∈ h.submoduleInProof_28) {W : Type} [AddCommGroup W] [Module AlgebraicNumbersImpl W] (e : h.subsemiringMvPolynomial →ₗ[AlgebraicNumbersImpl] W) (k : ∀ g ∈ m.Γ, g ∉ A →
    ∃ v, (∀ a ∈ A ⊓ m.Γ, a • v = v) ∧ e (g • v) ≠ e v) : ∃ v : h.subsemiringMvPolynomial, (∀ g : m.Γ, g.1 ∈ A → g • v = v) ∧
      ∀ g : m.Γ, e (g • v) = e v → g.1 ∈ A :=
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨h.comapDistinct o⟩
  gMemA_3 ((DistribMulAction.toModuleEnd AlgebraicNumbersImpl h.subsemiringMvPolynomial).comp m.Γ.subtype) (A.subgroupOf m.Γ) e fun g n =>
    (k g g.2 n).imp fun _ t => ⟨fun a b => t.1 a ⟨b, a.2⟩, t.2⟩

theorem monicEqAlgebraMap (o : A ∈ h.submoduleInProof_28) : ∃ v : h.subsemiringMvPolynomial, ∀ g : m.Γ, g • v = v → g.1 ∈ A := by
  obtain ⟨B, b, E, l⟩ := o
  refine (h.gen ⟨B, b, E, le_rfl⟩ .id fun g a n => by_contra fun k => n ?_).imp fun v t g e => l (t.2 g e)
  push Not at k
  obtain ⟨x⟩ := isUnitEqResidue T
  refine Subgroup.mem_inf.2 ⟨B.inv_mem_iff.1 (m.valuationBoundTransEq ((T.up B b).2.1 _ m.op.1) inf_le_right (inv_mem a) (x := x) fun f q => ?_).1,
    Subgroup.mem_iInf.2 fun f => k _ fun a t => Subgroup.mem_iInf.1 t.1.2 f⟩
  rw [← h.algebraMapIdentity_259, ← h.algebraMapIdentity_259, ← renameEqAeval]
  exact congrArg (h.evalIdentity_62 x) (k (algebraMap T.R h.subsemiringMvPolynomial f) fun a t => Subtype.ext ((h.algebraMapIdentity_230 a f).trans (congrArg _ (q a ⟨t.1.1, t.2⟩))))

theorem matrixDepIdentity_6 (o : A ∈ h.submoduleInProof_28) {f : h.H} (k : ∀ a ∈ A, a • f = f) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.subsemiringMvPolynomial),
    f = ∑ i ∈ s, c i • h.matrixDep (y i) := by
  obtain ⟨θ, t⟩ := h.monicEqAlgebraMap o
  obtain ⟨P, -, -, -, p1, p2, p3Impl⟩ := zeroLocusNeEval (h.fixedFieldMemIcc θ)
  obtain ⟨Q, q1Impl, q2Impl, -⟩ := p3Impl f fun g e => k _ (t g (Subtype.ext e))
  have fin : (MulAction.orbit m.Γ f).Finite := Set.finite_of_ncard_ne_zero (by
    rw [← MulAction.index_stabilizer]
    exact fun z => h.comapDistinct o (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun g a => k _ a)))
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap, -⟩ := zeroLocusNeEval fin
  have sp : ∀ (N : h.H[X]), (∀ g : m.Γ, g • N = N) → ∀ i (b : h.subsemiringMvPolynomial), N.coeff i * b.1 ∈ Submodule.span ℂ (Set.range h.matrixDep) :=
    fun N n i b => (Submodule.span_le (p := (Submodule.span ℂ (Set.range h.matrixDep)).comap (LinearMap.mulRight ℂ b.1))).2
      (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨algebraMap T.R h.subsemiringMvPolynomial a * b, rfl⟩)
      (h.fMemSubmodule_14 fun g => congrArg (coeff · i) (n g))
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (spec h.matrixDep h.valuationLtOne_5
    (D := ⟨_, (p2 h.subsemiringMvPolynomial.toSubring fun g => (g • θ).2).1⟩) (p1 _ (RingHom.id _) fun _ => id)
    (((mul_comm _ _).trans q2Impl.symm).symm.subst (motive := (· ∈ Submodule.span ℂ (Set.range h.matrixDep))) (by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => sp Q q1Impl i (θ ^ i))) m1 (fun i => mul_one (M.coeff i) ▸ sp M prodEqMul i 1) maxLeMaxRightMap)
  exact ⟨_, _, _, id, e.symm⟩

theorem submoduleSpanInProof_50 (o : A ∈ h.submoduleInProof_28) {f : h.H} (k : ∀ a ∈ A, a • f = f) : f ∈ Submodule.span ℂ (h.matrixDep '' {y | ∀ (L : h.H →ₗ[ℂ] h.H)
    (L' : h.subsemiringMvPolynomial →ₗ[AlgebraicNumbersImpl] h.subsemiringMvPolynomial), (∀ b, h.matrixDep (L' b) = L (h.matrixDep b)) → L f = f → L' y = y}) := by
  obtain ⟨ι, s, c, y, e⟩ := h.matrixDepIdentity_6 o k
  refine Submodule.span_mono ?_ (e.symm.subst (motive := (· ∈ Submodule.span ℂ _)) (SubmoduleEqvCondition.sumMemSubmodule (k := AlgebraicNumbersImpl) s c fun i => h.matrixDep (y i)))
  rintro _ ⟨Λ, rfl⟩
  refine ⟨∑ i ∈ s, Λ (c i) • y i, fun L L' l q => ?_, by simp only [map_sum, map_smul, algebraMap_smul]⟩
  have := h.valuationLtOne_5 ι s c (fun i => L' (y i) - y i) (by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, l, ← map_smul L, ← map_sum L, ← e, q, sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this

theorem totalDegreeEqAeval_2 (o : A ∈ h.submoduleInProof_28) (l : A ≤ m.Γ) {g : T.G} (a : g ∈ m.Γ) (x : T.X)
    (k : ∀ v : h.subsemiringMvPolynomial, (∀ a ∈ A, a • v = v) → h.evalIdentity_62 (g • x) v = h.evalIdentity_62 x v) : g ∈ A := by_contra fun n => by
  obtain ⟨f, f1, f2⟩ := h.psImpl A l x g a n
  have q : ∀ a ∈ A, a • f = f := fun a b => h.inj _ _ fun y => (h.renameEqAeval ..).trans (f1 _ (inv_mem b) y)
  refine f2 ((Submodule.span_le (p := LinearMap.eqLocus (h.ev (g • x)).toLinearMap (h.ev x).toLinearMap)).2 ?_ (h.submoduleSpanInProof_50 o q))
  rintro _ ⟨y, t, rfl⟩
  exact k y fun a b => t (DistribMulAction.toModuleEnd ℂ h.H a) (DistribMulAction.toModuleEnd AlgebraicNumbersImpl h.subsemiringMvPolynomial a) (fun _ => rfl) (q a b)

theorem detLog (x : T.X) (a b : h.subsemiringMvPolynomial) : ∃ θ : h.subsemiringMvPolynomial, (∃ P : T.R[X], aeval θ P = 0 ∧ (h.evalIdentity_62 x : h.subsemiringMvPolynomial →+* ℂ) (aeval θ P.derivative) ≠ 0) ∧
    a ∈ idealMvPolynomial_2 (R := T.R) (h.evalIdentity_62 x : h.subsemiringMvPolynomial →+* ℂ) θ ∧ b ∈ idealMvPolynomial_2 (R := T.R) (h.evalIdentity_62 x : h.subsemiringMvPolynomial →+* ℂ) θ := by
  classical
  have o : _ ∈ h.submoduleInProof_28 := ⟨m.Γ, m.op.1, {a, b}, le_rfl⟩
  obtain ⟨θ, t1, t2⟩ := h.gen o (h.evalIdentity_62 x).toLinearMap fun g c n => by_contra fun k => n (inv_mem_iff.1
    (h.totalDegreeEqAeval_2 o inf_le_left (inv_mem c) x fun v q => (h.renameEqAeval g v.1 x).symm.trans (by_contra fun z => k ⟨v, fun a t => q a t.1, z⟩)))
  obtain ⟨P, -, p1, p2, p3Impl, -, primrecGtPair⟩ := zeroLocusNeEval (G := m.Γ) (θ := θ) (((h.fixedFieldMemIcc θ).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨g, e⟩ => ⟨g, congrArg Subtype.val e⟩)
  have natDegreeEqQ : ∀ N : h.subsemiringMvPolynomial[X], (∀ g : m.Γ, g • N = N) → ∃ N₀ : T.R[X], N₀.map (algebraMap _ _) = N := fun N n =>
    (lifts_iff_coeff_lifts _).2 fun i => h.fMemRange fun g => congrArg (coeff · i) (n g)
  obtain ⟨P, rfl⟩ := natDegreeEqQ P p1
  simp only [derivative_map, eval_map_algebraMap] at p2 p3Impl primrecGtPair
  have u := p3Impl ℂ (h.evalIdentity_62 x : h.subsemiringMvPolynomial →+* ℂ) fun g e => t1 g (t2 g e)
  have k : ∀ f ∈ ({a, b} : Finset h.subsemiringMvPolynomial), f ∈ idealMvPolynomial_2 (R := T.R) (h.evalIdentity_62 x : h.subsemiringMvPolynomial →+* ℂ) θ := fun f c => by
    obtain ⟨Q, q1Impl, q2Impl, -⟩ := primrecGtPair f fun g e => Subgroup.mem_iInf.1 (t2 g (congrArg _ e)).2 ⟨f, c⟩
    obtain ⟨Q, rfl⟩ := natDegreeEqQ Q q1Impl
    exact ⟨_, Q, u, q2Impl.symm.trans (eval_map_algebraMap _ _)⟩
  exact ⟨θ, ⟨P, p2, u⟩, k a (by simp), k b (by simp)⟩

end submoduleZModIdentity
end PureShimura.HeckeFrobenius.KerIsOfFinAddOrderRangeKerData
