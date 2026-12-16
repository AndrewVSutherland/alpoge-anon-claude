import P.MixedShimuraVarieties.DatumProducts.CompHasDerivAtOfEqHasDerivAtPi
import P.MixedShimuraVarieties.DatumProducts.Lift
import P.MixedShimuraVarieties.DatumProducts.EvalRenameOver

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.T
open MvPolynomial Filter Topology Set SiegelModularVarieties.F
open SiegelModularVarieties (IdealIndRenameBindData)
open MixedShimura.T (closedIffMvPolynomial qMemW)
open MixedShimura.M (evalIff_9)
open MixedShimura.NumberFieldLogHeightCondition_2 (invNeZeroSmulSmul parNeZero mulNeZeroSmulSmul invNeZeroDivEqInvMul evalEqZero_31)
variable {A A' κ κ' : Type}

def MatrixSubmoduleCondition : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
  zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}
theorem den (sp : IsDomainFiniteTypeCondition) (totalDegreeIffEval : MatrixSubmoduleCondition) [Fintype κ] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (φ : MvPolynomial κ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure {y | ∃ ψ : R →+* ℂ, ψ h ≠ 0 ∧ ∀ f, ψ (φ f) = eval y f} := by
  have : Algebra.FiniteType φ.range R := .of_restrictScalars_finiteType ℂ _ _
  obtain ⟨⟨_, d, rfl⟩, d0, hd⟩ := sp φ.range R Subtype.val_injective h h0
  refine (totalDegreeIffEval κ _ d (RingHom.ker_isPrime φ) fun z => d0 (Subtype.ext z)).trans (closure_mono fun y ⟨u, v⟩ => ?_)
  obtain ⟨χ, e⟩ : ∃ χ : φ.range →+* ℂ, ∀ f, χ (φ.rangeRestrict f) = eval y f :=
    ⟨φ.rangeRestrict.toRingHom.liftOfSurjective φ.rangeRestrict_surjective ⟨eval y, fun f z => u f (congrArg Subtype.val z)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  obtain ⟨ψ, a, b⟩ := hd ℂ χ ((e d).trans_ne v)
  exact ⟨ψ, a, fun f => (b (φ.rangeRestrict f)).trans (e f)⟩
theorem chartImpl (sp : IsDomainFiniteTypeCondition) (totalDegreeIffEval : MatrixSubmoduleCondition) [Fintype κ] [Fintype κ'] {P : Ideal (MvPolynomial κ' ℂ)} (pr : P.IsPrime) (Q : κ → MvPolynomial κ' ℂ) {g h}
    (g0Impl : g ∉ P) (h0 : h ∉ P) {y : κ → ℂ}
    (hy : ∀ f, (∀ x ∈ zeroLocus ℂ P, eval x g ≠ 0 → eval (fun i => eval x (Q i) / eval x g) f = 0) → eval y f = 0) :
    y ∈ closure {y | ∃ x ∈ zeroLocus ℂ P, eval x g ≠ 0 ∧ eval x h ≠ 0 ∧ y = fun i => eval x (Q i) / eval x g} := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors (x := Ideal.Quotient.mk P g) (mt Ideal.Quotient.eq_zero_iff_mem.1 g0Impl)
  let R := Localization.Away (Ideal.Quotient.mk P g)
  have : IsDomain R := IsLocalization.isDomain_localization le
  have : Algebra.FiniteType ℂ R := .trans (S := MvPolynomial κ' ℂ ⧸ P) inferInstance inferInstance
  let ι : MvPolynomial κ' ℂ →+* R := (algebraMap _ R).comp (Ideal.Quotient.mk P)
  obtain ⟨v, lieLeNorm⟩ : ∃ v, ι g * v = 1 := ⟨_, IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P g)⟩
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval fun i => ι (Q i) * v
  have cc : ∀ z, φ (C z) = ι (C z) := fun z => (algHom_C φ z).trans (IsScalarTower.algebraMap_apply ℂ (MvPolynomial κ' ℂ ⧸ P) R z)
  have key : ∀ (ψ : R →+* ℂ) x, (∀ G, ψ (ι G) = eval x G) → eval x g ≠ 0 ∧ ∀ i, ψ (φ (X i)) = eval x (Q i) / eval x g := fun ψ x e => by
    have := congrArg ψ lieLeNorm
    rw [map_mul, map_one, e] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, fun i => by rw [aeval_X, map_mul, e, eq_inv_of_mul_eq_one_right this, div_eq_mul_inv]⟩
  refine closure_mono ?_ (den sp totalDegreeIffEval φ (h := ι h) (fun z => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (IsLocalization.injective R le
    (z.trans (map_zero _).symm)))) fun f z => hy f fun x u w => ?_)
  · rintro y ⟨ψ, a, b⟩
    have e : ∀ G, ψ (ι G) = eval (fun i => ψ (ι (X i))) G := RingHom.congr_fun (f := ψ.comp ι)
      (ringHom_ext (fun z => ((congrArg ψ (cc z)).symm.trans (b _)).trans ((eval_C z).trans (eval_C z).symm)) fun i => by rw [eval_X]; rfl)
    refine ⟨_, fun G m => (e G).symm.trans ?_, (key ψ _ e).1, e h ▸ a, funext fun i => ((b _).trans (eval_X i)).symm.trans ((key ψ _ e).2 i)⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero]
  · obtain ⟨ψ, e⟩ : ∃ ψ : R →+* ℂ, ∀ G, ψ (ι G) = eval x G :=
      ⟨IsLocalization.Away.lift (Ideal.Quotient.mk P g) (g := Ideal.Quotient.lift P (eval x) u) (Ne.isUnit w),
        fun G => IsLocalization.Away.lift_eq _ _ _⟩
    refine (RingHom.congr_fun (f := ψ.comp φ) (ringHom_ext (fun z => ((congrArg ψ (cc z)).trans (e _)).trans
      ((eval_C z).trans (eval_C z).symm)) fun i => ((key ψ x e).2 i).trans (by rw [eval_X])) f).symm.trans ?_
    exact (congrArg ψ z).trans (map_zero _)
theorem oneNeZeroOneSmul_3 (v : κ → ℂ) : IdealIndRenameBindData v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem hyp (X : Set A) (Θ : A → κ → ℂ) {n : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous n) :
    ClosedImpl X (isHomogeneousIdentity Θ) {p ∈ X | eval (Θ p) P = 0} :=
  closedIffMvPolynomial.2 ⟨fun _ u => u.1, fun _ a b => ⟨n, P, h, fun _ u => u.2, fun z => b ⟨a, z⟩⟩⟩

variable (X : Set A) (X' : Set A') (Θ : A → κ → ℂ) (carrierInProof : A' → κ' → ℂ) (J : A → A')
def up (Z : Set A) : Set A' := {w ∈ X' | ∃ p ∈ Z, IdealIndRenameBindData (carrierInProof (J p)) (carrierInProof w)}
def mulIdentity_9 (W : Set A') : Set A := {q ∈ X | ∃ p ∈ X, IdealIndRenameBindData (Θ p) (Θ q) ∧ J p ∈ W}
variable [TopologicalSpace A]
structure submonoidEnd_2 : Prop where
  finsuppAntidiagIffDegree : ∃ 𝒯, ModelInProof X Θ 𝒯
  modelInProof_6 : ∃ 𝒯, ModelInProof X' carrierInProof 𝒯
  mem : MapsTo J X X'
  cl : ClosedImpl X' (isHomogeneousIdentity carrierInProof) (up X' carrierInProof J X)
  reg : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (carrierInProof (J q)) Q = μ q * Θ q i
  fin : ∀ W, ClosedImpl X' (isHomogeneousIdentity carrierInProof) W → ∃ 𝒞 : Set (Set A'), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, ClosedImpl X' (isHomogeneousIdentity carrierInProof) Y ∧ dim X' (isHomogeneousIdentity carrierInProof) Y = dim X' (isHomogeneousIdentity carrierInProof) W) ∧ ∀ q ∈ X, q ∈ mulIdentity_9 X Θ J W ↔ J q ∈ ⋃₀ 𝒞
  addBound_2 : (∀ c, ContinuousOn (Θ · c) X) ∧ ∀ c, ContinuousOn (fun p => carrierInProof (J p) c) X
  mvPolynomialIffAeval : ∀ p ∈ X, ∀ c, Θ p c ≠ 0 → ∃ K ⊆ X, IsCompact K ∧
    ∀ᶠ u in 𝓝 (totalDegreeEqAeval Θ c p), ∀ z ∈ X, Θ z c ≠ 0 → totalDegreeEqAeval Θ c z = u → ∃ q ∈ K, IdealIndRenameBindData (Θ q) (Θ z)
variable {X X' Θ carrierInProof J} (h : submonoidEnd_2 X X' Θ carrierInProof J) {V Z : Set A} {W W' : Set A'}
include h
theorem submonoidEnd_2.evalIffAeval {p q : A} (a : p ∈ X) (b : q ∈ X) : IdealIndRenameBindData (carrierInProof (J p)) (carrierInProof (J q)) → IdealIndRenameBindData (Θ p) (Θ q) := by
  rintro ⟨s, s0, e⟩
  obtain ⟨m, μ, m0, k⟩ := h.reg p a
  have w : ∀ i, μ q * Θ q i = s ^ m * μ p * Θ p i := fun i => by
    obtain ⟨Q, u, v⟩ := k i
    rw [← v q b, e, PureShimura.RelAevalAllRelData.mvPolynomialIdentity_2 u, v p a, mul_assoc]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (h.finsuppAntidiagIffDegree.choose_spec.ne p a)
  have z := mul_ne_zero (pow_ne_zero m s0) m0
  have q0 : μ q ≠ 0 := left_ne_zero_of_mul ((w i).trans_ne (mul_ne_zero z n))
  exact ⟨s ^ m * μ p / μ q, div_ne_zero z q0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w, mul_div_cancel_left₀ _ q0]⟩
theorem submonoidEnd_2.closedInProof_18 (c : ClosedImpl X (isHomogeneousIdentity Θ) Z) : ClosedImpl X' (isHomogeneousIdentity carrierInProof) (up X' carrierInProof J Z) := closedIffMvPolynomial.2 ⟨fun _ u => u.1, fun w a n => by
  by_cases y : w ∈ up X' carrierInProof J X
  · obtain ⟨-, p, u, v⟩ := y
    obtain ⟨k, P, hP, z, z0⟩ := (closedIffMvPolynomial.1 (MixedShimura.T.lift (φ' := fun q => carrierInProof (J q)) c h.reg)).2 p u fun m => n ⟨a, p, m, v⟩
    exact ⟨k, P, hP, fun q ⟨_, t, m, e⟩ => (evalIff_9 hP e).2 (z t m), mt (evalIff_9 hP v).1 z0⟩
  · obtain ⟨k, P, hP, z, z0⟩ := (closedIffMvPolynomial.1 h.cl).2 w a y
    exact ⟨k, P, hP, fun q ⟨o, t, m, e⟩ => z q ⟨o, t, (closedIffMvPolynomial.1 c).1 m, e⟩, z0⟩⟩
theorem submonoidEnd_2.ex (c : ClosedImpl X' (isHomogeneousIdentity carrierInProof) W) (s : W ⊆ up X' carrierInProof J X) {w} (m : w ∈ W) :
    ∃ p ∈ mulIdentity_9 X Θ J W, J p ∈ W ∧ IdealIndRenameBindData (carrierInProof (J p)) (carrierInProof w) :=
  let ⟨_, p, u, v⟩ := s m
  have t := qMemW c m (h.mem u) (invNeZeroSmulSmul v)
  ⟨p, ⟨u, p, u, oneNeZeroOneSmul_3 _, t⟩, t, v⟩
theorem submonoidEnd_2.mulIdentitySubsetZ (c : ClosedImpl X (isHomogeneousIdentity Θ) Z) (s : W ⊆ up X' carrierInProof J Z) : mulIdentity_9 X Θ J W ⊆ Z := fun _ ⟨a, _, b, e, m⟩ =>
  let ⟨_, _, u, v⟩ := s m
  qMemW c (qMemW c u b (h.evalIffAeval ((closedIffMvPolynomial.1 c).1 u) b v)) a e
variable [Fintype κ] [Fintype κ'] [T2Space A] (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData)
include G
omit [Fintype κ] in
theorem submonoidEnd_2.existsValuationSubringAlgebraMap (c : ClosedImpl X' (isHomogeneousIdentity carrierInProof) W) {K : Set A} (s : K ⊆ X) (k : IsCompact K) : IsCompact (K ∩ mulIdentity_9 X Θ J W) := by
  obtain ⟨𝒞, f, a, b⟩ := h.fin W c
  obtain ⟨T, t, e⟩ := ((G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ h.modelInProof_6.choose_spec).1).2.2.1 𝒞 f fun Y u => (a Y u).1).1
  convert k.inter_right (isClosed_biInter (s := T) (f := fun F => K ∩ (fun p => F (J p)) ⁻¹' {0}) fun F u => ?_) using 1
  · exact Set.ext fun q => and_congr_right fun m => (b q (s m)).trans (by
      rw [e]; exact ⟨fun u => mem_biInter fun F v => ⟨m, u.2 F v⟩, fun u => ⟨h.mem (s m), fun F v => (mem_iInter₂.1 u F v).2⟩⟩)
  · obtain ⟨_, P, -, -, rfl⟩ := t u
    exact ((P.continuous_eval.comp_continuousOn (continuousOn_pi.2 h.addBound_2.2)).mono s).preimage_isClosed_of_isClosed k.isClosed
      isClosed_singleton
variable (totalDegreeIffEval : MatrixSubmoduleCondition)
include totalDegreeIffEval
theorem submonoidEnd_2.closedMulIdentity (o : Subvariety X' (isHomogeneousIdentity carrierInProof) W) (s : W ⊆ up X' carrierInProof J X) : ClosedImpl X (isHomogeneousIdentity Θ) (mulIdentity_9 X Θ J W) :=
    closedIffMvPolynomial.2 ⟨fun _ u => u.1, fun p a n => by_contra fun z => n (by
  have z : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ q ∈ mulIdentity_9 X Θ J W, eval (Θ q) P = 0) → eval (Θ p) P = 0 :=
    fun k P u v => by_contra fun w => z ⟨k, P, u, v, w⟩
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.finsuppAntidiagIffDegree
  obtain ⟨finiteSet, modelInProof_6⟩ := h.modelInProof_6
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (finsuppAntidiagIffDegree.ne p a)
  obtain ⟨q₀, b, q0, finsuppStrictBound⟩ : ∃ q ∈ X, Θ q c ≠ 0 ∧ J q ∈ W := by_contra fun y => c0 ((eval_X c).symm.trans (z 1 _ (isHomogeneous_X ℂ c)
    fun q ⟨_, t, u, e, m⟩ => (eval_X c).trans (by_contra fun x => y ⟨t, u, parNeZero e x, m⟩)))
  obtain ⟨m, μ, m0, k⟩ := h.reg q₀ b
  choose Q hQ eQImpl using k
  obtain ⟨c', c1⟩ := Function.ne_iff.1 (modelInProof_6.ne _ (h.mem b))
  obtain ⟨k1Impl, k2Impl⟩ := (G.f.coeffX_3 _ _ X' carrierInProof finiteSet modelInProof_6).2 c'
  obtain ⟨pr, hW, T, t, χ⟩ := k1Impl W o ⟨_, finsuppStrictBound, c1⟩
  have ev : ∀ q ∈ X, ∀ i, eval (totalDegreeEqAeval carrierInProof c' (J q)) (Q i) = (carrierInProof (J q) c')⁻¹ ^ m * μ q * Θ q i := fun q u i => by
    rw [mul_assoc, ← eQImpl i q u, ← PureShimura.RelAevalAllRelData.mvPolynomialIdentity_2 (hQ i)]
    exact congrArg (eval · _) (funext fun _ => div_eq_inv_mul _ _)
  have rtImpl : ∀ q ∈ X, eval (totalDegreeEqAeval carrierInProof c' (J q)) (Q c) ≠ 0 → Θ q c ≠ 0 ∧
      (fun i => eval (totalDegreeEqAeval carrierInProof c' (J q)) (Q i) / eval (totalDegreeEqAeval carrierInProof c' (J q)) (Q c)) = totalDegreeEqAeval Θ c q := fun q u v => by
    simp only [ev q u] at v ⊢
    exact ⟨right_ne_zero_of_mul v, funext fun i => mul_div_mul_left _ _ (left_ne_zero_of_mul v)⟩
  have nz : ∀ q ∈ X, eval (carrierInProof (J q)) (.X c' * Q c) ≠ 0 → carrierInProof (J q) c' ≠ 0 ∧ eval (totalDegreeEqAeval carrierInProof c' (J q)) (Q c) ≠ 0 := fun q u v => by
    rw [map_mul, eval_X, eQImpl c q u, mul_ne_zero_iff] at v
    exact ⟨v.1, by rw [ev q u, mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero v.1)) v.2⟩
  have n0 : eval (carrierInProof (J q₀)) (.X c' * Q c) ≠ 0 := by rw [map_mul, eval_X, eQImpl c _ b]; exact mul_ne_zero c1 (mul_ne_zero m0 q0)
  have hc := (isHomogeneous_X ℂ c').mul (hQ c)
  suffices cl : totalDegreeEqAeval Θ c p ∈ closure (totalDegreeEqAeval Θ c '' {z ∈ mulIdentity_9 X Θ J W | Θ z c ≠ 0}) by
    obtain ⟨K, s1, s2, s3Impl⟩ := h.mvPolynomialIffAeval p a c c0
    obtain ⟨q, ⟨u, -, q', u', e', v⟩, w, e⟩ := MixedShimura.NumberFieldLogHeightCondition_2.idealInclusion (W := mulIdentity_9 X Θ J W) (h.existsValuationSubringAlgebraMap G o.1 s1 s2) (fun x u => finsuppAntidiagIffDegree.ne x (s1 u.1))
      (fun c => (h.addBound_2.1 c).mono fun x u => s1 u.1) (s3Impl.mono fun y u x ⟨v, t, t1, t2, t3Impl⟩ w e => let ⟨q, k, l⟩ := u x v w e
        ⟨q, ⟨k, s1 k, t, t1, mulNeZeroSmulSmul t2 (invNeZeroSmulSmul l), t3Impl⟩, l⟩) cl
    exact ⟨a, q', u', mulNeZeroSmulSmul e' (invNeZeroDivEqInvMul w c0 e), v⟩
  refine closure_mono ?_ (chartImpl G.f.coeffX_11 totalDegreeIffEval pr Q (fun x => (nz _ b n0).2 (evalEqZero_31.1 x _ finsuppStrictBound c1)) χ fun f y => ?_)
  · rintro _ ⟨x, u, v, w, rfl⟩
    obtain ⟨y, y1Impl, -, rfl⟩ := (k2Impl _ fun f u => evalEqZero_31.2 fun y v => evalEqZero_31.1 u y ((closedIffMvPolynomial.1 o.1).1 v)).1 x u ⟨T, t, by
      simpa only [map_prod, eval_X] using w⟩
    obtain ⟨q, q1Impl, -, q3Impl⟩ := h.ex o.1 s (hW.le y1Impl)
    rw [show totalDegreeEqAeval carrierInProof c' y = totalDegreeEqAeval carrierInProof c' (J q) from funext (OptimalSubvarieties.C.invNeZeroDivEqInvMul_2 q3Impl c')] at v ⊢
    exact ⟨q, ⟨q1Impl, (rtImpl q q1Impl.1 v).1⟩, (rtImpl q q1Impl.1 v).2.symm⟩
  · obtain ⟨n, F, f1, f2⟩ := OptimalSubvarieties.C.evalIdentity_114 f c
    refine (f2 _).1 (z n F f1 fun q u => (h.mulIdentitySubsetZ (hyp X Θ f1) ((o.2.2 _ _ (h.closedInProof_18 (hyp X Θ f1)) (hyp X' carrierInProof hc) fun w v =>
      or_iff_not_imp_right.2 fun x => ?_).resolve_right fun x => n0 (x finsuppStrictBound).2) u).2) c0
    obtain ⟨t, ⟨t1, -⟩, t2, t3Impl⟩ := h.ex o.1 s v
    obtain ⟨r1, r2⟩ := nz t t1 fun e => x ⟨(s v).1, (evalIff_9 hc t3Impl).2 e⟩
    exact ⟨(s v).1, t, ⟨t1, (f2 _).2 fun _ => (congrArg (eval · f) (rtImpl t t1 r2).2).symm.trans
      (y _ (fun P u => evalEqZero_31.1 u _ t2 r1) r2)⟩, t3Impl⟩)⟩
theorem submonoidEnd_2.closedConditionMulIdentity (o : Subvariety X' (isHomogeneousIdentity carrierInProof) W) (s : W ⊆ up X' carrierInProof J X) : Subvariety X (isHomogeneousIdentity Θ) (mulIdentity_9 X Θ J W) :=
  ⟨h.closedMulIdentity G totalDegreeIffEval o s, let ⟨_, m⟩ := o.2.1; (h.ex o.1 s m).imp fun _ u => u.1, fun _ _ y z t =>
    (o.2.2 _ _ (h.closedInProof_18 y) (h.closedInProof_18 z) fun _ m => let ⟨p, u, _, v⟩ := h.ex o.1 s m
      (t u).imp (fun k => ⟨(s m).1, p, k, v⟩) fun k => ⟨(s m).1, p, k, v⟩).imp (h.mulIdentitySubsetZ y) (h.mulIdentitySubsetZ z)⟩
theorem submonoidEnd_2.dimIdentity_16 (o : Subvariety X' (isHomogeneousIdentity carrierInProof) W) (s : W ⊆ up X' carrierInProof J X) : dim X (isHomogeneousIdentity Θ) (mulIdentity_9 X Θ J W) = dim X' (isHomogeneousIdentity carrierInProof) W := by
  obtain ⟨-, -, toNNRealSubmodule, -, addLePow⟩ := G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ h.finsuppAntidiagIffDegree.choose_spec).1
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ h.modelInProof_6.choose_spec).1
  have mono : ∀ {Y Y' : Set A'}, Y ⊆ Y' → mulIdentity_9 X Θ J Y ⊆ mulIdentity_9 X Θ J Y' := fun t _ ⟨a, p, b, e, m⟩ => ⟨a, p, b, e, t m⟩
  have le : ∀ n W, Subvariety X' (isHomogeneousIdentity carrierInProof) W → W ⊆ up X' carrierInProof J X → n ∈ chains X (isHomogeneousIdentity Θ) (mulIdentity_9 X Θ J W) → n ≤ dim X' (isHomogeneousIdentity carrierInProof) W := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rintro W o s ⟨c, c1, c2⟩
      obtain ⟨v, t⟩ := c2 (Fin.last n).castSucc
      obtain ⟨f, e⟩ := prodEqMul _ (m1 _ _ o.1 (h.closedInProof_18 v.1))
      obtain ⟨_, ⟨Y, ⟨⟨y1Impl, y2⟩, -⟩, rfl⟩, y⟩ := (toNNRealSubmodule _ (f.image (mulIdentity_9 X Θ J)) (forall_mem_image.2 fun Y y =>
        h.closedMulIdentity G totalDegreeIffEval y.1.1 fun w m => s (y.1.2 m).1)).2 _ v fun q m => by
          obtain ⟨a, p, b, k, l⟩ := t m
          obtain ⟨Y, y, u⟩ := e.le ⟨l, h.mem b, p, qMemW v.1 m b (invNeZeroSmulSmul k), oneNeZeroOneSmul_3 _⟩
          exact ⟨_, ⟨Y, y, rfl⟩, a, p, b, k, u⟩
      refine (ih Y y1Impl (fun w m => s (y2 m).1) ⟨fun i => c i.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
        ⟨(c2 _).1, Subset.trans (c1.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last)) y⟩⟩).trans_lt ((sizeInProof Y y1Impl).2 W o
        ⟨fun w m => (y2 m).1, fun k => (c1 (Fin.castSucc_lt_last _)).2 ((c2 _).2.trans (h.mulIdentitySubsetZ v.1 fun w m => (y2 (k m)).2))⟩)
  refine le_antisymm (le _ W o s (addLePow _ (h.closedConditionMulIdentity G totalDegreeIffEval o s)).1.1) ((addLePow _ (h.closedConditionMulIdentity G totalDegreeIffEval o s)).1.2 ?_)
  obtain ⟨c, c1, c2⟩ := (sizeInProof W o).1.1
  refine ⟨fun i => mulIdentity_9 X Θ J (c i), fun i k l => ⟨mono (c1 l).1, fun t => ?_⟩, fun i =>
    ⟨h.closedConditionMulIdentity G totalDegreeIffEval (c2 i).1 ((c2 i).2.trans s), mono (c2 i).2⟩⟩
  obtain ⟨𝒞, f, a, b⟩ := h.fin _ (c2 i).1.1
  obtain ⟨Y, y, u⟩ := (maxLeMaxRightMap 𝒞 f fun Y u => (a Y u).1).2 _ (c2 k).1 fun w m => by
    obtain ⟨p, u, -, v⟩ := h.ex (c2 k).1.1 ((c2 k).2.trans s) m
    obtain ⟨Y, y, z⟩ := (b p u.1).1 (t u)
    exact ⟨Y, y, qMemW (a Y y).1 z (s ((c2 k).2 m)).1 v⟩
  exact ((sizeInProof _ (c2 i).1).2 _ (c2 k).1 (c1 l)).not_ge ((modelInProof _ _ u).trans_eq (a Y y).2)
end MixedShimuraBounds.T
