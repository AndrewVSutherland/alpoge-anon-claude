import Mathlib.Analysis.Calculus.LineDeriv.Basic
import P.ExplicitAbelianVarieties.ThetaFunctions.MulIdentity

namespace ExplicitBounds.ThetaFunctions

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem denseDistinct_6 (h : IsSymmPosDefCondition Ω) {k : ℝ} {F : FinInProof n →
    ℂ} (hF : DifferentiableExpCondition Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨f, hf, e⟩ := hF
  have pairIdentity : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (denseDistinct_5 hf pairIdentity).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, expNeZero_2, hP]

theorem isOpenDistinct_5 (h : IsSymmPosDefCondition Ω) (a : FinInProof n) :
    IsOpen {x | expInProof_6 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.isOpenUnivDifferentiableOnConst.continuousInProof.comp (by fun_prop)) continuous_const

theorem denseDistinct_8 (h : IsSymmPosDefCondition Ω) (a : FinInProof n) :
    Dense {x | expInProof_6 Ω (a + x) ≠ 0} :=
  (denseDistinct_6 h h.isOpenUnivDifferentiableOnConst
    h.valueNeZero_35).preimage (Homeomorph.addLeft a).isOpenMap

theorem IsSymmPosDefCondition.subalgebraOpensNeZero (h : IsSymmPosDefCondition Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : FinInProof n) : subalgebraOpens_2 m Ω a ≠ 0 := by
  intro hvImpl
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, primrecGtUnpair⟩ :=
    ((denseDistinct_8 h y).inter_of_isOpen_left (denseDistinct_8 h (-y))
    (isOpenDistinct_5 h y)).nonempty
  obtain ⟨e, he⟩ := subalgebraOpensEqAdd h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [hvImpl, ← hy] at this
  have wittVector : expInProof_6 Ω (y + -u) ≠ 0 := by
    rw [← fstNegNegDotProductEq, show -(y + -u) = -y + u by abel]
    exact primrecGtUnpair
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) wittVector) wittVector this.symm

omit [Fintype n] in
theorem singleIdentity_63 (i : n) :
    explicitBounds_2 (Pi.single i 1, 0) = ((Pi.single i 1, 0) : FinInProof n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [explicitBounds_2]
    · simp [explicitBounds_2, e]
  · simp [explicitBounds_2]

omit [Fintype n] in
theorem singleIdentity_92 (i : n) :
    explicitBounds_2 (0, Pi.single i 1) = ((0, Pi.single i 1) : FinInProof n) := by
  ext j
  · simp [explicitBounds_2]
  · by_cases e : j = i
    · subst e; simp [explicitBounds_2]
    · simp [explicitBounds_2, e]

theorem nEqZero_2 {N : FinInProof n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (explicitBounds_2 l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [singleIdentity_63] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [singleIdentity_92] using hN (0, Pi.single i 1)

theorem expEqOne_7 (r : ℝ) : ‖expInProof_3 r‖ = 1 := by
  rw [expInProof_3, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem rEqK_2 {r : ℝ} (h : expInProof_3 ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem expDifferentiableEqExp (h : IsSymmPosDefCondition Ω) (a w : FinInProof n) (l : (n →
    ℤ) × (n → ℤ)) :
    expDifferentiable 1 a (expInProof_6 Ω) (w + explicitBounds_2 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expInProof_3
      (-(explicitBounds (explicitBounds_2 l) w : ℝ)) *
      expInProof_3 ((2 * explicitBounds a (explicitBounds_2 l) : ℝ) : ℂ) * expDifferentiable 1 a
        (expInProof_6 Ω) w := by
  simp only [expDifferentiable, add_right_comm w (explicitBounds_2 l), addEqPow_2 h]
  have e : expInProof_3 ((1 : ℝ) * explicitBounds a (w + explicitBounds_2 l)) * expInProof_3
    (-(explicitBounds (explicitBounds_2 l) (w + a) : ℝ)) =
      expInProof_3 (-(explicitBounds (explicitBounds_2 l) w : ℝ)) * expInProof_3
        ((2 * explicitBounds a (explicitBounds_2 l) : ℝ) : ℂ) * expInProof_3
        ((1 : ℝ) * explicitBounds a w) := by
    rw [← expIdentity_4, ← expIdentity_4, ← expIdentity_4]
    congr 1
    rw [addIdentity_394, addIdentity_394, subIdentity_153 (explicitBounds_2 l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expInProof_6 Ω (w + a)) * e

omit [DecidableEq n] in
theorem expDifferentiableEqAdd (a : FinInProof n) {x y z w : FinInProof n}
    (hs : x + y + z + w = 0) :
    expDifferentiable 1 a (expInProof_6 Ω) x * expDifferentiable 1 a (expInProof_6 Ω) y * expDifferentiable 1 a
      (expInProof_6 Ω) z * expDifferentiable 1 a (expInProof_6 Ω) w =
      expInProof_6 Ω (a + x) * expInProof_6 Ω (a + y) * expInProof_6 Ω (a + z) * expInProof_6 Ω (a + w) := by
  have e : expInProof_3 ((1 : ℝ) * explicitBounds a x) * expInProof_3 ((1 : ℝ) * explicitBounds a y) * expInProof_3
    ((1 : ℝ) * explicitBounds a z) *
      expInProof_3 ((1 : ℝ) * explicitBounds a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← expIdentity_4, ← expIdentity_4, ← expIdentity_4, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← addIdentity_394, ← addIdentity_394, ← addIdentity_394, hs, valueEqZero_102]
    simp [expEqOne]
  simp only [expDifferentiable, add_comm _ a]
  linear_combination (expInProof_6 Ω (a + x) * expInProof_6 Ω (a + y) * expInProof_6 Ω (a + z) * expInProof_6 Ω
    (a + w)) * e

theorem IsSymmPosDefCondition.aEqAdd_2 (h : IsSymmPosDefCondition Ω)
    {a a' : FinInProof n} {c : ℂ} (k : subalgebraOpens_2 2 Ω a = c • subalgebraOpens_2 2 Ω a') :
    ∃ l, a = a' + explicitBounds_2 l := by
  classical
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.subalgebraOpensNeZero even_two two_ne_zero a (by simpa using k)
  set F := expDifferentiable 1 a (expInProof_6 Ω) with hF
  set G := expDifferentiable 1 a' (expInProof_6 Ω) with hG
  set S : Set (FinInProof n) :=
    {x | expInProof_6 Ω (a + x) ≠ 0} ∩ {x | expInProof_6 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (isOpenDistinct_5 h a).inter (isOpenDistinct_5 h a')
  have hd : Dense S :=
    (denseDistinct_8 h a).inter_of_isOpen_left (denseDistinct_8 h a')
    (isOpenDistinct_5 h a)
  have subfieldInProof_4 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (expNeZero_2 _) (by rw [add_comm]; exact hx.1)
  have EvalEvalCondition : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (expNeZero_2 _) (by rw [add_comm]; exact hx.2)
  let r : FinInProof n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (subfieldInProof_4 x hx) (EvalEvalCondition x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    addEqMul_39 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := subalgebraOpensEqAdd h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← expDifferentiableEqAdd _ hs] at e1 e2
    have e3Impl : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := EvalEvalCondition x hx
    have := EvalEvalCondition y hy
    have := EvalEvalCondition z hz
    have := EvalEvalCondition w hw
    field_simp
    linear_combination e3Impl)
  let X : FinInProof n → ℂ := fun x => χ x
  have xNeZeroIsHomogeneousXNotMem : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have XXImpl : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have encodeBoundElim : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have injectiveNeSubmatrix : X 0 = 1 := by
    have := XXImpl 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (xNeZeroIsHomogeneousXNotMem 0)
  obtain ⟨f, hf, efImpl⟩ := h.isOpenUnivDifferentiableOnConst.expDifferentiable h a
  obtain ⟨g, hg, eg⟩ := h.isOpenUnivDifferentiableOnConst.expDifferentiable h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have g0Impl : g (P w) ≠ 0 := by
      have := EvalEvalCondition w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv g0Impl)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [encodeBoundElim _ hz, hF, hG, efImpl, eg, mul_div_mul_left _ _ (expNeZero_2 _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← XXImpl, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have hContinuousEqBy_2 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have hExpIdentityIdentity : ∀ l,
    X (explicitBounds_2 l) = expInProof_3 ((2 * explicitBounds (a - a') (explicitBounds_2 l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, primrecGtUnpair⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (explicitBounds_2 l)).isOpenMap) ho).nonempty
    have e1 := encodeBoundElim _ primrecGtUnpair
    simp only [Homeomorph.coe_addRight] at e1
    rw [XXImpl, encodeBoundElim _ u1, hF, hG, expDifferentiableEqExp h, expDifferentiableEqExp h,
      ← hF, ← hG] at e1
    have e2 : expInProof_3 ((2 * explicitBounds a (explicitBounds_2 l) : ℝ) : ℂ) =
        expInProof_3 ((2 * explicitBounds (a - a') (explicitBounds_2 l) : ℝ) : ℂ) * expInProof_3
          ((2 * explicitBounds a' (explicitBounds_2 l) : ℝ) : ℂ) := by
      rw [← expIdentity_4, ← ofReal_add, ← mul_add, ← addIdentity_561, sub_add_cancel]
    rw [e2] at e1
    have := subfieldInProof_4 u u1
    have := EvalEvalCondition u u1
    have := C.ne_zero
    have := expNeZero_2 (-(explicitBounds (explicitBounds_2 l) u : ℝ))
    have := expNeZero_2 ((2 * explicitBounds a' (explicitBounds_2 l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : FinInProof n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [XXImpl, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (xNeZeroIsHomogeneousXNotMem x)) (norm_ne_zero_iff.2 (xNeZeroIsHomogeneousXNotMem y))]
  have SubfieldExplicitInequalities : Continuous N := hContinuousEqBy_2.norm.log fun x => norm_ne_zero_iff.2 (xNeZeroIsHomogeneousXNotMem x)
  have inlInr_2 := nEqZero_2 (N := (N.toRealLinearMap SubfieldExplicitInequalities : FinInProof n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (explicitBounds_2 l)‖ = 0
    rw [hExpIdentityIdentity, expEqOne_7, Real.log_one]
  have artinLSeries_9 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun inlInr_2 x
    rw [← Real.exp_log (norm_pos_iff.2 (xNeZeroIsHomogeneousXNotMem x)), this, Real.exp_zero]
  have hInterOfIsOpenLeft : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [artinLSeries_9])) (P x) (P 0)
    simpa [injectiveNeSubmatrix] using this
  have I : ∀ l, ∃ k : ℤ, explicitBounds (a - a') (explicitBounds_2 l) = k :=
    fun l => rEqK_2 (by rw [← hExpIdentityIdentity, hInterOfIsOpenLeft])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [singleIdentity_92] at this
    simp [explicitBounds] at this
    simp only [explicitBounds_2, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [singleIdentity_63] at this
    simp [explicitBounds] at this
    simp only [explicitBounds_2, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem analyticOnNhdExp (h : IsSymmPosDefCondition Ω) :
    AnalyticOnNhd ℂ (expInProof_21 Ω) Set.univ :=
  analyticOnNhdGt_4 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem expIdentity_249 (h : IsSymmPosDefCondition Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : FactorialCarrier n 2 → ℂ, ∀ z, ∑ i, e i * expInProof_24 2 Ω z i =
      expInProof_21 Ω (z + a) * expInProof_21 Ω (z + b) * expInProof_21 Ω (z + c) * expInProof_21 Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := subalgebraOpensEqAdd h even_two two_ne_zero hs'
  set K := expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ P a + explicitBounds_5 b.1 ⬝ᵥ P b + explicitBounds_5 c.1 ⬝ᵥ P c +
    explicitBounds_5 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := expNeZero_2 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.subalgebraOpensEqExp, expInProof_6, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    explicitBoundsIdentity_6] at e1
  have e2 : expInProof_3 ((explicitBounds_5 x.1 + explicitBounds_5 a.1) ⬝ᵥ (P x + P a)) * expInProof_3
    ((explicitBounds_5 x.1 + explicitBounds_5 b.1) ⬝ᵥ (P x + P b)) *
      expInProof_3 ((explicitBounds_5 x.1 + explicitBounds_5 c.1) ⬝ᵥ (P x + P c)) * expInProof_3
        ((explicitBounds_5 x.1 + explicitBounds_5 d.1) ⬝ᵥ (P x + P d)) =
      expInProof_3 (2 ^ 2 * (explicitBounds_5 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← expIdentity_4, ← expIdentity_4, ← expIdentity_4, ← expIdentity_4]
    congr 1
    have s1 : explicitBounds_5 x.1 ⬝ᵥ P a + explicitBounds_5 x.1 ⬝ᵥ P b + explicitBounds_5 x.1 ⬝ᵥ P c +
      explicitBounds_5 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : explicitBounds_5 a.1 ⬝ᵥ P x + explicitBounds_5 b.1 ⬝ᵥ P x + explicitBounds_5 c.1 ⬝ᵥ P x +
      explicitBounds_5 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← explicitBoundsIdentity_6,
        ← explicitBoundsIdentity_6,
        ← explicitBoundsIdentity_6, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [explicitBounds_5, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have subalgebraInProof_4 := expNeZero_2 (2 ^ 2 * (explicitBounds_5 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero subalgebraInProof_4 K0)
  have e3Impl : expInProof_3 (2 ^ 2 * (explicitBounds_5 x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * expInProof_24 2 Ω (P x) i =
      ∑ i, e i * (expInProof_3 (2 ^ 2 * (explicitBounds_5 x.1 ⬝ᵥ P x)) * expInProof_24 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e3Impl, e1, ← e2]
  ring

theorem expDistinct_6 (h : IsSymmPosDefCondition Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    expInProof_21 Ω (z + explicitBounds_3 Ω (explicitBounds_2 l)) = κ * expInProof_3
      (-2 * (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ z)) * expInProof_21 Ω z := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expInProof_3 (-(explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ P
    (explicitBounds_2 l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (expNeZero_2 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := addEqPow_2 h l x
  generalize explicitBounds_2 l = y at e1 ⊢
  simp only [expInProof_6, ← hP, map_add, Prod.fst_add, explicitBoundsIdentity_6] at e1
  have s : explicitBounds_5 x.1 ⬝ᵥ P y = explicitBounds_5 y.1 ⬝ᵥ P x - (explicitBounds y x : ℝ) := by
    have : explicitBounds_5 x.1 ⬝ᵥ Ω *ᵥ explicitBounds_5 y.1 = explicitBounds_5 y.1 ⬝ᵥ Ω *ᵥ explicitBounds_5
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, explicitBounds_5 u ⬝ᵥ explicitBounds_5 v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [explicitBounds_5, dotProduct]
    simp only [hP, explicitBounds_3, dotProduct_add, this, c1, explicitBounds]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : expInProof_3 ((explicitBounds_5 x.1 + explicitBounds_5 y.1) ⬝ᵥ (P x + P y)) * expInProof_3
    (-(explicitBounds_5 y.1 ⬝ᵥ P y)) *
      expInProof_3 (-2 * (explicitBounds_5 y.1 ⬝ᵥ P x)) = expInProof_3 (-(explicitBounds y x : ℝ)) * expInProof_3
        (explicitBounds_5 x.1 ⬝ᵥ P x) := by
    rw [← expIdentity_4, ← expIdentity_4, ← expIdentity_4]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (expNeZero_2 ((explicitBounds_5 x.1 + explicitBounds_5 y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expInProof_21 Ω (P x)) * e2

omit [DecidableEq n] in
theorem hasDerivAtGtFderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem IsSymmPosDefCondition.tEqZero_2 (h : IsSymmPosDefCondition Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (expInProof_24 2 Ω) z t = c • expInProof_24 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  have analyticAtGtPolynomial := analyticOnNhdExp h
  have groupInProof_4 : Differentiable ℂ (expInProof_21 Ω) := differentiableOn_univ.1 analyticAtGtPolynomial.differentiableOn
  have natDegreeBound : Differentiable ℂ (expInProof_24 2 Ω) := differentiableOn_univ.1
    (analyticOnNhdGt_3 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (expInProof_21 Ω) w t
  have derivationInProof_6 : Differentiable ℂ D :=
    (differentiableOn_univ.1 analyticAtGtPolynomial.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have valueNeZero_6 : expInProof_21 Ω ≠ 0 :=
    fun e => h.valueNeZero_35 (funext fun a => by simp [expInProof_6, e])
  have hd := denseDistinct_5 groupInProof_4 valueNeZero_6
  have ho : IsOpen {w | expInProof_21 Ω w ≠ 0} := isOpen_ne_fun groupInProof_4.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := addEqMul_39 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / expInProof_21 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      expIdentity_249 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((hasDerivAtGtFderiv groupInProof_4 z (x - z) t).fun_mul (hasDerivAtGtFderiv groupInProof_4 z
      (y - z) t)).fun_mul
      (hasDerivAtGtFderiv groupInProof_4 z (u - z) t)).fun_mul (hasDerivAtGtFderiv groupInProof_4 z (w - z) t)
    have l2Impl := hasDerivAtGtFderiv natDegreeBound z 0 t
    simp only [add_zero, k] at l2Impl
    have expLeNorm := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 l2Impl i).const_mul (e i)
    simp only [he] at expLeNorm
    have logLeMul := l1.unique expLeNorm
    have addBound_3 : ∑ i, e i * (c • expInProof_24 2 Ω z) i = c * ∑ i,
      e i * expInProof_24 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [addBound_3, he] at logLeMul
    simp only [zero_smul, add_zero, add_sub_cancel] at logLeMul
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : expInProof_21 Ω x ≠ 0 := hx
    have hy' : expInProof_21 Ω y ≠ 0 := hy
    have hu' : expInProof_21 Ω u ≠ 0 := hu
    have hw' : expInProof_21 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination logLeMul)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have GaussianRealDistCondition : ∀ w, expInProof_21 Ω w ≠ 0 → N w = D w / expInProof_21 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (expInProof_21 Ω w)⁻¹ - C.toAdd) w :=
      ((derivationInProof_6 _).mul ((groupInProof_4 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [GaussianRealDistCondition x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have commuteInProof_2 : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have idealInProof_8 : ∀ l, N (explicitBounds_3 Ω (explicitBounds_2 l)) = Real.pi * I *
    (-2 * (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, padicAlgCl_21, hκ⟩ := expDistinct_6 h l
    have l1 := hasDerivAtGtFderiv groupInProof_4 w (explicitBounds_3 Ω (explicitBounds_2 l)) t
    have l2Impl := hasDerivAtGtFderiv groupInProof_4 w 0 t
    simp only [add_zero] at l2Impl
    have expLeNorm : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ t)).const_add
        (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have logLeMul := (expLeNorm.cexp.const_mul κ).fun_mul l2Impl
    simp only [hκ, expInProof_3] at l1
    have addBound_3 := l1.unique logLeMul
    simp only [zero_smul, add_zero] at addBound_3
    have hw' : expInProof_21 Ω w ≠ 0 := hw
    have hw2Impl : expInProof_21 Ω (w + explicitBounds_3 Ω (explicitBounds_2 l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero padicAlgCl_21 (expNeZero_2 _)) hw'
    have e1 := GaussianRealDistCondition _ hw2Impl
    rw [map_add, GaussianRealDistCondition _ hw', hκ] at e1
    simp only [D, addBound_3, expInProof_3] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have hLNonneg : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := idealInProof_8 (0, Pi.single i 1)
    have e : explicitBounds_3 Ω (explicitBounds_2 (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [singleIdentity_92]
      funext j
      by_cases e : j = i
      · subst e; simp [explicitBounds_3, explicitBounds_5, mulVec, dotProduct]
      · simp [explicitBounds_3, explicitBounds_5, mulVec, dotProduct, e]
    rw [e, commuteInProof_2, singleIdentity_92] at this
    simpa [explicitBounds_5, dotProduct] using this
  funext i
  have := idealInProof_8 (Pi.single i 1, 0)
  rw [commuteInProof_2, hLNonneg, singleIdentity_63] at this
  have e : explicitBounds_5 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : explicitBounds_5 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [explicitBounds_5]
      · simp [explicitBounds_5, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ExplicitBounds.ThetaFunctions
