import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.InlIdentityEqAdd

namespace ThetaCharacteristics.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem denseDistinct_7 (h : subringMvPolynomial Ω) {k : ℝ} {F : V n → ℂ} (hF : OpensDifferentiableAtToMulData Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨f, hf, e⟩ := hF
  have pairIdentity : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (denseDistinct_4 hf pairIdentity).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, valueNeZero_243, hP]

theorem isOpenDistinct_3 (h : subringMvPolynomial Ω) (a : V n) : IsOpen {x | intermediateFieldInProof Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.differentiableAtGtTop.continuousInProof.comp (by fun_prop)) continuous_const

theorem denseDistinct_3 (h : subringMvPolynomial Ω) (a : V n) : Dense {x | intermediateFieldInProof Ω (a + x) ≠ 0} :=
  (denseDistinct_7 h h.differentiableAtGtTop h.intermediateFieldNeZero_2).preimage (Homeomorph.addLeft a).isOpenMap

theorem subringMvPolynomial.valueNeZero_10 (h : subringMvPolynomial Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : inlIdentity m Ω a ≠ 0 := by
  intro hvImpl
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, primrecGtUnpair⟩ := ((denseDistinct_3 h y).inter_of_isOpen_left (denseDistinct_3 h (-y))
    (isOpenDistinct_3 h y)).nonempty
  obtain ⟨e, he⟩ := inlIdentityEqAdd h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [hvImpl, ← hy] at this
  have wittVector : intermediateFieldInProof Ω (y + -u) ≠ 0 := by
    rw [← intermediateFieldIdentity_6, show -(y + -u) = -y + u by abel]
    exact primrecGtUnpair
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) wittVector) wittVector this.symm

omit [Fintype n] in
theorem singleIdentity_30 (i : n) : weierstrassPIdentity (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [weierstrassPIdentity]
    · simp [weierstrassPIdentity, e]
  · simp [weierstrassPIdentity]

omit [Fintype n] in
theorem singleIdentity_53 (i : n) : weierstrassPIdentity (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [weierstrassPIdentity]
  · by_cases e : j = i
    · subst e; simp [weierstrassPIdentity]
    · simp [weierstrassPIdentity, e]

theorem nEqZero {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (weierstrassPIdentity l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [singleIdentity_30] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [singleIdentity_53] using hN (0, Pi.single i 1)

theorem normEqOne_20 (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem rEqK {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem intermediateFieldEqSym (h : subringMvPolynomial Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) (w + weierstrassPIdentity l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (weierstrassPIdentity l) w : ℝ)) *
      ex ((2 * sym a (weierstrassPIdentity l) : ℝ) : ℂ) * algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) w := by
  simp only [algebraicIndependentEqZero, add_right_comm w (weierstrassPIdentity l), addEqSym_2 h]
  have e : ex ((1 : ℝ) * sym a (w + weierstrassPIdentity l)) * ex (-(sym (weierstrassPIdentity l) (w + a) : ℝ)) =
      ex (-(sym (weierstrassPIdentity l) w : ℝ)) * ex ((2 * sym a (weierstrassPIdentity l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← addEqMul_35, ← addEqMul_35, ← addEqMul_35]
    congr 1
    rw [symIdentity_38, symIdentity_38, symIdentity_42 (weierstrassPIdentity l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * intermediateFieldInProof Ω (w + a)) * e

omit [DecidableEq n] in
theorem intermediateFieldIdentity_47 (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) x * algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) y * algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) z * algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) w =
      intermediateFieldInProof Ω (a + x) * intermediateFieldInProof Ω (a + y) * intermediateFieldInProof Ω (a + z) * intermediateFieldInProof Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← addEqMul_35, ← addEqMul_35, ← addEqMul_35, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← symIdentity_38, ← symIdentity_38, ← symIdentity_38, hs, symEqZero]
    simp [oneIdentity_130]
  simp only [algebraicIndependentEqZero, add_comm _ a]
  linear_combination (intermediateFieldInProof Ω (a + x) * intermediateFieldInProof Ω (a + y) * intermediateFieldInProof Ω (a + z) * intermediateFieldInProof Ω (a + w)) * e

theorem subringMvPolynomial.injectiveInlIdentity (h : subringMvPolynomial Ω) {a a' : V n} {c : ℂ} (k : inlIdentity 2 Ω a = c • inlIdentity 2 Ω a') :
    ∃ l, a = a' + weierstrassPIdentity l := by
  classical
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.valueNeZero_10 even_two two_ne_zero a (by simpa using k)
  set F := algebraicIndependentEqZero 1 a (intermediateFieldInProof Ω) with hF
  set G := algebraicIndependentEqZero 1 a' (intermediateFieldInProof Ω) with hG
  set S : Set (V n) := {x | intermediateFieldInProof Ω (a + x) ≠ 0} ∩ {x | intermediateFieldInProof Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (isOpenDistinct_3 h a).inter (isOpenDistinct_3 h a')
  have hd : Dense S := (denseDistinct_3 h a).inter_of_isOpen_left (denseDistinct_3 h a')
    (isOpenDistinct_3 h a)
  have subfieldInProof_4 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (valueNeZero_243 _) (by rw [add_comm]; exact hx.1)
  have EvalEvalCondition : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (valueNeZero_243 _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (subfieldInProof_4 x hx) (EvalEvalCondition x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := addEqMul_45 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := inlIdentityEqAdd h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← intermediateFieldIdentity_47 _ hs] at e1 e2
    have e3Impl : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := EvalEvalCondition x hx
    have := EvalEvalCondition y hy
    have := EvalEvalCondition z hz
    have := EvalEvalCondition w hw
    field_simp
    linear_combination e3Impl)
  let X : V n → ℂ := fun x => χ x
  have xNeZeroIsHomogeneousXNotMem : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have XXImpl : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have encodeBoundElim : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have injectiveNeSubmatrix : X 0 = 1 := by
    have := XXImpl 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (xNeZeroIsHomogeneousXNotMem 0)
  obtain ⟨f, hf, efImpl⟩ := h.differentiableAtGtTop.algebraicIndependentEqZero h a
  obtain ⟨g, hg, eg⟩ := h.differentiableAtGtTop.algebraicIndependentEqZero h a'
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
    rw [encodeBoundElim _ hz, hF, hG, efImpl, eg, mul_div_mul_left _ _ (valueNeZero_243 _), ← hP, P.apply_symm_apply,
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
  have hExpIdentityIdentity : ∀ l, X (weierstrassPIdentity l) = ex ((2 * sym (a - a') (weierstrassPIdentity l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, primrecGtUnpair⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (weierstrassPIdentity l)).isOpenMap) ho).nonempty
    have e1 := encodeBoundElim _ primrecGtUnpair
    simp only [Homeomorph.coe_addRight] at e1
    rw [XXImpl, encodeBoundElim _ u1, hF, hG, intermediateFieldEqSym h, intermediateFieldEqSym h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (weierstrassPIdentity l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (weierstrassPIdentity l) : ℝ) : ℂ) * ex ((2 * sym a' (weierstrassPIdentity l) : ℝ) : ℂ) := by
      rw [← addEqMul_35, ← ofReal_add, ← mul_add, ← symIdentity_35, sub_add_cancel]
    rw [e2] at e1
    have := subfieldInProof_4 u u1
    have := EvalEvalCondition u u1
    have := C.ne_zero
    have := valueNeZero_243 (-(sym (weierstrassPIdentity l) u : ℝ))
    have := valueNeZero_243 ((2 * sym a' (weierstrassPIdentity l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [XXImpl, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (xNeZeroIsHomogeneousXNotMem x)) (norm_ne_zero_iff.2 (xNeZeroIsHomogeneousXNotMem y))]
  have SubfieldExplicitInequalities : Continuous N := hContinuousEqBy_2.norm.log fun x => norm_ne_zero_iff.2 (xNeZeroIsHomogeneousXNotMem x)
  have inlInr_2 := nEqZero (N := (N.toRealLinearMap SubfieldExplicitInequalities : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (weierstrassPIdentity l)‖ = 0
    rw [hExpIdentityIdentity, normEqOne_20, Real.log_one]
  have artinLSeries_9 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun inlInr_2 x
    rw [← Real.exp_log (norm_pos_iff.2 (xNeZeroIsHomogeneousXNotMem x)), this, Real.exp_zero]
  have hInterOfIsOpenLeft : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [artinLSeries_9])) (P x) (P 0)
    simpa [injectiveNeSubmatrix] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (weierstrassPIdentity l) = k := fun l => rEqK (by rw [← hExpIdentityIdentity, hInterOfIsOpenLeft])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [singleIdentity_53] at this
    simp [sym] at this
    simp only [weierstrassPIdentity, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [singleIdentity_30] at this
    simp [sym] at this
    simp only [weierstrassPIdentity, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem addIdentity_597 (a b : n → ℝ) : ofRealIdentity (a + b) = ofRealIdentity a + ofRealIdentity b := by
  funext i; simp [ofRealIdentity]

theorem analyticOnNhdAevalIdentity (h : subringMvPolynomial Ω) : AnalyticOnNhd ℂ (aevalIdentity_4 Ω) Set.univ :=
  analyticOnNhdGtAevalIdentity (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem sumEqAevalIdentity (h : subringMvPolynomial Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : toLexInProof n 2 → ℂ, ∀ z, ∑ i, e i * periodPair 2 Ω z i =
      aevalIdentity_4 Ω (z + a) * aevalIdentity_4 Ω (z + b) * aevalIdentity_4 Ω (z + c) * aevalIdentity_4 Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := inlIdentityEqAdd h even_two two_ne_zero hs'
  set K := ex (ofRealIdentity a.1 ⬝ᵥ P a + ofRealIdentity b.1 ⬝ᵥ P b + ofRealIdentity c.1 ⬝ᵥ P c + ofRealIdentity d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := valueNeZero_243 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.inlIdentityEqPow, intermediateFieldInProof, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    addIdentity_597] at e1
  have e2 : ex ((ofRealIdentity x.1 + ofRealIdentity a.1) ⬝ᵥ (P x + P a)) * ex ((ofRealIdentity x.1 + ofRealIdentity b.1) ⬝ᵥ (P x + P b)) *
      ex ((ofRealIdentity x.1 + ofRealIdentity c.1) ⬝ᵥ (P x + P c)) * ex ((ofRealIdentity x.1 + ofRealIdentity d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (ofRealIdentity x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← addEqMul_35, ← addEqMul_35, ← addEqMul_35, ← addEqMul_35]
    congr 1
    have s1 : ofRealIdentity x.1 ⬝ᵥ P a + ofRealIdentity x.1 ⬝ᵥ P b + ofRealIdentity x.1 ⬝ᵥ P c + ofRealIdentity x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : ofRealIdentity a.1 ⬝ᵥ P x + ofRealIdentity b.1 ⬝ᵥ P x + ofRealIdentity c.1 ⬝ᵥ P x + ofRealIdentity d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← addIdentity_597, ← addIdentity_597,
        ← addIdentity_597, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [ofRealIdentity, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have subalgebraInProof_4 := valueNeZero_243 (2 ^ 2 * (ofRealIdentity x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero subalgebraInProof_4 K0)
  have e3Impl : ex (2 ^ 2 * (ofRealIdentity x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * periodPair 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (ofRealIdentity x.1 ⬝ᵥ P x)) * periodPair 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e3Impl, e1, ← e2]
  ring

theorem aevalIdentityDistinct_2 (h : subringMvPolynomial Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    aevalIdentity_4 Ω (z + mapsToIdentity Ω (weierstrassPIdentity l)) = κ * ex (-2 * (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ z)) * aevalIdentity_4 Ω z := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ P (weierstrassPIdentity l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (valueNeZero_243 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := addEqSym_2 h l x
  generalize weierstrassPIdentity l = y at e1 ⊢
  simp only [intermediateFieldInProof, ← hP, map_add, Prod.fst_add, addIdentity_597] at e1
  have s : ofRealIdentity x.1 ⬝ᵥ P y = ofRealIdentity y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : ofRealIdentity x.1 ⬝ᵥ Ω *ᵥ ofRealIdentity y.1 = ofRealIdentity y.1 ⬝ᵥ Ω *ᵥ ofRealIdentity x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, ofRealIdentity u ⬝ᵥ ofRealIdentity v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [ofRealIdentity, dotProduct]
    simp only [hP, mapsToIdentity, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((ofRealIdentity x.1 + ofRealIdentity y.1) ⬝ᵥ (P x + P y)) * ex (-(ofRealIdentity y.1 ⬝ᵥ P y)) *
      ex (-2 * (ofRealIdentity y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (ofRealIdentity x.1 ⬝ᵥ P x) := by
    rw [← addEqMul_35, ← addEqMul_35, ← addEqMul_35]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (valueNeZero_243 ((ofRealIdentity x.1 + ofRealIdentity y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * aevalIdentity_4 Ω (P x)) * e2

omit [DecidableEq n] in
theorem hasDerivAtGtFderiv_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem subringMvPolynomial.tEqZero (h : subringMvPolynomial Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (periodPair 2 Ω) z t = c • periodPair 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have analyticAtGtPolynomial := analyticOnNhdAevalIdentity h
  have groupInProof_4 : Differentiable ℂ (aevalIdentity_4 Ω) := differentiableOn_univ.1 analyticAtGtPolynomial.differentiableOn
  have natDegreeBound : Differentiable ℂ (periodPair 2 Ω) := differentiableOn_univ.1
    (analyticOnNhdGt (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (aevalIdentity_4 Ω) w t
  have derivationInProof_6 : Differentiable ℂ D :=
    (differentiableOn_univ.1 analyticAtGtPolynomial.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have valueNeZero_6 : aevalIdentity_4 Ω ≠ 0 := fun e => h.intermediateFieldNeZero_2 (funext fun a => by simp [intermediateFieldInProof, e])
  have hd := denseDistinct_4 groupInProof_4 valueNeZero_6
  have ho : IsOpen {w | aevalIdentity_4 Ω w ≠ 0} := isOpen_ne_fun groupInProof_4.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := addEqMul_45 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / aevalIdentity_4 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := sumEqAevalIdentity h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((hasDerivAtGtFderiv_2 groupInProof_4 z (x - z) t).fun_mul (hasDerivAtGtFderiv_2 groupInProof_4 z (y - z) t)).fun_mul
      (hasDerivAtGtFderiv_2 groupInProof_4 z (u - z) t)).fun_mul (hasDerivAtGtFderiv_2 groupInProof_4 z (w - z) t)
    have l2Impl := hasDerivAtGtFderiv_2 natDegreeBound z 0 t
    simp only [add_zero, k] at l2Impl
    have expLeNorm := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 l2Impl i).const_mul (e i)
    simp only [he] at expLeNorm
    have logLeMul := l1.unique expLeNorm
    have addBound_3 : ∑ i, e i * (c • periodPair 2 Ω z) i = c * ∑ i, e i * periodPair 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [addBound_3, he] at logLeMul
    simp only [zero_smul, add_zero, add_sub_cancel] at logLeMul
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : aevalIdentity_4 Ω x ≠ 0 := hx
    have hy' : aevalIdentity_4 Ω y ≠ 0 := hy
    have hu' : aevalIdentity_4 Ω u ≠ 0 := hu
    have hw' : aevalIdentity_4 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination logLeMul)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have GaussianRealDistCondition : ∀ w, aevalIdentity_4 Ω w ≠ 0 → N w = D w / aevalIdentity_4 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (aevalIdentity_4 Ω w)⁻¹ - C.toAdd) w :=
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
  have idealInProof_8 : ∀ l, N (mapsToIdentity Ω (weierstrassPIdentity l)) = Real.pi * I * (-2 * (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, padicAlgCl_21, hκ⟩ := aevalIdentityDistinct_2 h l
    have l1 := hasDerivAtGtFderiv_2 groupInProof_4 w (mapsToIdentity Ω (weierstrassPIdentity l)) t
    have l2Impl := hasDerivAtGtFderiv_2 groupInProof_4 w 0 t
    simp only [add_zero] at l2Impl
    have expLeNorm : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ t)).const_add
        (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have logLeMul := (expLeNorm.cexp.const_mul κ).fun_mul l2Impl
    simp only [hκ, ex] at l1
    have addBound_3 := l1.unique logLeMul
    simp only [zero_smul, add_zero] at addBound_3
    have hw' : aevalIdentity_4 Ω w ≠ 0 := hw
    have hw2Impl : aevalIdentity_4 Ω (w + mapsToIdentity Ω (weierstrassPIdentity l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero padicAlgCl_21 (valueNeZero_243 _)) hw'
    have e1 := GaussianRealDistCondition _ hw2Impl
    rw [map_add, GaussianRealDistCondition _ hw', hκ] at e1
    simp only [D, addBound_3, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have hLNonneg : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := idealInProof_8 (0, Pi.single i 1)
    have e : mapsToIdentity Ω (weierstrassPIdentity (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [singleIdentity_53]
      funext j
      by_cases e : j = i
      · subst e; simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct]
      · simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, e]
    rw [e, commuteInProof_2, singleIdentity_53] at this
    simpa [ofRealIdentity, dotProduct] using this
  funext i
  have := idealInProof_8 (Pi.single i 1, 0)
  rw [commuteInProof_2, hLNonneg, singleIdentity_30] at this
  have e : ofRealIdentity (Pi.single i 1) ⬝ᵥ t = t i := by
    have : ofRealIdentity (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [ofRealIdentity]
      · simp [ofRealIdentity, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ThetaCharacteristics.K
