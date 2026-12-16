import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.EventuallyEqOfMemInterSelfTheory
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open AutomorphicForms (StarCastGtCondition)
variable {D : Dt} {K : HasDerivAtCondition D} {k r : ℕ} {θ θ' θ₁ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {f f' φ φ' : DerivationMatrixCondition D} {c d : numberFieldHeight D} {g : FlipCondition D.n ℝ}
  {x x' : MatrixMvPolynomialCondition D.n ℝ} {S T : Set (MatrixMvPolynomialCondition D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem logHeightBound (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem linearIndependentIdentity {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem submoduleInProof_526 (a : submoduleInProof_28 D S) (b : submoduleInProof_28 D T) : submoduleInProof_28 D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem submoduleInProof_117 : submoduleInProof_28 D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem transLeIdealSubset {s t : ℝ} (h : s ≤ t) : fromBlocksIdentity D x s ⊆ fromBlocksIdentity D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem idealIdentity_61 (a : StarCastGtCondition D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : idealInProof D g k f =ᶠ[𝓝[D.X] x] idealInProof D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.castGt (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def SubringLamCondition : Prop := ∀ x ∈ S, ∃ d, RelativeInequalityAt K k θ θ' σ x d

variable (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixIdentityEqToP : LamBijectiveCondition) (ofRealIdentity : ToRCondition) (vanishingIdealEqIdeal_2 : DifferentiableAnalyticOnNhdCondition) (rk : ProConditionIdealCondition) (natDegreeEqQ : ProConditionSubmoduleCondition) (boundedDegreePolynomial : ContractibleSpaceIsPreconnected) (b2Impl : SubmoduleContractibleSpaceCondition)
include cn in
theorem overEqLift (a : StarCastGtCondition D g) : EqOn (idealInProof D g⁻¹ k (idealInProof D g k f)) f D.X := fun y hy => by
  rw [GaloisActionOnPoints.K.idealIdentity_13 cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, GaloisActionOnPoints.K.subMemIdeal cn hy]
include cn in
theorem bMemV (B : BsImpl 3 k θ) (i : Fin r) : CardMonoCondition D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.castGt · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.idealIdentity_7 cn h) y.2).1)⟩
include cn in
theorem castGtLeC (G : FlipCondition D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.castGt G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : MatrixMvPolynomialCondition D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul AutomorphicForms.P.continuousInProof_5).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem idealMatrix_2 (K : HasDerivAtCondition D) (B : BsImpl 3 k θ) {w : ℕ} (e : k ∣ w) (h : CardMonoCondition D w f) {a : FlipCondition D.n ℚ} (q : SubsemiringDepSubringCondition D a) : CardMonoCondition D w (idealInProof D (matrixInProof_4 a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include natDegreeEqQ in
theorem lift (B : BsImpl 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → DerivationMatrixCondition D) (o : submoduleInProof_28 D S) (t : ContractibleSpace S)
    (a : SubringLamCondition K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.idealInProof_4 c k θ θ') (h : ∀ i, k ∣ w i ∧ CardMonoCondition D (w i) (F i)) : ∃ F' : ι → DerivationMatrixCondition D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, RelativeInequalityAt K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact natDegreeEqQ D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include matrixIdentityEqToP
theorem submoduleEqM (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((matrixIdentityEqToP D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem differentiableAtGtTop (h : K.J d k f f') : AnalyticAtCondition_2 D f' d.y' := ((matrixIdentityEqToP D K d).2.2.2.1 k f f' h).2.1
theorem symInProof (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((submoduleEqM matrixIdentityEqToP ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem mvPolynomialInProof_22 (h : K.J d k f f') (o : submoduleInProof_28 D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (submoduleEqM matrixIdentityEqToP h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem RelativeInequalityAt.continuousAtGt (h : RelativeInequalityAt K k θ θ' σ x d) (o : submoduleInProof_28 D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : RelativeInequalityAt K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => mvPolynomialInProof_22 matrixIdentityEqToP (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem SubringLamCondition.differentiableAtGtTop (a : SubringLamCondition K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, AnalyticAtCondition_2 D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ EventuallyEqOfMemInterSelfTheory.differentiableAtGtTop matrixIdentityEqToP (e.2.2 i)
include vanishingIdealEqIdeal_2 in
theorem eqOnInProof_6 (o : submoduleInProof_28 D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : SubringLamCondition K k θ θ' S σ) (b : SubringLamCondition K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (vanishingIdealEqIdeal_2 D _).2.2 _ _ o p (fun y u => ⟨a.differentiableAtGtTop matrixIdentityEqToP i y u.1, b.differentiableAtGtTop matrixIdentityEqToP i y u.2⟩) x m (e i) z
include rk in
theorem int (B : BsImpl 3 k θ) {j : ℕ} (h : CardMonoCondition D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', RelativeInequalityAt K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ AutomorphicForms.P.mvPolynomialEqSum
  obtain ⟨C, c0, hC⟩ := logHeightBound _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn ofRealIdentity
theorem algebraicIndependentEqZero (a : StarCastGtCondition D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : numberFieldHeight D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (idealInProof D g k f) (idealInProof D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : numberFieldHeight D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, AnalyticAtCondition_2 D f (g *ᵥ x) → K.J e k (idealInProof D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, e3Impl, e4, e5⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.2.2.2 _ (AutomorphicForms.G.StarCastGtCondition.c a) x m _ (t x m)
      refine ⟨e, e1, e2, e3Impl, fun k f h => (((matrixIdentityEqToP D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨e3Impl ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [e5, one_pow, one_smul, e4, isHomogeneousEqEval_3, (ofRealIdentity D K _ (AutomorphicForms.G.StarCastGtCondition.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, p3Impl, primrecGtPair⟩ := u x m
  obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := u x' m'
  obtain ⟨q', s1, s2, s3Impl, -, -, s4Impl⟩ := (matrixIdentityEqToP D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, gLePow⟩ := (matrixIdentityEqToP D K p).2.2.2.2.2.2.2.1 d (e.symm.trans p3Impl.symm)
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, -, -, -, submoduleInProof_20⟩ := (matrixIdentityEqToP D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, q3Impl, v3, e'])
  exact ⟨w, by rw [w1Impl, v1, s1, p1, q1Impl]; rfl, by rw [w2Impl, v2, p2], by rw [submoduleExpSym, s3Impl, q2Impl], fun k f f' h =>
    submoduleInProof_20 _ _ _ _ (gLePow _ _ _ _ (primrecGtPair k f (e ▸ ((matrixIdentityEqToP D K d).2.2.2.1 k f f' h).1)) h) ((s4Impl _ _ _).1 (q4Impl k f' (e' ▸ differentiableAtGtTop matrixIdentityEqToP h)))⟩
theorem lamGt_3 (a : StarCastGtCondition D g) (d : numberFieldHeight D) : ∃ d' : numberFieldHeight D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (idealInProof D g k f) f' → K.J d' k f (idealInProof D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (algebraicIndependentEqZero cn matrixIdentityEqToP ofRealIdentity ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => symInProof matrixIdentityEqToP (e.2.2.2 k _ _ h) (overEqLift cn a)⟩
theorem hslImpl (a : StarCastGtCondition D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : AnalyticAtCondition_2 D (idealInProof D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := algebraicIndependentEqZero (K := K) (d := d) cn matrixIdentityEqToP ofRealIdentity a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact differentiableAtGtTop matrixIdentityEqToP (t _ _ _ h)
include vanishingIdealEqIdeal_2 rk natDegreeEqQ boundedDegreePolynomial b2Impl
theorem polynomialIdentity_2 (B : BsImpl 3 k θ) {ρ : ℝ} {𝒜 : Set (FlipCondition D.n ℚ)} (n : D.n < ρ) (singleMembership : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.idealInProof_4 c k θ θ')
    (A : ∀ a ∈ 𝒜, SubsemiringDepSubringCondition D a ∧ matrixInProof_4 a *ᵥ c.y' ∈ fromBlocksIdentity D c.y' ρ ∧ K.idealInProof_4 c k (idealMatrix D a k θ) (idealMatrix D a k θ')) (o : SubringLamCondition K k θ θ' (fromBlocksIdentity D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (fromBlocksIdentity D c.y' ρ) ∧ SubringLamCondition K k θ θ₂ (⋃ a ∈ 𝒜, (matrixInProof_4 a).mulVec '' fromBlocksIdentity D c.y' ρ) c.σ := by
  have := singleMembership.to_subtype
  have p := c.ok.2.1
  obtain ⟨oneMemPow, powBoundInProof, oneBound, -, mulBoundInProof_4, -⟩ := b2Impl D _ p ρ
  have aevalMemSubmodule := fun a : 𝒜 => GaloisActionOnPoints.K.comapIdentity_6 (A a a.2).1.1
  have op := fun a : 𝒜 => b2Impl D _ ((aevalMemSubmodule a).2 _ p) ρ
  obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := lift natDegreeEqQ B (fun _ : 𝒜 × Fin r => k) (fun t => idealInProof D (matrixInProof_4 t.1.1) k (θ · t.2)) oneMemPow (powBoundInProof n).2 o (powBoundInProof n).1 j
    fun t => ⟨dvd_rfl, idealMatrix_2 rk K B dvd_rfl (bMemV cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, SubringLamCondition K k θ (fun x i => idealInProof D (matrixInProof_4 a.1)⁻¹ k (φ (a, i)) x) (fromBlocksIdentity D (matrixInProof_4 a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (oneBound _ (aevalMemSubmodule a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := mvPolynomialInProof_1022 y q
    obtain ⟨e, e1, -, e2, e3Impl⟩ := lamGt_3 (K := K) cn matrixIdentityEqToP ofRealIdentity (aevalMemSubmodule a) d
    exact ⟨e, e1.trans d1, e2, fun i => e3Impl _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => eqOnInProof_6 matrixIdentityEqToP vanishingIdealEqIdeal_2 (submoduleInProof_526 (op a).1 oneMemPow) ((boundedDegreePolynomial D _ ((aevalMemSubmodule a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (idealIdentity_61 ((cn D).2.1 _ (aevalMemSubmodule a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (aevalMemSubmodule a).1.1, one_mulVec]
      exact (submoduleEqM matrixIdentityEqToP (mvPolynomialAeval_74 (a, i))).1 ((A a a.2).2.2 i))).trans ((overEqLift cn (aevalMemSubmodule a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (mulBoundInProof_4 _ ((aevalMemSubmodule a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (submoduleInProof_526 (op a).1 oneMemPow _ ⟨pm a, (powBoundInProof n).1⟩).2
  obtain ⟨ψ, e⟩ := linearIndependentIdentity fun a b : 𝒜 => eqOnInProof_6 matrixIdentityEqToP vanishingIdealEqIdeal_2 (submoduleInProof_526 (op a).1 (op b).1) ((boundedDegreePolynomial D _ ((aevalMemSubmodule a).2 _ p)).2.2.1 _ ((aevalMemSubmodule b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ fromBlocksIdentity D (matrixInProof_4 (1 : FlipCondition D.n ℚ) *ᵥ c.y') ρ := by rwa [L.matrixEqOne, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (oneBound _ (aevalMemSubmodule ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => RelativeInequalityAt.continuousAtGt matrixIdentityEqToP z (op _).1 this (e ⟨a, q⟩)

theorem expBound_6 : ProConditionIdealCondition_2 := fun D K k r θ B c θ' r₀ l 𝒜 n l1 singleMembership one j A comapIffValuation o => by
  have p := c.ok.2.1
  have tendstoGtAtTop : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left tendstoGtAtTop.le (one_le_pow₀ l1.le)
  have op := fun ρ => (b2Impl D _ p ρ).1
  have p0 := ((b2Impl D _ p r₀).2.1 n).1
  have aevalMemSubmodule := fun a q => GaloisActionOnPoints.K.comapIdentity_6 (A a q).1.1
  have jjImpl : ∀ {θ₁}, EqOn θ₁ θ' (fromBlocksIdentity D c.y' r₀) → K.idealInProof_4 c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.idealInProof_4 c k (idealMatrix D a k θ) (idealMatrix D a k θ₁) := fun e =>
    ⟨(RelativeInequalityAt.continuousAtGt matrixIdentityEqToP ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (submoduleEqM matrixIdentityEqToP ((A a q).2.2 i)).2 (idealIdentity_61 (aevalMemSubmodule a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (fromBlocksIdentity D c.y' r₀) ∧ SubringLamCondition K k θ θ₁ (fromBlocksIdentity D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := polynomialIdentity_2 cn matrixIdentityEqToP ofRealIdentity vanishingIdealEqIdeal_2 rk natDegreeEqQ boundedDegreePolynomial b2Impl B (n.trans_le (le m)) singleMembership one (jjImpl a).1
        (fun x q => ⟨(A x q).1, transLeIdealSubset (le m) (A x q).2.1, (jjImpl a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (transLeIdealSubset (le m))).trans a, fun x q => v x (comapIffValuation _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := linearIndependentIdentity fun a b => eqOnInProof_6 matrixIdentityEqToP vanishingIdealEqIdeal_2 (submoduleInProof_526 (op _) (op _)) (by
    have := (boundedDegreePolynomial D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : fromBlocksIdentity D _ _ = fromBlocksIdentity D _ _ ∩ fromBlocksIdentity D _ _) ▸ this)
    (t2 a) (t2 b) ⟨transLeIdealSubset (le a) p0, transLeIdealSubset (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (b2Impl D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ fromBlocksIdentity D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, transLeIdealSubset (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le tendstoGtAtTop.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ tendstoGtAtTop.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : SubringLamCondition K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => RelativeInequalityAt.continuousAtGt matrixIdentityEqToP u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (fromBlocksIdentity D c.y' r₀) := ((e 0).mono (transLeIdealSubset (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (matrixInProof_4 a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite singleMembership).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have submoduleInProof_2 := idealMatrix_2 rk K B dvd_rfl (bMemV cn B i) (A a q).1
    obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := lift natDegreeEqQ B (fun _ : Unit => k) _ submoduleInProof_117 (boundedDegreePolynomial D _ p).2.1 ok p (jjImpl e0).1 fun _ => ⟨dvd_rfl, submoduleInProof_2⟩
    have := (vanishingIdealEqIdeal_2 D _).2.2 _ _ submoduleInProof_117 isPreconnected_connectedComponentIn (fun y z => ⟨(mvPolynomialInProof_1022 y z).elim fun d u => u.1.2.1 ▸ differentiableAtGtTop matrixIdentityEqToP (u.2 ()),
      (ok _ ((aevalMemSubmodule a q).2 y z)).elim fun d u => hslImpl cn matrixIdentityEqToP ofRealIdentity (aevalMemSubmodule a q) z u.2.1 (u.2.2 i)⟩) _ p ((submoduleEqM matrixIdentityEqToP (mvPolynomialAeval_74 ())).1 ((jjImpl e0).2 a q i))
    obtain ⟨F, pairIdentity, hF⟩ := int (K := K) (j := 1) matrixIdentityEqToP rk B (by rw [mul_one]; exact submoduleInProof_2) c.σ
    obtain ⟨G, hG⟩ := castGtLeC cn ((matrixInProof_4 a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := mvPolynomialInProof_1022 x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, idealInProof, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (GaloisActionOnPoints.K.castGtDistinct cn (aevalMemSubmodule a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, c3Impl⟩ := (b2Impl D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((vanishingIdealEqIdeal_2 D _).2.1 y (c3Impl z).1 (ok.differentiableAtGtTop matrixIdentityEqToP i y (c3Impl z).1)).1.mono fun _ z => (c3Impl z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have grImpl : ∀ m : ℕ, ∀ y ∈ fromBlocksIdentity D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (comapIffValuation _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (matrixInProof_4 a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(vanishingIdealEqIdeal_2 D _).1.2 (ok.differentiableAtGtTop matrixIdentityEqToP i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((grImpl _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end PureShimura.GaloisActionOnPoints.EventuallyEqOfMemInterSelfTheory
