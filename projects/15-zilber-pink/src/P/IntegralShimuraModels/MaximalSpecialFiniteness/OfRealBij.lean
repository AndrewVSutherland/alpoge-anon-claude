import P.PureShimuraVarieties.DerivativeEstimates.DfFderiv
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace PureShimura.IntegralLieConnections.AlgEquivOfAlgEquivAlgEquivOfAlgTheory
open Matrix Filter Topology Complex SubmonoidConditionCondition
open GaloisActionOnPoints (HasDerivAtCondition AnalyticAtCondition_2 isHomogeneousEqEval_3)
open AutomorphicForms (StarCastGtCondition)
open AutomorphicForms.P (powGtMem)
variable {D : Dt} (K : HasDerivAtCondition D) (h : filterInProof_5) {g : FlipCondition D.n ℝ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem ofRealInProof (a : StarCastGtCondition D g) : N.IsUnitCondition D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sumIdentity_2, L.sumIdentity_2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.matrixMapSmulEq, L.matrixMapSmulEq, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [comapIdentity, c], ← L.comapIdentityEqOfReal, L.comapIdentityEqOfRealHom, L.comapIdentityEqOfRealHom]
  exact congrArg _ this⟩
section
include K h
theorem ofRealIdentity_44 (a : StarCastGtCondition D g) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (hy : y ∈ D.X) : isHomogeneousEqEval_3 D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [isHomogeneousEqEval_3, pow_zero, div_one, (h.ofRealIdentity D K _ (ofRealInProof a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem ofRealIdentity (a : StarCastGtCondition D g) (m : f ∈ D.castGtDet) (hy : y ∈ D.X) : AnalyticAtCondition_2 D (isHomogeneousEqEval_3 D (g.map ofReal) 0 f) y ∧
    ∀ x, K.derivationMvPolynomial 0 x (isHomogeneousEqEval_3 D (g.map ofReal) 0 f) y = isHomogeneousEqEval_3 D (g.map ofReal) 0 (K.derivationMvPolynomial 0 (g.map ofReal *ᵥ x) f) y :=
  (h.ofRealIdentity D K _ (ofRealInProof a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (differentiableAtGtTop h m (a.2 y hy))
theorem ofRealMembership (a : StarCastGtCondition D g) (m : f ∈ D.castGtDet) : isHomogeneousEqEval_3 D (g.map ofReal) 0 f ∈ D.castGtDet := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (ofRealIdentity K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [ofRealIdentity_44 K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem ofRealIdentity_27 (a : StarCastGtCondition D g) (F : R D) (p : D.X) : isHomogeneousEqEval_3 D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (ofRealIdentity_44 K h a _ p.2).trans (polynomialIdentity_16 F ⟨_, a.2 _ p.2⟩)
end
def inrGtEqMatrix (a : StarCastGtCondition D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (coeffIff_2 D).2 ⟨_, ofRealMembership K h a (liftKaehlerDifferentialMemIdeal F), funext (ofRealIdentity_27 K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def valuationLtOne_3 (a : StarCastGtCondition D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (inrGtEqMatrix K h a) (inrGtEqMatrix K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => pEqQ fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => pEqQ fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem derivationIdentity_106 (a : StarCastGtCondition D g) (x : MatrixMvPolynomialCondition D.n ℂ) (F : R D) : derivationInProof_6 K h x (valuationLtOne_3 K h a F) = valuationLtOne_3 K h a (derivationInProof_6 K h (g.map ofReal *ᵥ x) F) :=
  pEqQ fun p => (inrGtEqFderiv h x _ (ofRealMembership K h a (liftKaehlerDifferentialMemIdeal F)) (ofRealIdentity_27 K h a F) p).trans ((fderivIdentity_17 (ofRealMembership K h a (liftKaehlerDifferentialMemIdeal F)) x p.2).symm.trans
    (((ofRealIdentity K h a (liftKaehlerDifferentialMemIdeal F) p.2).2 x).trans (ofRealIdentity_44 K h a _ p.2)))
include h in
theorem wIdentity_54 (w : Fin K.N → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.mvPolynomialEqEval_2 D K).2.1 (1, K.cd y)).2 w)
def submoduleZMod_4 {A : Type} [CommRing A] [Algebra ℂ A] (x : MatrixMvPolynomialCondition D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem submoduleZModIdentity_30 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : MatrixMvPolynomialCondition D.n ℂ) (v : Fin K.N → A) (q) :
    φ (submoduleZMod_4 K x v q) = submoduleZMod_4 K x (φ ∘ v) q := by
  simp only [submoduleZMod_4, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem derivationIdentity_114 (x : MatrixMvPolynomialCondition D.n ℂ) (q : Fin K.N) (p : D.X) : (derivationInProof_6 K h x (dfInProof K q)).1 p = W K x p.1 q := by
  have e : tendstoGtCoeff K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (bijDifferentiableAtMem p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (inrGtEqFderiv h x _ (isBoundedIffForallNormLeMem K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem toPIdentity {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (hvImpl : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := gNeMul_2 a
  have p := hu a (ι G)
  have q := hvImpl a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (valueNeZero_63 n)) (add_left_cancel p).symm
theorem pull (a : StarCastGtCondition D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, submonoidEndRes K h x (π b) = π (submonoidEndRes K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ idealMvPowerSeries D y ↔ b ∈ idealMvPowerSeries D (g *ᵥ y)) ∧ (π b ∈ idealMvPowerSeries D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (valuationLtOne_3 K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (valuationLtOne_3 K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => toPIdentity (u := fun b => submonoidEndRes K h x (π b)) (v := fun b => π (submonoidEndRes K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, derivationIdentity_70, derivationIdentity_70, e, derivationIdentity_106]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, InlCondition y (π b) (valuationLtOne_3 K h a F) (valuationLtOne_3 K h a G) ↔ InlCondition (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ idealMvPowerSeries D y → ∃ F G, InlCondition (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (valuationLtOne_3 K h a).surjective F
    obtain ⟨G, rfl⟩ := (valuationLtOne_3 K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); genMembership_2 ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (aevalEqC ((r F G).2 w)).trans (aevalEqC w).symm⟩
include K h in
theorem vEqZero (N k : ℕ) (inlInr_2 : 0 < N) (onePoint_2 : 3 ∣ N) (mvPolynomialInProof : 0 < k) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ idealMvPowerSeries D y)
    (i : ∀ γ ∈ D.subMembership N, ∀ x ∈ D.X, a ∈ idealMvPowerSeries D x → a ∈ idealMvPowerSeries D (arithmeticAction γ x) → val (arithmeticAction γ x) a = val x a) : ∃ j f g, D.subringInProof_4 N (k * j) f ∧
      D.subringInProof_4 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ idealMvPowerSeries D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have EvalEvalCondition := qNeZero r.2.1
  have inv : ∀ (γ : D.subMembership N) x (hx : x ∈ D.X), lift F (arithmeticAction γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (arithmeticAction γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.canonicalHeights D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero EvalEvalCondition ((map_ne_zero_iff _ (valuationLtOne_3 K h c).injective).2 EvalEvalCondition)) (a := valuationLtOne_3 K h c F * G)
      (c := F * valuationLtOne_3 K h c G) (pEqQ fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : InlCondition p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : InlCondition (arithmeticAction γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((aevalEqC r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (genMembership_2 r₁) (genMembership_2 r₂)).trans (aevalEqC r₁)))))
    rw [polynomialIdentity_16 F ⟨arithmeticAction γ.1 x, c.2 _ hx⟩, polynomialIdentity_16 G ⟨arithmeticAction γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, psImpl⟩ := h.psImpl D N inlInr_2 onePoint_2 y hy
  obtain ⟨E, e, -⟩ := psImpl _ (liftKaehlerDifferentialMemIdeal F)
  obtain ⟨E', e', t, -⟩ := psImpl _ (liftKaehlerDifferentialMemIdeal G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' mvPolynomialInProof).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((polynomialIdentity_16 G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := pEqQ fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (evalIdentity_62 D ⟨x, hx⟩) (mvPolynomialGtBit r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (valueNeZero_63 EvalEvalCondition) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [aevalEqC r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem aevalEqPolynomial {a : M D} {F G : R D} (r : InlCondition y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (submonoidEndRes K h (K.B *ᵥ w) a) := by
  have natStarIdentityGt := differentiableAtInProof_8 (K := K) (liftKaehlerDifferentialMemIdeal F) r.1
  have instLogDetMax := differentiableAtInProof_8 (K := K) (liftKaehlerDifferentialMemIdeal G) r.1
  have e : ∀ F : R D, tendstoGtCoeff K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (bijDifferentiableAtEq r.1).trans (polynomialIdentity_16 F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] tendstoGtCoeff K (lift F) * (·⁻¹) ∘ tendstoGtCoeff K (lift G) := by
    filter_upwards [instLogDetMax.continuousAt.eventually_ne n, K.op.1.mem_nhds (bijDifferentiableAtMem r.1)] with u z hu
    have l := fun F : R D => polynomialIdentity_16 F ⟨_, (K.bij.1 u hu).1⟩
    exact (aevalEqC ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (natStarIdentityGt.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ instLogDetMax.hasFDerivAt)).fderiv, aevalEqC (inlConditionDerivation h _ r)]
  simp only [map_sub, map_mul, evalIdentityIdentity_29, derivationEqFderiv, wIdentity_54 K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem subMemSubmodule (x : MatrixMvPolynomialCondition D.n ℂ) (a : M D) : submonoidEndRes K h x a = ∑ q, submonoidEndRes K h x (ι (dfInProof K q)) * submonoidEndRes K h (K.Bᵀ q) a :=
  toPIdentity (u := submonoidEndRes K h x) (v := fun a => ∑ q, submonoidEndRes K h x (ι (dfInProof K q)) * submonoidEndRes K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [derivationIdentity_70, ← map_mul, ← map_sum]
    refine congrArg _ (pEqQ fun p => ?_)
    rw [← evalIdentityIdentity_29 p (∑ _, _), map_sum, derivationEqFderiv, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, evalIdentityIdentity_29, evalIdentityIdentity_29, derivationIdentity_114, derivationEqFderiv, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, wIdentity_54 K h,
      map_smul, smul_eq_mul]) a
theorem nodeInProof (x : MatrixMvPolynomialCondition D.n ℂ) (q : Fin K.N) : submonoidEndRes K h x (ι (dfInProof K q)) = submoduleZMod_4 K x (fun q => ι (dfInProof K q)) q := by
  rw [derivationIdentity_70, show derivationInProof_6 K h x (dfInProof K q) = submoduleZMod_4 K x (dfInProof K) q from pEqQ fun p => (derivationIdentity_114 K h x q p).trans (Eq.trans (by
    rw [W, Dt.e2, L.matrixMapNegEq, neg_sq, ← sub_eq_add_neg]; rfl) (submoduleZModIdentity_30 K (evalIdentity_62 D p) x (dfInProof K) q).symm)]
  exact submoduleZModIdentity_30 K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (dfInProof K) q
omit [IsDomain (R D)]
theorem subringInProof_159 (it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (mvPolynomialEqEval_2 : GaloisActionOnPoints.ModelHeightCondition) (ofRealIdentity : GaloisActionOnPoints.ToRCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (psImpl : AutomorphicForms.submoduleInProof_10) : IntegralLieConnections.SubmonoidConditionCondition := fun D K =>
  have h : filterInProof_5 := ⟨it, mvPolynomialEqEval_2, ofRealIdentity, cn, psImpl⟩
  have : IsDomain (R D) := SubmonoidConditionCondition.mvPolynomialEqAdjoin h
  ⟨{ M := M D, O := idealMvPowerSeries D, val := val, ξ := submonoidEndRes K h, v := fun q => ι (dfInProof K q), colIdentity := subIdentity_126 h, ch := subMemSubmodule K h
     nodeInProof := fun x => funext fun q => (nodeInProof K h x q).trans (by rw [submoduleZMod_4, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, genMembershipInlConditionMem hy, bNeMul_2 hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨fderivIdentityMulNonsingInv_2 r, fun x => genMembership_2 (inlConditionDerivation h x r), (mvPolynomialIdentity_38 K r).mono fun _ ⟨_, e, _⟩ => genMembership_2 e, selfOfNhdsWithinPolynomialIdentity h K r, valueEqZero_83 h K r, aevalEqPolynomial K h r⟩⟩
     pull := fun _ => pull K h, isHomogeneousEqEval := fun f a g b => mulIdentity_855 f g a b, vEqZero := vEqZero K h }⟩
end PureShimura.IntegralLieConnections.AlgEquivOfAlgEquivAlgEquivOfAlgTheory
