import P.PureShimuraVarieties.ShimuraDatumOperations.MkMulMkFromBlocksApply
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.RelAevalAllRelData
open Matrix PureShimura.L MvPolynomial
variable {D D' : Dt}

theorem comapIdentityEqElimBound {n n' : ℕ} (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : comapIdentity (elimBound_2 x x') = elimBound_2 (comapIdentity x) (comapIdentity x') := elimBoundIdentity_5 x x' fun t : ℝ => (t : ℂ)
theorem elimBoundIdentity_13 {n n' : ℕ} (c : ℂ) (x : MatrixMvPolynomialCondition n ℂ) (x' : MatrixMvPolynomialCondition n' ℂ) : c • elimBound_2 x x' = elimBound_2 (c • x) (c • x') := ((toFunElimBound ℂ).map_smul c (x, x')).symm
theorem invEqLeftInvMapMulEq {n n' : ℕ} {A : FlipCondition n ℂ} {B : FlipCondition n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (bkImpl ℂ (A, B))⁻¹ = bkImpl ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (bkImpl ℂ))
theorem elimBoundIdentity_21 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : (sumInProof D D').ofRealIdentity_2 (elimBound_2 x x') = bkImpl ℂ (D.ofRealIdentity_2 x, D'.ofRealIdentity_2 x') :=
  (congrArg (ad (lieInProof_7 D.L D'.L) ℂ) (comapIdentityEqElimBound x x')).trans (elimBoundIdentity_6 _ _)
theorem elimBoundIdentity_18 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : (sumInProof D D').pm (elimBound_2 x x') = bkImpl ℂ (D.pm x, D'.pm x') := by
  have e : bkImpl ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • bkImpl ℂ (D.ofRealIdentity_2 x, D'.ofRealIdentity_2 x') - bkImpl ℂ (D.ofRealIdentity_2 x, D'.ofRealIdentity_2 x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← elimBoundIdentity_21]; rfl
theorem elimBoundIdentity_16 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : (sumInProof D D').natDegreeNeEval_2 (elimBound_2 x x') = bkImpl ℂ (D.natDegreeNeEval_2 x, D'.natDegreeNeEval_2 x') := by
  have e : bkImpl ℂ (D.natDegreeNeEval_2 x, D'.natDegreeNeEval_2 x') = -((2 : ℂ)⁻¹ • (Complex.I • bkImpl ℂ (D.ofRealIdentity_2 x, D'.ofRealIdentity_2 x') + bkImpl ℂ (D.ofRealIdentity_2 x, D'.ofRealIdentity_2 x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← elimBoundIdentity_21]; rfl
theorem elimBoundIdentity_7 (x : MatrixMvPolynomialCondition D.n ℂ) (x' : MatrixMvPolynomialCondition D'.n ℂ) : (sumInProof D D').e2 (elimBound_2 x x') = bkImpl ℂ (D.e2 x, D'.e2 x') := by
  have e : bkImpl ℂ (D.e2 x, D'.e2 x') = 1 + bkImpl ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • bkImpl ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (bkImpl ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← elimBoundIdentity_6]; rfl
theorem elimBoundIdentity_14 (ch : N.EqvSymCondition) {y x : MatrixMvPolynomialCondition D.n ℝ} {y' x' : MatrixMvPolynomialCondition D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (sumInProof D D').co (elimBound_2 y y') (elimBound_2 x x') = elimBound_2 (D.co y x) (D'.co y' x') := by
  have e : elimBound_2 (D.co y x) (D'.co y' x') = Complex.I • ((bkImpl ℂ (D.pm x, D'.pm x') * bkImpl ℂ (D.pm y, D'.pm y') +
      (1 - bkImpl ℂ (D.pm x, D'.pm x')) * (1 - bkImpl ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (bkImpl ℂ (D.pm x, D'.pm x') *ᵥ elimBound_2 (comapIdentity y) (comapIdentity y'))) := by
    have i := invEqLeftInvMapMulEq (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (bkImpl ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (bkImpl ℂ (D.pm x, D'.pm x') *ᵥ elimBound_2 (comapIdentity y) (comapIdentity y')))) i.symm)
    rw [elimBoundIdentity_3, elimBoundIdentity_3, elimBoundIdentity_13]; rfl
  rw [e, ← elimBoundIdentity_18, ← elimBoundIdentity_18, ← comapIdentityEqElimBound]; rfl
theorem mvPolynomialEqSum (D : Dt) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem elimBoundIdentity_12 (ch : N.EqvSymCondition) {x : MatrixMvPolynomialCondition D.n ℝ} {x' : MatrixMvPolynomialCondition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (sumInProof D D').co (sumInProof D D').y₀ (elimBound_2 x x') = elimBound_2 (D.co D.y₀ x) (D'.co D'.y₀ x') := elimBoundIdentity_14 ch (mvPolynomialEqSum D) b (mvPolynomialEqSum D') b'
theorem castGtIdentity_3 (ch : N.EqvSymCondition) {x : MatrixMvPolynomialCondition D.n ℝ} {x' : MatrixMvPolynomialCondition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : FlipCondition D.n ℂ) (g' : FlipCondition D'.n ℂ) :
    (sumInProof D D').castGt (bkImpl ℂ (g, g')) (elimBound_2 x x') = D.castGt g x * D'.castGt g' x' := by
  have e : D.castGt g x * D'.castGt g' x' = (bkImpl ℂ (D.natDegreeNeEval_2 D.y₀, D'.natDegreeNeEval_2 D'.y₀) * bkImpl ℂ (g, g') * bkImpl ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      bkImpl ℂ (D.natDegreeNeEval_2 D.y₀, D'.natDegreeNeEval_2 D'.y₀) + (1 - bkImpl ℂ (D.natDegreeNeEval_2 D.y₀, D'.natDegreeNeEval_2 D'.y₀))).det := by
    rw [← map_one (bkImpl ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, detIdentity_19]; rfl
  rw [e, ← elimBoundIdentity_16, ← elimBoundIdentity_7, ← elimBoundIdentity_12 ch b b']; rfl
theorem elimBoundLeNorm {n n' : ℕ} (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : 1 + ‖elimBound_2 x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖elimBound_2 x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (eeImpl n n').surjective i
    · rw [elimBoundEqElim]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [elimBoundEqElim]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem differentiableGtElimBound {n n' : ℕ} : Differentiable ℂ fun p : MatrixMvPolynomialCondition n ℂ × MatrixMvPolynomialCondition n' ℂ => elimBound_2 p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (toFunElimBound ℂ (n := n) (n' := n'))).differentiable
theorem matrixEqFinitePlace {f : MatrixMvPolynomialCondition (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (sumInProof D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : MatrixMvPolynomialCondition D.n ℝ} {x' : MatrixMvPolynomialCondition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (elimBound_2 x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((elimBoundIff x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (elimBoundLeNorm x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem elimBoundMembership_3 (ch : N.EqvSymCondition) {f : MatrixMvPolynomialCondition (D.n + D'.n) ℝ → ℂ} (h : f ∈ (sumInProof D D').castGtDet) {x' : MatrixMvPolynomialCondition D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (elimBound_2 x x')) ∈ D.castGtDet := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => elimBound_2 ξ (D'.co D'.y₀ x'), d.comp (differentiableGtElimBound.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((elimBoundIff x x').2 ⟨b, b'⟩)).trans (congrArg φ (elimBoundIdentity_12 ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (matrixEqFinitePlace c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨elimBound_2 x x', (elimBoundIff x x').2 ⟨b, b'⟩, elimBoundIdentity_12 ch b b'⟩
theorem elimBoundMembership_2 (ch : N.EqvSymCondition) {f : MatrixMvPolynomialCondition (D.n + D'.n) ℝ → ℂ} (h : f ∈ (sumInProof D D').castGtDet) {x : MatrixMvPolynomialCondition D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (elimBound_2 x x')) ∈ D'.castGtDet := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => elimBound_2 (D.co D.y₀ x) ξ, d.comp (differentiableGtElimBound.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((elimBoundIff x x').2 ⟨b, b'⟩)).trans (congrArg φ (elimBoundIdentity_12 ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (matrixEqFinitePlace c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨elimBound_2 x x', (elimBoundIff x x').2 ⟨b, b'⟩, elimBoundIdentity_12 ch b b'⟩
theorem elimBoundEqCastGt (ch : N.EqvSymCondition) (lv : F.CanonicalHeightsImpl) {M k : ℕ} (h3 : 3 ∣ M) {f : MatrixMvPolynomialCondition (D.n + D'.n) ℝ → ℂ} (h : (sumInProof D D').subringInProof_4 M k f)
    {γ δ} (g : γ ∈ D.subMembership M) (g' : δ ∈ D'.subMembership M) {x : MatrixMvPolynomialCondition D.n ℝ} {x' : MatrixMvPolynomialCondition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (elimBound_2 (arithmeticAction γ x) (arithmeticAction δ x')) = (D.castGt (idealIdentity ℂ γ) x * D'.castGt (idealIdentity ℂ δ) x') ^ k * f (elimBound_2 x x') := by
  rw [← arithmeticActionEqElimBound, ← castGtIdentity_3 ch b b', ← castInProof_6]
  exact h.2 _ ((subMembershipIff_2 lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((elimBoundIff x x').2 ⟨b, b'⟩)
theorem subringGtElimBound_2 (ch : N.EqvSymCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) {M k : ℕ} (h3 : 3 ∣ M) {f : MatrixMvPolynomialCondition (D.n + D'.n) ℝ → ℂ}
    (h : (sumInProof D D').subringInProof_4 M k f) {x' : MatrixMvPolynomialCondition D'.n ℝ} (b' : x' ∈ D'.X) : D.subringInProof_4 M k fun x => f (elimBound_2 x x') :=
  ⟨elimBoundMembership_3 ch h.1 b', fun γ g x b => by
    have := elimBoundEqCastGt ch lv h3 h g (one_mem _) b b'
    rwa [TorCondition.arithmeticActionEqEval, idealIdentityEqOne, AutomorphicForms.P.castGtEqOne cn b', mul_one] at this⟩
theorem subringGtElimBound (ch : N.EqvSymCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) {M k : ℕ} (h3 : 3 ∣ M) {f : MatrixMvPolynomialCondition (D.n + D'.n) ℝ → ℂ}
    (h : (sumInProof D D').subringInProof_4 M k f) {x : MatrixMvPolynomialCondition D.n ℝ} (b : x ∈ D.X) : D'.subringInProof_4 M k fun x' => f (elimBound_2 x x') :=
  ⟨elimBoundMembership_2 ch h.1 b, fun γ g x' b' => by
    have := elimBoundEqCastGt ch lv h3 h (one_mem _) g b b'
    rwa [TorCondition.arithmeticActionEqEval, idealIdentityEqOne, AutomorphicForms.P.castGtEqOne cn b, one_mul] at this⟩

end PureShimura.RelAevalAllRelData
