import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory
open Matrix Complex SubdomainZilberPink SymplecticEmbeddingZilberPink.B
open scoped ComplexOrder
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 existsSurjectiveMapRingHom pNeEval ofRealIdentity coefficientNormImpl matrixInProof_17)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame)

section
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def affineHeightIdeal (f : ι → X) : Prop := ∃ K, IsCompact K ∧ ∀ i, f i ∈ K
theorem affineHeightIdeal.map {f : ι → X} (h : affineHeightIdeal f) {φ : X → Y} (c : Continuous φ) {f' : ι → Y} (e : ∀ i, f' i = φ (f i)) : affineHeightIdeal f' :=
  let ⟨_, a, b⟩ := h; ⟨_, a.image c, fun i => ⟨_, b i, (e i).symm⟩⟩
theorem affineHeightIdeal.inlMemInr {f : ι → X} {f' : ι → Y} (h : affineHeightIdeal f) (h' : affineHeightIdeal f') : affineHeightIdeal fun i => (f i, f' i) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.prod a', fun i => ⟨b i, b' i⟩⟩
theorem affineHeightIdeal.productSubmodules {α : Type} {f : ι → α → X} (h : ∀ a, affineHeightIdeal fun i => f i a) : affineHeightIdeal f := by
  choose K a b using h
  exact ⟨_, isCompact_univ_pi a, fun i p _ => b p i⟩
theorem affineHeightIdeal.le {f : ι → ℝ} (h : affineHeightIdeal f) : ∃ C, ∀ i, f i ≤ C :=
  let ⟨_, a, b⟩ := h; let ⟨C, e⟩ := a.bddAbove; ⟨C, fun i => e (b i)⟩
theorem affineHeightIdeal.existsFilterSubmatrix {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : ι → E} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : affineHeightIdeal f :=
  ⟨_, isCompact_closedBall 0 C, fun i => mem_closedBall_zero_iff.2 (h i)⟩
theorem affineHeightIdeal.existsLeftInverseOfInjectiveLinear {κ : Type} [Fintype κ] {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (j : Function.Injective φ)
    {f : ι → Fin n → ℝ} (h : affineHeightIdeal fun i => φ (f i)) : affineHeightIdeal f := by
  obtain ⟨l, e⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  exact h.map l.continuous_of_finiteDimensional fun i => (LinearMap.congr_fun e (f i)).symm
end

theorem isBoundedAtImInftyGtModularForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {N M : E → ℝ} (cN : Continuous N)
    (countableMvPolynomial : Continuous M) (hN : ∀ (t : ℝ) w, N (t • w) = t * t * N w) (hM : ∀ (t : ℝ) w, M (t • w) = t * M w)
    (p : ∀ w ≠ 0, 0 < N w) : ∃ C, ∀ w, N w ≤ M w → ‖w‖ ≤ C := by
  have p' : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < N u := fun u h => p u (Metric.ne_of_mem_sphere h one_ne_zero)
  obtain ⟨C, h⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
    (countableMvPolynomial.continuousOn.div cN.continuousOn fun u h => (p' u h).ne')
  refine ⟨max C 0, fun w e => ?_⟩
  rcases (norm_nonneg w).eq_or_lt with z | z
  · exact z ▸ le_max_right _ _
  have s : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z.ne']
  refine le_max_of_le_left (le_trans ((le_div_iff₀ (p' _ s)).2 ?_) (h ⟨_, s, rfl⟩))
  rw [hN, hM, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  exact mul_le_mul_of_nonneg_left e (inv_pos.2 z).le

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev matrixInProof_8 : Matrix κ κ ℝ →+* Matrix κ κ ℂ := ofRealHom.mapMatrix
theorem matrixIdentity_993 (A : Matrix κ κ ℝ) : (matrixInProof_8 A)ᴴ = matrixInProof_8 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
def RangeIsAlgClosedCondition (q : Matrix κ κ ℂ) : Prop := ∃ R : Matrix κ κ ℂ, IsUnit R.det ∧ q = Rᴴ * R

open scoped MatrixOrder in
theorem pderivEqTotalDegree {q : Matrix κ κ ℝ} (h : q.PosDef) : RangeIsAlgClosedCondition (matrixInProof_8 q) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB : IsUnit B.det := (right_ne_zero_of_mul (det_mul (star B) B ▸ h.det_pos.ne')).isUnit
  exact ⟨matrixInProof_8 B, by rw [← RingHom.map_det]; exact hB.map _, by rw [map_mul, matrixIdentity_993]; rfl⟩

def rangeIdentity_3 (q q' A : Matrix κ κ ℂ) : ℝ := (Aᴴ * (q * A * q')).trace.re

theorem rangeIdentityPos {q q' : Matrix κ κ ℂ} (h : RangeIsAlgClosedCondition q) (h' : RangeIsAlgClosedCondition q') (A : Matrix κ κ ℂ) :
    0 ≤ rangeIdentity_3 q q' A ∧ (A ≠ 0 → 0 < rangeIdentity_3 q q' A) := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨R, r, rfl⟩ := h'
  have e : (Aᴴ * (Sᴴ * S * A * (Rᴴ * R))).trace = ((S * A * Rᴴ)ᴴ * (S * A * Rᴴ)).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  have p := nonneg_iff.1 (posSemidef_conjTranspose_mul_self (S * A * Rᴴ)).trace_nonneg
  rw [rangeIdentity_3, e]
  refine ⟨p.1, fun a => p.1.lt_of_ne fun z => a ?_⟩
  have := trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext z.symm p.2.symm)
  rwa [((isUnit_iff_isUnit_det _).2 (by rw [det_conjTranspose]; exact r.star)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 s).mul_right_eq_zero] at this

theorem normLeC_20 {n : ℕ} (ρ : (Fin n → ℂ) →ₗ[ℂ] Matrix κ κ ℂ) (j : Function.Injective ρ) {q q' : Matrix κ κ ℂ} (h : RangeIsAlgClosedCondition q)
    (h' : RangeIsAlgClosedCondition q') (X : Matrix κ κ ℂ) : ∃ C, ∀ w, rangeIdentity_3 q q' (ρ w) ≤ ((ρ w)ᴴ * X).trace.re → ‖w‖ ≤ C := by
  have c := ρ.continuous_of_finiteDimensional
  refine isBoundedAtImInftyGtModularForm (continuous_re.comp (c.matrix_conjTranspose.matrix_mul
    ((continuous_const.matrix_mul c).matrix_mul continuous_const)).matrix_trace)
    (continuous_re.comp (c.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace) (fun t w => ?_) (fun t w => ?_)
    fun w a => (rangeIdentityPos h h' _).2 fun z => a (j (z.trans ρ.map_zero.symm))
  · simp only [rangeIdentity_3, LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul, mul_assoc]
  · simp only [LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul]

theorem finrankEqA_2 {F : Type} [Field F] {e : Matrix κ κ F} (h : e * e = e) : e.trace = e.rank := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  rw [← trace_toLin'_eq, p.trace]; rfl

theorem matrixNeZero_3 {G : Matrix κ κ ℂ} (h : G.rank = Fintype.card κ) : G.det ≠ 0 := fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  have := G.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← h] at this
  exact a ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (add_eq_left.1 this)) v b)

theorem castAddEqV {Y Y₀ A A₁ A₂ : Matrix κ κ ℂ} (s : Y * Y = -1) (s₀ : Y₀ * Y₀ = -1) (e : Y * A - A * Y = (2 : ℂ) • I • A)
    (e₁ : Y₀ * A - A * Y₀ = (2 : ℂ) • A₁) (e₂ : Y₀ * A₁ - A₁ * Y₀ = (2 : ℂ) • A₂) :
    (Y + Y₀) * A * (Y + Y₀) = (2 : ℂ) • (-A₂ - I • A₁) := by
  have a := congrArg (Y * ·) e
  have b := congrArg (· * Y) e
  have a₁ := congrArg (Y₀ * ·) e₁
  have b₁ := congrArg (· * Y₀) e₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, s, s₀, neg_mul, one_mul] at a a₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc A, s, s₀, mul_neg, mul_one] at b b₁
  have z : Y * A + A * Y = 0 := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
    show ((2 : ℂ) * I) • _ = ((2 : ℂ) * I) • _
    linear_combination (norm := module) -a - b)
  have l : Y * A = I • A := by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • z
  have r : A * Y = -(I • A) := by linear_combination (norm := module) z - l
  have y : Y * A * Y = A := by rw [eq_neg_of_add_eq_zero_left z, neg_mul, mul_assoc, s, mul_neg, mul_one, neg_neg]
  rw [add_mul, add_mul, mul_add, mul_add, y, l, mul_assoc Y₀ A Y, r, mul_neg, Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := module) (-I) • e₁ - e₂ - (2 : ℂ)⁻¹ • a₁ + (2 : ℂ)⁻¹ • b₁

def degreeOfEqMinpoly (D : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (-(D * D) - I • D)

variable {D K : Matrix κ κ ℂ} {d : Type} {B : Matrix κ d ℂ}
theorem mulIdentity_502 (h : D ^ 3 = -D) : D * degreeOfEqMinpoly D = I • degreeOfEqMinpoly D := by
  rw [pow_three] at h
  simp only [degreeOfEqMinpoly, Matrix.mul_smul, mul_sub, mul_neg, h]
  match_scalars
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  · ring
theorem mulEqInter (h : D * B = I • B) : degreeOfEqMinpoly D * B = B := by
  simp only [degreeOfEqMinpoly, Matrix.smul_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem mulIdentity_182 (k : Dᴴ * K + K * D = 0) (h : D * B = I • B) : Bᴴ * K * degreeOfEqMinpoly D = Bᴴ * K := by
  have e : Bᴴ * K * D = I • (Bᴴ * K) := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right k, Matrix.mul_neg, ← Matrix.mul_assoc, ← conjTranspose_mul, h,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
  simp only [degreeOfEqMinpoly, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, e, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem normLeMatrix_2 (A : Matrix κ κ ℝ) (p q : κ) : ‖A p q‖ ≤ 2 * ‖degreeOfEqMinpoly (matrixInProof_8 A) p q‖ := by
  have e : A p q = -(2 * (degreeOfEqMinpoly (matrixInProof_8 A) p q).im) := by
    rw [degreeOfEqMinpoly, ← map_mul]; generalize A * A = M; simp
  rw [e, norm_neg, norm_mul, Real.norm_two]
  exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) zero_le_two
end

variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

theorem matrixIdentity_1162 : matrixInProof_8 (isKillingDistinct L ℝ) = isKillingDistinct L ℂ := Matrix.ext fun _ _ => ofReal_intCast _
theorem matrixIdentityEquivPermEq : (isKillingDistinct L ℂ)ᴴ = isKillingDistinct L ℂ := by rw [← matrixIdentity_1162, matrixIdentity_993, matrixCastEq]
theorem equivPerm_3 (x : Fin n → ℝ) : (matrixInProof_8 (ad L ℝ x))ᴴ * isKillingDistinct L ℂ + isKillingDistinct L ℂ * matrixInProof_8 (ad L ℝ x) = 0 := by
  rw [matrixIdentity_993, ← matrixIdentity_1162, ← map_mul, ← map_mul, ← map_add, addEqZero, map_zero]
theorem expIdentity {x : Fin n → ℝ} (h : x ∈ pts L) : matrixInProof_8 (ad L ℝ x) ^ 3 = -matrixInProof_8 (ad L ℝ x) := by rw [← map_pow, h.1, map_neg]

theorem cardEqT {x : Fin n → ℝ} {B : FrameMatrix L J₀} (h : IsFrame L J₀ x B) : ((of B)ᴴ * isKillingDistinct L ℂ * of B).det ≠ 0 := by
  obtain ⟨R, r, e⟩ := pderivEqTotalDegree (connectedComponentIn_subset _ _ h.1).2
  have h2 : matrixInProof_8 (ad L ℝ x) * of B = I • of B := h.2.1
  have : isKillingDistinct L ℂ * of B = Rᴴ * R * of B := by
    rw [← e, map_neg, map_mul, matrixIdentity_1162, two_smul, map_add, map_add, map_one, map_pow, sq, Matrix.neg_mul, Matrix.mul_assoc,
      ← Matrix.mul_neg]
    congr 1
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_smul]
    match_scalars
    linear_combination 2 * I_mul_I
  refine matrixNeZero_3 ?_
  rw [Matrix.mul_assoc, this, Matrix.mul_assoc, ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul,
    rank_conjTranspose_mul_self, rank_mul_eq_right_of_isUnit_det _ _ r, h.2.2, Fintype.card_fin]

theorem addSubgroupPos {B : FrameMatrix L J₀} (h : IsFrame L J₀ J₀ B) :
    degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) = of B * (((of B)ᴴ * isKillingDistinct L ℂ * of B)⁻¹ * ((of B)ᴴ * isKillingDistinct L ℂ)) := by
  have p := connectedComponentIn_subset _ _ h.1
  have a := mulEqInter (D := matrixInProof_8 _) h.2.1
  have b := mulIdentity_182 (equivPerm_3 J₀) h.2.1
  have c := mulEqInter (mulIdentity_502 (expIdentity p))
  have i := nonsing_inv_mul _ (cardEqT h).isUnit
  rw [← Matrix.mul_assoc] at i
  have t := finrankEqA_2 (e := -(ad L ℝ J₀ * ad L ℝ J₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank ≤ (ad L ℝ J₀).rank := by rw [← mul_neg]; exact rank_mul_le_left _ _
  have evalEqSuccAbove : (degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀))).trace.re = 2⁻¹ * (-(ad L ℝ J₀ * ad L ℝ J₀)).trace := by
    rw [degreeOfEqMinpoly, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  generalize ((of B)ᴴ * isKillingDistinct L ℂ * of B)⁻¹ = H at *
  generalize (of B)ᴴ * isKillingDistinct L ℂ = E at *
  have u := congrArg re (finrankEqA_2 (e := degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) - of B * (H * E)) (by
    rw [mul_sub, sub_mul, sub_mul, c, ← Matrix.mul_assoc (degreeOfEqMinpoly _), a, Matrix.mul_assoc, Matrix.mul_assoc, b,
      Matrix.mul_assoc, ← Matrix.mul_assoc (H * E), i, Matrix.one_mul, sub_self, sub_zero]))
  rw [trace_sub, trace_mul_comm, i, trace_one, sub_re, evalEqSuccAbove, t, Fintype.card_fin, natCast_re, natCast_re] at u
  have v : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank = 2 * ((degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) - of B * (H * E)).rank + complexDimension L J₀) := by
    have : ((-(ad L ℝ J₀ * ad L ℝ J₀)).rank : ℝ) = 2 * ((degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) - of B * (H * E)).rank + complexDimension L J₀) := by
      linarith
    exact_mod_cast this
  have w : (degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) - of B * (H * E)).rank = 0 := by
    have : complexDimension L J₀ = (ad L ℝ J₀).rank / 2 := rfl
    omega
  exact sub_eq_zero.1 (toLin'.injective ((LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 w)).trans (map_zero _).symm))

variable (c : UniformlyEncardCondition L J₀ g m)

theorem matrixIdentity_407 (x : Fin n → ℝ) (w : Fin n → ℂ) :
    matrixInProof_8 (c.matrixInProof_73 x) * continuousLinearMapProj_2 ℂ c w - continuousLinearMapProj_2 ℂ c w * matrixInProof_8 (c.matrixInProof_73 x) = (2 : ℂ) • continuousLinearMapProj_2 ℂ c (matrixInProof_8 (ad L ℝ x) *ᵥ w) := by
  have e : matrixInProof_8 (c.matrixInProof_73 x) = continuousLinearMapProj_2 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + lowOnePoint ℂ c fun i => c.t i := by
    rw [map_smul, cardEqAdd]
    ext p q; simp [continuousLinearMapProj_2, lowOnePoint, Fintype.linearCombination_apply, Matrix.sum_apply]
  have a : matrixInProof_8 (ad L ℝ x) = matrixInProof_14 L ℂ fun i => x i := by
    ext p q; simp [← matrixIdentity_13, ad, Matrix.sum_apply]
  have := addIdentity_90 c ((2 : ℂ) • fun i => (x i : ℂ)) w (fun i => c.t i) 0
  rwa [map_zero, add_zero, ← e, matrixIdentity_13, map_smul, smul_mulVec, map_smul, ← a] at this

theorem matrixIdentity_897 (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) :
    RangeIsAlgClosedCondition (-(matrixInProof_8 (J _ ℝ) * matrixInProof_8 (ofRealIdentity τ))) ∧ RangeIsAlgClosedCondition (-(matrixInProof_8 (ofRealIdentity τ) * matrixInProof_8 (J _ ℝ))) ∧ matrixInProof_8 (ofRealIdentity τ) * matrixInProof_8 (ofRealIdentity τ) = -1 := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  have a := pderivEqTotalDegree p
  rw [matrixInProof_17, map_neg, map_mul] at a
  refine ⟨a, ?_, by rw [← map_mul, s, map_neg, map_one]⟩
  obtain ⟨R, r, e⟩ := a
  refine ⟨R * matrixInProof_8 (J _ ℝ), by rw [det_mul, ← RingHom.map_det]; exact r.mul ((isUnit_det_J _ _).map _), ?_⟩
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Rᴴ, ← e, matrixIdentity_993, J_transpose, map_neg, neg_mul, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, ← mul_assoc, ← map_mul matrixInProof_8 (J _ ℝ), J_squared, map_neg, map_one, neg_mul, neg_mul, one_mul]

theorem centerInvariant (l1 : coefficientNormImpl) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) {w : Fin n → ℂ} (e : matrixInProof_8 (ad L ℝ x) *ᵥ w = I • w) :
    rangeIdentity_3 (-(matrixInProof_8 (J _ ℝ) * matrixInProof_8 (ofRealIdentity c.τ₀))) (-(matrixInProof_8 (ofRealIdentity c.τ₀) * matrixInProof_8 (J _ ℝ))) (continuousLinearMapProj_2 ℂ c w) ≤
      ((continuousLinearMapProj_2 ℂ c w)ᴴ * (matrixInProof_8 (J _ ℝ) * (4 : ℂ) • continuousLinearMapProj_2 ℂ c (degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) *ᵥ w) * matrixInProof_8 (J _ ℝ))).trace.re := by
  obtain ⟨a, b, s⟩ := matrixIdentity_897 l1 h.1.1
  obtain ⟨a₀, b₀, s₀⟩ := matrixIdentity_897 l1 c.mem
  have f := castAddEqV s s₀ (A := continuousLinearMapProj_2 ℂ c w) (by rw [h.2, matrixIdentity_407, e, map_smul]) (by rw [(memMatrixMembership c l1).2, matrixIdentity_407])
    (by rw [(memMatrixMembership c l1).2, matrixIdentity_407])
  have : (4 : ℂ) • continuousLinearMapProj_2 ℂ c (degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ J₀)) *ᵥ w) = (matrixInProof_8 (ofRealIdentity τ) + matrixInProof_8 (ofRealIdentity c.τ₀)) * continuousLinearMapProj_2 ℂ c w * (matrixInProof_8 (ofRealIdentity τ) + matrixInProof_8 (ofRealIdentity c.τ₀)) := by
    rw [f, degreeOfEqMinpoly, smul_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec, map_smul, map_sub, map_neg, map_smul]
    module
  have p1 := (rangeIdentityPos a b (continuousLinearMapProj_2 ℂ c w)).1
  have p2 := (rangeIdentityPos a₀ b (continuousLinearMapProj_2 ℂ c w)).1
  have p3Impl := (rangeIdentityPos a b₀ (continuousLinearMapProj_2 ℂ c w)).1
  simp only [this, rangeIdentity_3, mul_add, add_mul, mul_neg, neg_mul, neg_neg, mul_assoc, trace_add, add_re] at p1 p2 p3Impl ⊢
  linarith

theorem oneLeTrace (τ : Pt g) : 1 ≤ sumIffAeval τ ∧ ∀ p q, |ofRealIdentity τ p q| ≤ sumIffAeval τ := by
  have e : sumIffAeval τ = 1 + ∑ q, ∑ p, ofRealIdentity τ p q * ofRealIdentity τ p q := rfl
  have z : ∀ q ∈ Finset.univ, 0 ≤ ∑ p, ofRealIdentity τ p q * ofRealIdentity τ p q := fun q _ => Finset.sum_nonneg fun p _ => mul_self_nonneg _
  refine ⟨e ▸ le_add_of_nonneg_right (Finset.sum_nonneg z), fun p q => ?_⟩
  have := (Finset.single_le_sum (f := fun p => ofRealIdentity τ p q * ofRealIdentity τ p q) (fun p _ => mul_self_nonneg _)
    (Finset.mem_univ p)).trans (Finset.single_le_sum z (Finset.mem_univ q))
  rw [e, abs_le]
  constructor <;> nlinarith

variable {c} {τ : Pt g} {x : Fin n → ℝ} {B₀ B : FrameMatrix L J₀}

theorem inj (l1 : coefficientNormImpl) (f : IsFrame L J₀ J₀ B₀) (h : c.subringMvPolynomial_3 τ x) {W : Matrix (Fin n) (Fin n) ℂ}
    (e : matrixInProof_8 (ad L ℝ x) * W = I • W) (z : (of B₀)ᴴ * isKillingDistinct L ℂ * W = 0) : W = 0 := mvPolynomialIdentity_4 fun u v => by
  obtain ⟨a₀, b₀, -⟩ := matrixIdentity_897 l1 c.mem
  have k := centerInvariant c l1 h (w := W *ᵥ v) (by rw [mulVec_mulVec, e, smul_mulVec])
  rw [mulVec_mulVec, addSubgroupPos f, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ W, z, Matrix.mul_zero, Matrix.mul_zero,
    zero_mulVec, map_zero, smul_zero, mul_zero, zero_mul, mul_zero, trace_zero, zero_re] at k
  rw [zero_mulVec, injectiveInProof_30 c ((not_not.1 fun a => k.not_gt ((rangeIdentityPos a₀ b₀ _).2 a)).trans (map_zero _).symm)]

theorem starIdentity (l1 : coefficientNormImpl) (f₀ : IsFrame L J₀ J₀ B₀) (h : c.subringMvPolynomial_3 τ x) (f : IsFrame L J₀ x B)
    (e : (of B₀)ᴴ * isKillingDistinct L ℂ * of B = (of B₀)ᴴ * isKillingDistinct L ℂ * of B₀) :
    ((of B)ᴴ * isKillingDistinct L ℂ * of B).det • degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ x)) =
      of B * (adjugate ((of B)ᴴ * isKillingDistinct L ℂ * of B) * ((of B)ᴴ * isKillingDistinct L ℂ)) ∧
    ‖((of B)ᴴ * isKillingDistinct L ℂ * of B).det‖ * ‖(((of B₀)ᴴ * isKillingDistinct L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * isKillingDistinct L ℂ * degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ x))) *
      of B₀).det‖ = ‖((of B₀)ᴴ * isKillingDistinct L ℂ * of B₀).det‖ := by
  have h2 : matrixInProof_8 (ad L ℝ x) * of B = I • of B := f.2.1
  have a := sub_eq_zero.1 (inj l1 f₀ h (W := degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ x)) - of B * (((of B₀)ᴴ * isKillingDistinct L ℂ * of B₀)⁻¹ *
    ((of B₀)ᴴ * isKillingDistinct L ℂ * degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ x)))))
    (by rw [mul_sub, mulIdentity_502 (expIdentity (connectedComponentIn_subset _ _ f.1)), ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_sub])
    (by rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (of B), e, mul_nonsing_inv_cancel_left _ _ (cardEqT f₀).isUnit, sub_self]))
  generalize ((of B₀)ᴴ * isKillingDistinct L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * isKillingDistinct L ℂ * degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ x))) = U at a ⊢
  have b : (of B)ᴴ * isKillingDistinct L ℂ * of B * U = (of B)ᴴ * isKillingDistinct L ℂ := by rw [Matrix.mul_assoc, ← a, mulIdentity_182 (equivPerm_3 x) h2]
  refine ⟨?_, ?_⟩
  · generalize (of B)ᴴ * isKillingDistinct L ℂ * of B = G at b ⊢
    rw [← b, ← Matrix.mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a]
  · rw [← norm_mul, ← det_mul, ← Matrix.mul_assoc, b, ← e, ← norm_star, ← det_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, matrixIdentityEquivPermEq, Matrix.mul_assoc]

variable (c) in
abbrev toLexInProof := {p : Pt g × (Fin n → ℝ) // c.subringMvPolynomial_3 p.1 p.2}

theorem frames (l1 : coefficientNormImpl) (pairIdentity : IsFrame L J₀ J₀ B₀) {F : toLexInProof c → FrameMatrix L J₀} (hB : ∀ i, IsFrame L J₀ i.1.2 (F i) ∧
    (of B₀)ᴴ * isKillingDistinct L ℂ * of (F i) = (of B₀)ᴴ * isKillingDistinct L ℂ * of B₀) : affineHeightIdeal fun i => of (F i) := affineHeightIdeal.productSubmodules fun p => affineHeightIdeal.productSubmodules fun q => by
  obtain ⟨a₀, b₀, -⟩ := matrixIdentity_897 l1 c.mem
  obtain ⟨C, e⟩ := normLeC_20 (continuousLinearMapProj_2 ℂ c) (injectiveInProof_30 c) a₀ b₀
    (matrixInProof_8 (J _ ℝ) * (4 : ℂ) • continuousLinearMapProj_2 ℂ c (of B₀ *ᵥ Pi.single q 1) * matrixInProof_8 (J _ ℝ))
  refine (affineHeightIdeal.existsFilterSubmatrix fun i => e (of (F i) *ᵥ Pi.single q 1) ?_).map (continuous_apply p) fun i => by simp
  have k := centerInvariant c l1 i.2 (w := of (F i) *ᵥ Pi.single q 1)
    (by rw [mulVec_mulVec, ← smul_mulVec]; exact congrArg (· *ᵥ _) (hB i).1.2.1)
  rwa [mulVec_mulVec, addSubgroupPos pairIdentity, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ (of (F i)), (hB i).2,
    nonsing_inv_mul _ (cardEqT pairIdentity).isUnit, Matrix.mul_one] at k

theorem logHeightLeFinrank_3 (h : J₀ ∈ pts L) {z : toLexInProof c → ℂ} (zeroLocusGt : affineHeightIdeal z) (countablePolynomial : affineHeightIdeal fun i => z i • degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ i.1.2))) (k : ℕ) :
    ∃ C, ∀ i, ‖z i‖ ^ (k + 2) * sumIffAeval i.1.1 ≤ C := by
  have c1 := affineHeightIdeal.existsLeftInverseOfInjectiveLinear (matrixInProof_14 L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => xEqZero_2 h) (f := fun i => ‖z i‖ • i.1.2)
    (affineHeightIdeal.productSubmodules fun p => affineHeightIdeal.productSubmodules fun q => by
      obtain ⟨C, e⟩ := (countablePolynomial.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine affineHeightIdeal.existsFilterSubmatrix fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (normLeMatrix_2 _ p q) (norm_nonneg _))
  have hCardEqBy_16 := zeroLocusGt.map continuous_norm fun _ => rfl
  have ratFunc_6 := (hCardEqBy_16.inlMemInr c1).map (φ := fun p => (2 : ℝ) • continuousLinearMapProj_2 ℝ c p.2 + p.1 • lowOnePoint ℝ c c.t)
    ((((continuousLinearMapProj_2 ℝ c).continuous_of_finiteDimensional.comp continuous_snd).const_smul (2 : ℝ)).add
      (continuous_fst.smul continuous_const)) (f' := fun i => ‖z i‖ • ofRealIdentity i.1.1) fun i => by
      dsimp only
      rw [map_smul, i.2.2, cardEqAdd]
      module
  exact ((hCardEqBy_16.inlMemInr ratFunc_6).map (φ := fun p => p.1 ^ k * (p.1 ^ 2 + (p.2ᵀ * p.2).trace)) ((continuous_fst.pow _).mul
    ((continuous_fst.pow _).add (continuous_snd.matrix_transpose.matrix_mul continuous_snd).matrix_trace)) fun i => by
      dsimp only
      rw [transpose_smul, smul_mul_smul_comm, trace_smul, sumIffAeval, smul_eq_mul]
      ring).le

theorem evalEqSuccAbove (τ : Pt g) : 0 < sumIffAeval τ := one_pos.trans_le (oneLeTrace τ).1

theorem finitePlaceLeInfinitePlace {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin n) ℂ) (F : Matrix (Fin n) (Fin d) ℂ) :
    ∃ C, ∀ i : toLexInProof c, (sumIffAeval i.1.1)⁻¹ ^ (2 * d + 2) * ‖(H * (E * degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ i.1.2))) * F).det‖ ≤ C := by
  have cs : affineHeightIdeal fun i : toLexInProof c => (sumIffAeval i.1.1)⁻¹ := affineHeightIdeal.existsFilterSubmatrix fun i =>
    (Real.norm_of_nonneg (inv_pos.2 (evalEqSuccAbove _)).le).trans_le (inv_le_one_of_one_le₀ (oneLeTrace _).1)
  have ratFunc_6 : affineHeightIdeal fun i : toLexInProof c => (sumIffAeval i.1.1)⁻¹ • ofRealIdentity i.1.1 :=
    affineHeightIdeal.productSubmodules fun p => affineHeightIdeal.productSubmodules fun q => affineHeightIdeal.existsFilterSubmatrix (C := 1) fun i => by
      rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 (evalEqSuccAbove _)).le]
      exact (inv_mul_le_one₀ (evalEqSuccAbove _)).2 ((oneLeTrace _).2 p q)
  generalize hs : (fun i : toLexInProof c => (sumIffAeval i.1.1)⁻¹) = s at cs
  simp only [show ∀ i : toLexInProof c, (sumIffAeval i.1.1)⁻¹ = s i from congrFun hs] at ratFunc_6 ⊢
  have c2 := affineHeightIdeal.existsLeftInverseOfInjectiveLinear (continuousLinearMapProj_2 ℝ c) (injectiveInProof_30 c) (f := fun i => s i • i.1.2) ((cs.inlMemInr ratFunc_6).map
    (φ := fun p => (2 : ℝ)⁻¹ • (p.2 - p.1 • lowOnePoint ℝ c c.t))
    ((continuous_snd.sub (continuous_fst.smul continuous_const)).const_smul (2 : ℝ)⁻¹) fun i => by
      dsimp only
      rw [map_smul, i.2.2, cardEqAdd]
      module)
  have c3Impl := c2.map ((matrixInProof_14 L ℝ).continuous_of_finiteDimensional.matrix_map continuous_ofReal)
    (f' := fun i => (s i : ℂ) • matrixInProof_8 (ad L ℝ i.1.2)) fun i => by
      rw [map_smul]
      exact Matrix.ext fun _ _ => (ofReal_mul _ _).symm
  have ofNatCond := (cs.inlMemInr c3Impl).map (φ := fun p => (2 : ℂ)⁻¹ • (-(p.2 * p.2) - ((p.1 : ℂ) * I) • p.2))
    (((continuous_snd.matrix_mul continuous_snd).neg.sub (((continuous_ofReal.comp continuous_fst).mul
      continuous_const).smul continuous_snd)).const_smul (2 : ℂ)⁻¹)
    (f' := fun i => (s i : ℂ) ^ 2 • degreeOfEqMinpoly (matrixInProof_8 (ad L ℝ i.1.2))) fun i => by
      dsimp only
      rw [smul_mul_smul_comm, degreeOfEqMinpoly]
      module
  exact ((cs.inlMemInr ofNatCond).map (φ := fun p => p.1 ^ 2 * ‖(H * (E * p.2) * F).det‖) ((continuous_fst.pow _).mul
    ((continuous_const.matrix_mul (continuous_const.matrix_mul continuous_snd)).matrix_mul
      continuous_const).matrix_det.norm) fun i => by
      dsimp only
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, det_smul, norm_mul, norm_pow, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs, Fintype.card_fin]
      ring).le

theorem isUnitIffEval (l1 : coefficientNormImpl) (hp : FamIsAlgClosedCondition) : ForAllDataFrameCondition := fun g n m L J₀ c h B hB => by
  have pairIdentity := (hB _ _ (memMatrixMembership c l1)).1
  have γ := norm_pos_iff.2 (cardEqT pairIdentity)
  have t2 := fun i : toLexInProof c => starIdentity l1 pairIdentity i.2 (hB _ _ i.2).1 (hB _ _ i.2).2
  have cBImpl := frames l1 pairIdentity fun i : toLexInProof c => hB _ _ i.2
  have subalgebraMatrixOfReal : Continuous fun F : Matrix (Fin n) (Fin (complexDimension L J₀)) ℂ => Fᴴ * isKillingDistinct L ℂ :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_const
  have cG := subalgebraMatrixOfReal.matrix_mul continuous_id'
  obtain ⟨C₁, e₁⟩ := logHeightLeFinrank_3 h (cBImpl.map cG.matrix_det fun _ => rfl)
    (cBImpl.map (continuous_id'.matrix_mul (cG.matrix_adjugate.matrix_mul subalgebraMatrixOfReal)) fun i => (t2 i).1) (2 * complexDimension L J₀)
  obtain ⟨C₂, e₂⟩ := finitePlaceLeInfinitePlace (c := c) ((of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B c.τ₀))⁻¹ ((of (B c.τ₀))ᴴ * isKillingDistinct L ℂ) (of (B c.τ₀))
  refine ⟨max C₁ (C₂ / ‖((of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B c.τ₀)).det‖), 2 * complexDimension L J₀ + 2, by omega, fun τ hτ => ?_⟩
  obtain ⟨x, -, o⟩ := hp g n m L J₀ c h τ hτ
  have p := norm_pos_iff.2 (cardEqT (hB _ _ o).1)
  have q := pow_pos (evalEqSuccAbove τ) (2 * complexDimension L J₀ + 2)
  refine ⟨p, ?_, le_max_of_le_left (e₁ ⟨(τ, x), o⟩)⟩
  have e := e₂ ⟨(τ, x), o⟩
  rw [inv_pow, inv_mul_le_iff₀ q] at e
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos p q).le)
  rw [div_mul_eq_mul_div, one_le_div γ, mul_left_comm, mul_comm C₂]
  exact (t2 ⟨(τ, x), o⟩).2.symm.trans_le (mul_le_mul_of_nonneg_left e p.le)

end SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory
