import P.SiegelModularVarieties.LieNormalizers.Base
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex Filter Topology

theorem addEqMul (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem oneIdentity : ex 0 = 1 := by simp [ex]
theorem valueNeZero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem mulEqPow (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem aEqN {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem mulOneMulRightCancelEq {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, addEqMul, mulEqPow, mul_one]
theorem expIdentity_7 {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := aEqN (a := a - b) (mul_right_cancel₀ (valueNeZero b) (by rw [← addEqMul, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem expIdentity_10 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem powEqMul_4 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem differentiableInProof_7 : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem continuousInProof_80 : Continuous ex := differentiableInProof_7.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixInProof_8 : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def matrixInProof_12 : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def matrixInProof_6 : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem matrixIdentity_70 (X : Matrix ι ι ℤ) (i j : ι) : matrixInProof_8 X i j = X i j := rfl
theorem matrixIdentity_199 (X : Matrix ι ι ℝ) (i j : ι) : matrixInProof_12 X i j = X i j := rfl
theorem matrixIdentity_214 (X : Matrix ι ι ℤ) (i j : ι) : matrixInProof_6 X i j = X i j := rfl
theorem matrixIdentity_75 (X : Matrix ι ι ℤ) : matrixInProof_8 Xᵀ = (matrixInProof_8 X)ᵀ := rfl
theorem matrixIdentity_500 (X : Matrix ι ι ℝ) : matrixInProof_12 Xᵀ = (matrixInProof_12 X)ᵀ := rfl
theorem matrixIdentity_254 (X : Matrix ι ι ℤ) : matrixInProof_6 Xᵀ = (matrixInProof_6 X)ᵀ := rfl
theorem matrixIdentity_55 (X : Matrix ι ι ℤ) : matrixInProof_12 (matrixInProof_6 X) = matrixInProof_8 X := by ext i j; simp [matrixIdentity_199, matrixIdentity_214, matrixIdentity_70]
theorem matrixIdentity_106 (n : ℤ) (X : Matrix ι ι ℤ) : matrixInProof_8 (n • X) = (n : ℂ) • matrixInProof_8 X := by
  ext i j; rw [matrixIdentity_70, Matrix.smul_apply, Matrix.smul_apply, matrixIdentity_70]; simp

def zeroLocusGt {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def fderivEqZero {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem matrixMatrixEq {ι : Type} (m : ι → ℤ) (i : ι) : zeroLocusGt m i = m i := rfl
theorem matrixMatrixEq_2 {ι : Type} (n : ℤ) (m : ι → ℤ) : zeroLocusGt (n • m) = (n : ℂ) • zeroLocusGt m := by ext; simp [matrixMatrixEq]
theorem matrixIdentity_73 (X : Matrix ι ι ℤ) (m : ι → ℤ) : matrixInProof_8 X *ᵥ zeroLocusGt m = zeroLocusGt (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, matrixIdentity_70, matrixMatrixEq]
theorem matrixIdentity_257 (X : Matrix ι ι ℝ) (m : ι → ℝ) : matrixInProof_12 X *ᵥ fderivEqZero m = fderivEqZero (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, matrixIdentity_199, fderivEqZero]
def addSubgroupInProof_5 (ι : Type) : AddSubgroup (ι → ℂ) := zeroLocusGt.range
def rangeCast {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ addSubgroupInProof_5 ι
def dEqAdd {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem addSubgroupMembership_2 {ι : Type} (m : ι → ℤ) : zeroLocusGt m ∈ addSubgroupInProof_5 ι := ⟨m, rfl⟩
theorem matrixMemAddSubgroup_2 (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ addSubgroupInProof_5 ι) : matrixInProof_8 X *ᵥ v ∈ addSubgroupInProof_5 ι := by
  obtain ⟨m, rfl⟩ := h; rw [matrixIdentity_73]; exact addSubgroupMembership_2 _
theorem addSubgroupMembership_23 {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ addSubgroupInProof_5 ι) : (n : ℂ) • v ∈ addSubgroupInProof_5 ι := by
  obtain ⟨m, rfl⟩ := h; rw [← matrixMatrixEq_2]; exact addSubgroupMembership_2 _
theorem addSubgroupMembership_4 {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ addSubgroupInProof_5 ι) : (n : ℂ) • v ∈ addSubgroupInProof_5 ι := by
  simpa using addSubgroupMembership_23 (n : ℤ) h
theorem addSubgroupMembership_3 {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ addSubgroupInProof_5 ι) : (N' : ℂ) • v ∈ addSubgroupInProof_5 ι := by
  obtain ⟨e, rfl⟩ := hd
  have := addSubgroupMembership_4 e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem matrixMemAddSubgroup (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ addSubgroupInProof_5 ι) : c • matrixInProof_8 X *ᵥ v ∈ addSubgroupInProof_5 ι := by
  rw [← mulVec_smul]; exact matrixMemAddSubgroup_2 X h
theorem rangeCast.rangeInclusion {ι : Type} {y : ι → ℂ} (h : rangeCast y) : dEqAdd y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [matrixMatrixEq] at this
  rcases this with h | h
  · omega
  · exact h
theorem rangeCast.add {ι : Type} {x y : ι → ℂ} (hx : rangeCast x) (hy : rangeCast y) : rangeCast (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (addSubgroupMembership_3 (Dvd.intro _ rfl) h) (addSubgroupMembership_3 (Dvd.intro_left _ rfl) h')⟩
theorem rangeCast_2 {ι : Type} {y : ι → ℂ} (h : y ∈ addSubgroupInProof_5 ι) : rangeCast y := ⟨1, one_pos, by simpa using h⟩
theorem rangeCast.evalLePow {ι : Type} {y : ι → ℂ} (h : rangeCast y) {D : ℕ} (hD : 0 < D) : rangeCast ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem rangeCast.mul {y : ι → ℂ} (h : rangeCast y) (X : Matrix ι ι ℤ) : rangeCast (matrixInProof_8 X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, matrixMemAddSubgroup X h⟩
theorem rangeCastDen {ι : Type} (r : ι → ℝ) : dEqAdd (fderivEqZero r) := fun i => by simp [fderivEqZero]
theorem dEqAdd.eq {ι : Type} {y : ι → ℂ} (h : dEqAdd y) : y = fderivEqZero fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [fderivEqZero, h i]
omit [DecidableEq ι] in
theorem rangeCastGt (q : ι → ℚ) : rangeCast (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [matrixMatrixEq] using hn i⟩
omit [DecidableEq ι] in
theorem denseRangeCast {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, rangeCast y → P y) {y : ι → ℂ} (hy : dEqAdd y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (fderivEqZero r)) _ (hP.preimage (f := fderivEqZero) (by unfold fderivEqZero; fun_prop)) fun q => ?_
  convert h _ (rangeCastGt q) using 1
  ext i; simp [fderivEqZero]

def subringIdentity (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ matrixInProof_8 Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem subringIdentityIdentity_7 : subringIdentity Ω (x + y) z = subringIdentity Ω x z + subringIdentity Ω y z := by simp [subringIdentity]
theorem subringIdentityIdentity_5 : subringIdentity Ω x (y + z) = subringIdentity Ω x y + subringIdentity Ω x z := by simp [subringIdentity, mulVec_add]
theorem subringIdentityIdentity : subringIdentity Ω (c • x) y = c * subringIdentity Ω x y := by simp [subringIdentity]
theorem subringIdentityIdentity_2 : subringIdentity Ω x (c • y) = c * subringIdentity Ω x y := by simp [subringIdentity, mulVec_smul]
theorem subringIdentityEqZero : subringIdentity Ω 0 y = 0 := by simp [subringIdentity]
theorem subringIdentityEqZero_2 : subringIdentity Ω x 0 = 0 := by simp [subringIdentity]
theorem subringIdentityEqMatrix (a : Matrix ι ι ℂ) : subringIdentity Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * matrixInProof_8 Ω * a) *ᵥ y := by
  unfold subringIdentity; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem subringIdentityEqN (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ addSubgroupInProof_5 ι) (hy : y ∈ addSubgroupInProof_5 ι) : ∃ n : ℤ, subringIdentity Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := matrixMemAddSubgroup_2 Ω hy
  exact ⟨m ⬝ᵥ m', by unfold subringIdentity; rw [← h]; simp [dotProduct, matrixMatrixEq]⟩
theorem subringIdentityEqZero_5 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : dEqAdd x) (hy : dEqAdd y) : (subringIdentity Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, subringIdentity, ← matrixIdentity_55, matrixIdentity_257]; simp [dotProduct, fderivEqZero]
structure SubfieldWittVectorCondition (Ω : Matrix ι ι ℤ) : Prop where
  equivPerm_3 : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem SubfieldWittVectorCondition.specIdentity_2 {Ω : Matrix ι ι ℤ} (h : SubfieldWittVectorCondition Ω) (x y : ι → ℂ) : subringIdentity Ω x y + subringIdentity Ω y x = 0 := by
  unfold subringIdentity
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← matrixIdentity_75, h.equivPerm_3, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem SubfieldWittVectorCondition.evalIdentity_3 {Ω : Matrix ι ι ℤ} (h : SubfieldWittVectorCondition Ω) (x y : ι → ℂ) : subringIdentity Ω x (matrixInProof_8 (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold subringIdentity; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def ContinuousDifferentiableCondition {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem ContinuousDifferentiableCondition.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : ContinuousDifferentiableCondition f) (h' : ContinuousDifferentiableCondition f') : ContinuousDifferentiableCondition (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem ContinuousDifferentiableCondition.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : ContinuousDifferentiableCondition f) (h' : ContinuousDifferentiableCondition f') : ContinuousDifferentiableCondition (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem continuousConstDifferentiableConstGt {ι : Type} (c : ℂ) : ContinuousDifferentiableCondition (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem ContinuousDifferentiableCondition.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : ContinuousDifferentiableCondition f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    ContinuousDifferentiableCondition fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem mulGt_83 {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : ContinuousDifferentiableCondition fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem subringIdentityGt_2 (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ContinuousDifferentiableCondition fun y => ex (-subringIdentity Ω x y / 2) := by
  convert mulGt_83 (x ᵥ* matrixInProof_8 Ω) (-1 / 2) using 3
  rw [subringIdentity, dotProduct_mulVec]; ring
theorem valueEqZero_95 {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem ContinuousDifferentiableCondition.valueEqZero_298 {ι : Type} {f : (ι → ℂ) → ℂ} (h : ContinuousDifferentiableCondition f) (h0 : ∀ y, dEqAdd y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := valueEqZero_95 (h.2 (fderivEqZero fun i => (y i).re) (fderivEqZero fun i => (y i).im)) (fun x => h0 _ fun i => by simp [fderivEqZero]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [fderivEqZero]
omit [DecidableEq ι] in
theorem ContinuousDifferentiableCondition.mvPolynomialEqAeval_4 {f f' : (ι → ℂ) → ℂ} (h : ContinuousDifferentiableCondition f) (h' : ContinuousDifferentiableCondition f') (h0 : ∀ y, rangeCast y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((continuousConstDifferentiableConstGt (-1)).mul h')).valueEqZero_298 (fun y hy => by
    have : f y = f' y := denseRangeCast (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-subringIdentity Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem subringIdentityIdentity_4 (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-subringIdentity Ω x y / 2) * f (y + x) := rfl
theorem fIdentity_20 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [subringIdentityIdentity_4, subringIdentityEqZero, oneIdentity]
theorem subringIdentityIdentity_8 {Ω : Matrix ι ι ℤ} (h : SubfieldWittVectorCondition Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (subringIdentity Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [subringIdentityIdentity_4, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← addEqMul, add_assoc, subringIdentityIdentity_7, subringIdentityIdentity_5]
  congr 2; linear_combination (-1 / 2) * h.specIdentity_2 x x'
theorem valueNeZero_138 {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [subringIdentityIdentity_4, valueNeZero] using this
def submoduleMatrix_2 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-subringIdentity Ω v y / 2) * f y
def submoduleInProof_44 (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | ContinuousDifferentiableCondition f ∧ ∀ v, matrixInProof_12 J *ᵥ v = I • v → submoduleMatrix_2 Ω f v}
  zero_mem' := ⟨continuousConstDifferentiableConstGt 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v hvImpl y => by simp [h.2 v hvImpl y, h'.2 v hvImpl y, mul_add]⟩
  smul_mem' c f h := ⟨(continuousConstDifferentiableConstGt c).mul h.1, fun v hvImpl y => by simp [h.2 v hvImpl y, mul_left_comm]⟩
theorem submoduleMembership_27 {Ω : Matrix ι ι ℤ} (h : SubfieldWittVectorCondition Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleInProof_44 Ω J) (x : ι → ℂ) :
    L Ω x f ∈ submoduleInProof_44 Ω J := by
  refine ⟨(subringIdentityGt_2 Ω x).mul (hf.1.comp LinearMap.id x), fun v hvImpl y => ?_⟩
  rw [subringIdentityIdentity_4, subringIdentityIdentity_4, add_right_comm, hf.2 v hvImpl]
  simp only [← mul_assoc, ← addEqMul, subringIdentityIdentity_5]
  congr 2; linear_combination (-1 / 2) * h.specIdentity_2 x v
theorem submoduleMembership_38 {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * matrixInProof_8 Ω * a = matrixInProof_8 Ω)
    (hJImpl : a * matrixInProof_12 J = matrixInProof_12 J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleInProof_44 Ω J') : (fun y => f (a *ᵥ y)) ∈ submoduleInProof_44 Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v hvImpl y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← hJImpl, ← mulVec_mulVec, hvImpl, mulVec_smul]) (a *ᵥ y)
  rw [subringIdentityEqMatrix, ha] at this
  simpa [mulVec_add, subringIdentity] using this
theorem mulVecAddStarIdentityGt {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * matrixInProof_8 Ω * a = matrixInProof_8 Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [subringIdentityIdentity_4, subringIdentityIdentity_4, subringIdentityEqMatrix, ha, mulVec_add]; rfl
theorem starIdentity {Ω : Matrix ι ι ℤ} (h : SubfieldWittVectorCondition Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (hvImpl : ∀ c : ℂ, submoduleMatrix_2 Ω f (c • v)) (hw : submoduleMatrix_2 Ω f w) : subringIdentity Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * subringIdentity Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, hvImpl c, hvImpl c, hw, ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul] at h1
  obtain ⟨n, hn⟩ := expIdentity_7 (mul_right_cancel₀ hy h1)
  simp only [subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2] at hn
  have h2 : c * subringIdentity Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.specIdentity_2 v w
  have := Int.cast_injective h3
  omega

end SiegelModularVarieties.ThetaGaloisAction
