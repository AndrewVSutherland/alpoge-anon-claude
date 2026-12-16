import P.SiegelModularVarieties.LieNormalizers.ElimAddAddForm
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def expSym (N : ℕ) (A B : Matrix ι ι ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def matrixZMod (N : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem matrixZModEqAlgebraMap (N : ℕ) (X : Matrix ι ι ℤ) (i j : ι) : matrixZMod N X i j = X i j := rfl
theorem matrixZModIdentity_24 (N : ℕ) (X : Matrix ι ι ℤ) : matrixZMod N Xᵀ = (matrixZMod N X)ᵀ := rfl
theorem matrixZModEqZMod (N : ℕ) (n : ℤ) (X : Matrix ι ι ℤ) : matrixZMod N (n • X) = (n : ZMod N) • matrixZMod N X := by
  ext i j; rw [matrixZModEqAlgebraMap, Matrix.smul_apply, Matrix.smul_apply, matrixZModEqAlgebraMap]; simp
theorem subalgebraIffIdeal {N : ℕ} {A B : Matrix ι ι ℤ} : expSym N A B ↔ matrixZMod N A = matrixZMod N B := by
  simp only [expSym, ← Matrix.ext_iff, matrixZModEqAlgebraMap, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem expSym.actionInProof {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : expSym N' A B) (hd : N ∣ N') : expSym N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)
theorem expSym.inlIdentity {N N' e : ℕ} {A B : Matrix ι ι ℤ} (h : expSym N' A B) (hd : e * N ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ addSubgroupInProof_5 ι) : ∃ v ∈ addSubgroupInProof_5 ι, matrixInProof_8 A *ᵥ y = matrixInProof_8 B *ᵥ y + (e : ℂ) • v := by
  choose K hK using h.actionInProof hd
  have : A = B + ((e * N : ℕ) : ℤ) • Matrix.of K := by
    ext i j; have := hK i j; rw [Matrix.sub_apply] at this; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]; linarith
  refine ⟨_, matrixMemAddSubgroup (Matrix.of K) hy, ?_⟩
  rw [this, map_add, matrixIdentity_106, add_mulVec, smul_mulVec, smul_smul]; push_cast; rfl
theorem expSym.matrixIdentity_175 {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : expSym N' A B) (hd : 2 * N ^ 2 ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ addSubgroupInProof_5 ι) : ∃ v ∈ addSubgroupInProof_5 ι, matrixInProof_8 A *ᵥ y = matrixInProof_8 B *ᵥ y + (2 * N : ℂ) • v := by
  simpa using h.inlIdentity (e := 2 * N) (by rwa [mul_assoc, ← sq]) hy
theorem aEqZero_12 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h (a.natAbs + 1) (by omega)) (by push_cast; omega)
omit [Fintype ι] [DecidableEq ι] in
theorem aEqB_39 {A B : Matrix ι ι ℤ} (h : ∀ N, 0 < N → expSym N A B) : A = B := by
  ext i j; exact sub_eq_zero.1 (aEqZero_12 fun N hN => h N hN i j)

theorem existsNeZeroNe (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : 0 < N) : ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := isPrimitiveRoot_exp N hN.ne'
  have e : ex (1 / N) = exp (2 * Real.pi * I / N) := by unfold ex; congr 1; ring
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / N))) (by rw [← map_pow, e, h.pow_eq_one, map_one])
  exact ⟨i, by rw [← hi, ← e, ← zpow_natCast, ← powEqMul_4]; congr 1; ring⟩
theorem mulIdentity_220 {σ : ℂ ≃+* ℂ} {a b : ℂ} (h : σ (ex a) = ex b) (j : ℤ) : σ (ex (j * a)) = ex (j * b) := by
  rw [powEqMul_4, powEqMul_4, map_zpow₀, h]
theorem zModEqB {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : ex (a / N) = ex (b / N)) : (a : ZMod N) = b := by
  obtain ⟨n, hn⟩ := expIdentity_7 h
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : a = b + n * N := by
    have : (a : ℂ) = b + n * N := by field_simp at hn; linear_combination hn
    exact_mod_cast this
  simp [h2]

structure MatrixExpSymHNData (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop where
  zModIdentity : ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ expSym N ((u N)ᵀ * Ω * u N) (k • Ω)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ addSubgroupInProof_5 ι →
    σ (Θ y) = κ * carrierInProof (matrixInProof_8 (u N') *ᵥ y)

variable {Ω : Matrix ι ι ℤ} {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} {σ : ℂ ≃+* ℂ}
  {u : ℕ → Matrix ι ι ℤ}

theorem MatrixExpSymHNData.fderivIdentity (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (D : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) :
    ∃ w, MatrixExpSymHNData Ω σ.symm carrierInProof Θ w ∧ ∀ N, 0 < N → matrixZMod N (w N) * matrixZMod N (u N) = 1 ∧ matrixZMod N (u N) * matrixZMod N (w N) = 1 := by
  have : ∀ N, ∃ w, 0 < N → matrixZMod N w * matrixZMod N (u N) = 1 ∧ matrixZMod N (u N) * matrixZMod N w = 1 ∧
      ∃ k : ℤ, σ.symm (ex (1 / N)) = ex (k / N) ∧ expSym N (wᵀ * Ω * w) (k • Ω) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    obtain ⟨k, hk, hu⟩ := h.mul N hN
    obtain ⟨k', hk'⟩ := existsNeZeroNe σ.symm hN
    have hkkImpl : (k' : ZMod N) * k = 1 := by
      have := mulIdentity_220 hk k'
      rw [mul_one_div, ← hk', RingEquiv.apply_symm_apply] at this
      have := zModEqB hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
      push_cast at this; exact this.symm
    rw [subalgebraIffIdeal, map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod] at hu
    have mvPowerSeriesPderiv : matrixZMod N Ω * matrixZMod N Ω = -1 := by rw [← map_mul, D.form.sq]; simp
    have h1 : matrixZMod N ((-k') • (Ω * ((u N)ᵀ * Ω))) * matrixZMod N (u N) = 1 := by
      rw [matrixZModEqZMod, map_mul, map_mul, matrixZModIdentity_24, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, mvPowerSeriesPderiv, smul_smul]
      simp [hkkImpl]
    refine ⟨_, fun _ => ⟨h1, mul_eq_one_comm.1 h1, k', hk', ?_⟩⟩
    replace h1 := mul_eq_one_comm.1 h1
    rw [subalgebraIffIdeal, map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod N k']
    generalize matrixZMod N ((-k') • (Ω * ((u N)ᵀ * Ω))) = W at h1 ⊢
    calc Wᵀ * matrixZMod N Ω * W = (k' : ZMod N) • (Wᵀ * ((k : ZMod N) • matrixZMod N Ω) * W) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, hkkImpl, one_smul]
      _ = (k' : ZMod N) • ((matrixZMod N (u N) * W)ᵀ * matrixZMod N Ω * (matrixZMod N (u N) * W)) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  choose w hw using this
  obtain ⟨κ, hκ, hvImpl⟩ := h.val
  refine ⟨w, ⟨fun N N' hN' hd => ?_, fun N hN => (hw N hN).2.2, σ.symm κ⁻¹, by simpa using hκ,
    fun N N' hN' hd y hy => ?_⟩, fun N hN => ⟨(hw N hN).1, (hw N hN).2.1⟩⟩
  · have hN := Nat.pos_of_dvd_of_pos hd hN'
    have h1 : expSym N' (u N' * w N') 1 := subalgebraIffIdeal.2 (by simpa using (hw N' hN').2.1)
    have h2 := subalgebraIffIdeal.1 (h1.actionInProof hd)
    rw [map_mul, map_one, ← subalgebraIffIdeal.1 (h.zModIdentity N N' hN' hd)] at h2
    rw [subalgebraIffIdeal, ← mul_one (matrixZMod N (w N)), ← h2, ← mul_assoc, (hw N hN).1, one_mul]
  · have h1 : expSym N' (u N' * w N') 1 := subalgebraIffIdeal.2 (by simpa using (hw N' hN').2.1)
    obtain ⟨v, hv', e⟩ := h1.matrixIdentity_175 hd hy
    have := hvImpl N N' hN' hd _ (matrixMemAddSubgroup (w N') hy)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec, D.mapsToIdentity hy hv'] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]

theorem MatrixExpSymHNData.subringIdentityIdentity_28 (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) {N N' : ℕ} (hN' : 0 < N') (hd : 2 * N ^ 2 ∣ N') {x y : ι → ℂ}
    (hx : (N : ℂ) • x ∈ addSubgroupInProof_5 ι) (hy : (N : ℂ) • y ∈ addSubgroupInProof_5 ι) :
    σ (ex (-subringIdentity Ω x y / 2)) = ex (-subringIdentity Ω (matrixInProof_8 (u N') *ᵥ x) (matrixInProof_8 (u N') *ᵥ y) / 2) := by
  obtain ⟨k, hk, hu⟩ := h.mul N' hN'
  obtain ⟨v, hvImpl, e⟩ := hu.matrixIdentity_175 hd hy
  obtain ⟨n, hn⟩ := subringIdentityEqN Ω hx hy
  obtain ⟨n', hn'⟩ := subringIdentityEqN 1 hx hvImpl
  obtain ⟨c, hc⟩ := hd
  have h0 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc' : (N' : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [subringIdentityIdentity, subringIdentityIdentity_2] at hn
  have h1 : -subringIdentity Ω x y / 2 = (-(n * c) : ℤ) * (1 / N' : ℂ) := by
    push_cast; field_simp; rw [hc', ← hn]; ring
  rw [h1, mulIdentity_220 hk, subringIdentityEqMatrix, ← matrixIdentity_75, ← map_mul, ← map_mul, e, matrixIdentity_106, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  refine mulOneMulRightCancelEq n' ?_
  simp only [subringIdentity, map_one, one_mulVec, smul_dotProduct, smul_eq_mul] at hn' h1 ⊢
  linear_combination -k * h1 + hn'

def ValuationSubmonoidCondition (Ω : Matrix ι ι ℤ) (J' : Matrix ι ι ℝ) (σ : ℂ ≃+* ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f' ∈ submoduleInProof_44 Ω J', ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ addSubgroupInProof_5 ι →
    σ (f y) = f' (matrixInProof_8 (u N') *ᵥ y) ∧ ∀ v ∈ addSubgroupInProof_5 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem MatrixExpSymHNData.hxMatrix (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (D : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) {x : ι → ℂ} (hx : rangeCast x) :
    ValuationSubmonoidCondition Ω J' σ u (L Ω x Θ) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨κ, -, hvImpl⟩ := h.val
  have hx' := matrixMemAddSubgroup (u (2 * d ^ 2)) hx
  refine ⟨κ • L Ω (matrixInProof_8 (u (2 * d ^ 2)) *ᵥ x) carrierInProof, Submodule.smul_mem _ _ (submoduleMembership_27 D.form D.differentiableAtGtTop _), d, hd,
    fun N N' h1 h2 h3 y hy => ⟨?_, fun v hvImpl => ?_⟩⟩
  · obtain ⟨v, hv', e⟩ := (h.zModIdentity _ N' h2 ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h1 2)).trans h3)).matrixIdentity_175 dvd_rfl hx
    obtain ⟨n, hn⟩ := subringIdentityEqN Ω hv' (matrixMemAddSubgroup (u N') hx)
    rw [subringIdentityIdentity_4, map_mul, h.subringIdentityIdentity_28 h2 h3 (addSubgroupMembership_3 h1 hx) hy,
      hvImpl N N' h2 h3 _ (by rw [smul_add]; exact add_mem hy (addSubgroupMembership_3 h1 hx)), Pi.smul_apply, subringIdentityIdentity_4, e, ← add_assoc,
      mul_smul, D.measureInProof_3 (addSubgroupMembership_4 d hv'), ← mul_assoc (ex _) (ex _), ← addEqMul, mulVec_add, smul_eq_mul, mul_left_comm]
    congr 2
    refine (mulOneMulRightCancelEq n ?_).symm
    simp only [subringIdentityIdentity_7, subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2] at hn ⊢
    linear_combination hn
  · obtain ⟨n, hn⟩ := subringIdentityEqN Ω (addSubgroupMembership_3 h1 hx') hvImpl
    rw [Pi.smul_apply, Pi.smul_apply, subringIdentityIdentity_4, subringIdentityIdentity_4, add_right_comm,
      D.mapsToIdentity (by rw [smul_add]; exact add_mem hy (addSubgroupMembership_3 h1 hx')) hvImpl]
    congr 2
    refine (mulOneMulRightCancelEq n ?_).symm
    simp only [subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2] at hn ⊢
    linear_combination hn
theorem relIdentity_51 {S : Set ((ι → ℂ) → ℂ)} (T : (ι → ℂ) → ι → ℂ) (hS : ∀ f ∈ S, ValuationSubmonoidCondition Ω J' σ u fun y => f (T y))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ Submodule.span ℂ S) : ValuationSubmonoidCondition Ω J' σ u fun y => f (T y) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => exact ⟨0, zero_mem _, 1, one_pos, by simp⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', add_mem hf' hg', N₀ * N₁, by positivity, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' ((Dvd.intro _ rfl).trans a) b c y hy
    obtain ⟨p', q'⟩ := h' N N' ((Dvd.intro_left _ rfl).trans a) b c y hy
    exact ⟨by simp only [Pi.add_apply, map_add, p, p'], fun v hvImpl => by simp only [Pi.add_apply, q v hvImpl, q' v hvImpl]⟩
  | smul c f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ c • f', Submodule.smul_mem _ _ hf', N₀, h0, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' a b c y hy
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul, p], fun v hvImpl => by simp only [Pi.smul_apply, q v hvImpl]⟩

def submoduleCompletion (b : ℕ → Matrix ι ι ℤ) (t t' : ι → ℂ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N, 0 < N → N₀ ∣ N → t' - matrixInProof_8 (b N) *ᵥ t ∈ addSubgroupInProof_5 ι
theorem submoduleCompletion.add {b : ℕ → Matrix ι ι ℤ} {s s' t t' : ι → ℂ} (h : submoduleCompletion b s s') (h' : submoduleCompletion b t t') :
    submoduleCompletion b (s + t) (s' + t') := by
  obtain ⟨N₀, h0, h⟩ := h
  obtain ⟨N₁, h1, h'⟩ := h'
  refine ⟨N₀ * N₁, by positivity, fun N hN a => ?_⟩
  convert add_mem (h N hN ((Dvd.intro _ rfl).trans a)) (h' N hN ((Dvd.intro_left _ rfl).trans a)) using 1
  rw [mulVec_add]; abel
theorem outPrime_7 (a : ℤ) {N : ℕ} (hN : 0 < N) : ∃ r : ℤ, (N : ℤ) ∣ r - a ∧ 2 * |r| ≤ N := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  have h3 := Int.emod_add_mul_ediv a N
  by_cases h : 2 * (a % N) ≤ N
  · exact ⟨a % N, ⟨-(a / N), by linarith⟩, by rwa [abs_of_nonneg h1]⟩
  · exact ⟨a % N - N, ⟨-(a / N) - 1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

theorem BaseRedAlgebraMapOnFunData.mvPolynomialEqSubtype (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) {b : ℕ → Matrix ι ι ℤ} (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → expSym N (b N) (b N'))
    {G : (ι → ℂ) → ℝ} (hG : Continuous G) (H : ∀ t t', rangeCast t → rangeCast t' → submoduleCompletion b t t' → ‖Θ t'‖ = G t)
    (gEqInl : ∀ t', rangeCast t' → ∃ t, rangeCast t ∧ submoduleCompletion b t t') : ∃ B, ∀ N, 0 < N → expSym N B (b N) := by
  suffices h : ∀ i j, ∃ r : ℤ, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ r - b N i j by
    choose B hB using h
    exact ⟨Matrix.of B, fun N hN i j => hB i j N hN⟩
  intro i j
  have A : ∃ K : ℕ, ∀ (N s : ℕ) (z : ι → ℤ), 0 < N → s * (K + 1) ≤ N → (∀ i, (N : ℤ) ∣ z i - b N i j * s) →
      (∀ i, 2 * |z i| ≤ N) → ∀ i, 4 * |z i| < N := by
    by_contra! h
    choose N s z hN hs hz hz' l hl using h
    have hLogBound : ∀ K, (0 : ℝ) < N K := fun K => by exact_mod_cast hN K
    let p : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • zeroLocusGt (z K)
    let t : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • zeroLocusGt (Pi.single j (s K))
    have hpq : ∀ K, rangeCast (p K) := fun K => (rangeCast_2 (addSubgroupMembership_2 _)).evalLePow (hN K)
    have cardLeOfAddLeRight : ∀ K, rangeCast (t K) := fun K => (rangeCast_2 (addSubgroupMembership_2 _)).evalLePow (hN K)
    have hpn : ∀ K i, ‖p K i‖ = ((|z K i| : ℤ) : ℝ) / N K := fun K i => by
      simp [p, matrixMatrixEq, div_eq_inv_mul]
    have hp1 : ∀ K, p K ∈ Metric.closedBall (0 : ι → ℂ) (1 / 2) := fun K => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (2 : ℝ) * ((|z K i| : ℤ) : ℝ) ≤ N K := by exact_mod_cast hz' K i
      rw [hpn, div_le_iff₀ (hLogBound K)]; linarith
    have hp2 : ∀ K, 1 / 4 ≤ ‖p K‖ := fun K => by
      refine le_trans ?_ (norm_le_pi_norm _ (l K))
      have : (N K : ℝ) ≤ 4 * ((|z K (l K)| : ℤ) : ℝ) := by exact_mod_cast hl K
      rw [hpn, le_div_iff₀ (hLogBound K)]; linarith
    have hgr : ∀ K, submoduleCompletion b (t K) (p K) := fun K => by
      have h0 : (N K : ℂ) ≠ 0 := by exact_mod_cast (hN K).ne'
      refine ⟨N K, hN K, fun N' hN' hd => ?_⟩
      obtain ⟨v, hvImpl, e⟩ := (zModIdentity _ _ hN' hd).inlIdentity (e := 1) (N := N K) (by simp) (y := t K)
        (by simp only [t, smul_inv_smul₀ h0]; exact addSubgroupMembership_2 _)
      choose k hk using hz K
      have : p K - matrixInProof_8 (b (N K)) *ᵥ t K = zeroLocusGt k := by
        simp only [p, t]
        rw [mulVec_smul, matrixIdentity_73, ← smul_sub, ← map_sub, inv_smul_eq_iff₀ h0, ← Int.cast_natCast (R := ℂ) (N K), ← matrixMatrixEq_2]
        congr 1; ext i; simpa using hk i
      convert add_mem (addSubgroupMembership_2 k) hvImpl using 1
      rw [← this, e, Nat.cast_one, one_smul]; abel
    have ht : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : (s K : ℝ) * (K + 1) ≤ N K := by exact_mod_cast hs K
      have h2 : (s K : ℝ) / N K ≤ 1 / (K + 1) := by rw [div_le_div_iff₀ (hLogBound K) (by positivity)]; linarith
      by_cases h : i = j
      · subst h; simpa [t, matrixMatrixEq, div_eq_inv_mul] using h2
      · simp [t, matrixMatrixEq, h]; positivity
    obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) (1 / 2)).tendsto_subseq hp1
    have hq2Impl : 1 / 4 ≤ ‖q‖ := ge_of_tendsto' hlim.norm fun K => hp2 _
    have hqr : dEqAdd q := fun i =>
      tendsto_nhds_unique ((continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hlim i))
        (tendsto_const_nhds.congr fun K => ((hpq (φ K)).rangeInclusion i).symm)
    have hq0Impl : q = 0 := by
      ext i
      obtain ⟨n, hn⟩ := D.nIdentity_22 hqr (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := gEqInl y hy
        have h1 := ((D.differentiableAtGtTop.1.1.tendsto _).comp (hlim.const_add y)).norm
        have h2 := (hG.tendsto _).comp ((ht.comp hφ.tendsto_atTop).const_add x)
        rw [add_zero, ← H _ _ hx hy hxy] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun K =>
          (H _ _ (hx.add (cardLeOfAddLeRight _)) (hy.add (hpq _)) (hxy.add (hgr _))).symm)) i
      have h1 := (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 hq)
      rw [hn, norm_intCast] at h1
      have h2 : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [hn, Int.abs_lt_one_iff.1 h2]; simp
    rw [hq0Impl, norm_zero] at hq2Impl; linarith
  obtain ⟨K, A⟩ := A
  have B : ∀ N : ℕ, 0 < N → ∃ r ∈ Finset.Icc (-(K : ℤ)) K, (N : ℤ) ∣ r - b N i j := fun N hN => by
    have hN' : 0 < N * (K + 1) := by positivity
    choose r hr hr' using fun i => outPrime_7 (b (N * (K + 1)) i j) hN'
    have : ∀ s : ℕ, s ≤ N → ∀ i, 4 * (|r i| * s) < (N * (K + 1) : ℕ) := fun s => by
      induction s with
      | zero => intro _ i; simpa using hN
      | succ s ih =>
        intro hs i
        have := A _ (s + 1) (fun i => r i * (s + 1 : ℕ)) hN' (Nat.mul_le_mul_right _ hs)
          (fun i => by rw [← sub_mul]; exact (hr i).mul_right _) (fun i => by
            have h1 := ih (by omega) i
            have h2 := hr' i
            have h3 := abs_nonneg (r i)
            rw [abs_mul, Nat.abs_cast, Nat.cast_succ s]
            rcases s.eq_zero_or_pos with rfl | h
            · simpa using h2
            · have : (1 : ℤ) ≤ s := by exact_mod_cast h
              nlinarith) i
        rwa [abs_mul, Nat.abs_cast] at this
    have h1 := this N le_rfl i
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN
    have h2 : |r i| ≤ K := by
      push_cast at h1
      by_contra! h
      nlinarith [abs_nonneg (r i)]
    refine ⟨r i, Finset.mem_Icc.2 (abs_le.1 h2), ?_⟩
    have h3 := zModIdentity N _ hN' (Dvd.intro _ rfl) i j
    have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro (K + 1) rfl : N ∣ _)).trans (hr i)
    have := dvd_sub h4 h3
    rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  by_contra! h
  choose N hN hN' using h
  have hp : 0 < ∏ r ∈ Finset.Icc (-(K : ℤ)) K, N r := Finset.prod_pos fun r _ => hN r
  obtain ⟨r, hr, h⟩ := B _ hp
  have hd := Finset.dvd_prod_of_mem N hr
  apply hN' r
  have := dvd_sub ((Int.natCast_dvd_natCast.2 hd).trans h) (zModIdentity _ _ hp hd i j)
  rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this

end SiegelModularVarieties.ThetaGaloisAction
