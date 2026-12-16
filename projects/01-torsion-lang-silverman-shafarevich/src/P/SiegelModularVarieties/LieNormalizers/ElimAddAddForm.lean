import P.SiegelModularVarieties.LieNormalizers.DenseRangeDifferentiable
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure BaseRedAlgebraMapOnFunData (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : SubfieldWittVectorCondition Ω
  sq : J * J = -1
  sp : Jᵀ * matrixInProof_6 Ω + matrixInProof_6 Ω * J = 0
  mulEqSubmonoid : ∀ m, χ m * χ m = 1
  differentiableAtGtTop : Θ ∈ submoduleInProof_44 Ω J
  law : ∀ m, L Ω (zeroLocusGt m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ submoduleInProof_44 Ω J, (∀ m, L Ω (zeroLocusGt m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem SubfieldWittVectorCondition.self (h : SubfieldWittVectorCondition Ω) (x : ι → ℂ) : subringIdentity Ω x x = 0 := by linear_combination (1 / 2) * h.specIdentity_2 x x
theorem subringIdentityIff {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (subringIdentity Ω x y / 2) * f y := by
  have key : ∀ y, ex (subringIdentity Ω x y / 2) * ex (-subringIdentity Ω x y / 2) = 1 := fun y => by
    rw [← addEqMul, ← oneIdentity]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [subringIdentityIdentity_4, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (subringIdentity Ω x y / 2) * this - f (y + x) * key y
  · simp only [subringIdentityIdentity_4, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem matrixIdentity_714 (hJImpl : J * J = -1) (q : ι → ℂ) : matrixInProof_12 J *ᵥ (matrixInProof_12 J *ᵥ q + I • q) = I • (matrixInProof_12 J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, hJImpl, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace BaseRedAlgebraMapOnFunData
variable (D : BaseRedAlgebraMapOnFunData Ω χ J Θ)
include D
theorem mulEqSubringIdentity (m m' : ι → ℤ) : χ m * χ m' = ex (subringIdentity Ω (zeroLocusGt m) (zeroLocusGt m') / 2) * χ (m + m') := by
  have := subringIdentityIdentity_8 D.form (zeroLocusGt m) (zeroLocusGt m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem addEqOne (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.mulEqSubringIdentity m m
  rw [D.mulEqSubmonoid, D.form.self, zero_div, oneIdentity, one_mul] at this; exact this.symm
theorem oneIdentity_82 : χ 0 = 1 := by simpa using D.addEqOne 0
theorem addIdentity_393 (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.mulEqSubringIdentity m (m' + m')
  obtain ⟨n, hn⟩ := subringIdentityEqN Ω (addSubgroupMembership_2 m) (addSubgroupMembership_2 m')
  rw [D.addEqOne, map_add, subringIdentityIdentity_5, hn, add_self_div_two, mulEqPow] at this
  simpa using this.symm
theorem addEqSubringIdentity_2 (m : ι → ℤ) (y : ι → ℂ) : Θ (y + zeroLocusGt m) = χ m * ex (subringIdentity Ω (zeroLocusGt m) y / 2) * Θ y := subringIdentityIff.1 (D.law m) y
theorem measureInProof_3 {v : ι → ℂ} (hvImpl : v ∈ addSubgroupInProof_5 ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (subringIdentity Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := hvImpl
  rw [two_smul, ← map_add, D.addEqSubringIdentity_2, D.addEqOne, map_add, subringIdentityIdentity_7, add_self_div_two, one_mul]
theorem mapsToIdentity {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ addSubgroupInProof_5 ι) (hvImpl : v ∈ addSubgroupInProof_5 ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := subringIdentityEqN Ω hvImpl hy
  rw [mul_smul, D.measureInProof_3 (addSubgroupMembership_4 N hvImpl), subringIdentityIdentity, ← subringIdentityIdentity_2, hn, mulEqPow, one_mul]
theorem normIdentity_58 {y v : ι → ℂ} (hy : dEqAdd y) (hvImpl : v ∈ addSubgroupInProof_5 ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := subringIdentityEqZero_5 Ω (rangeCast_2 hvImpl).rangeInclusion hy
  obtain ⟨m, rfl⟩ := hvImpl
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.mulEqSubmonoid m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.addEqSubringIdentity_2, norm_mul, norm_mul, h2, expIdentity_10]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, dEqAdd r ∧ matrixInProof_12 J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨fderivEqZero ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, rangeCastDen _, matrixIdentity_714 D.sq (fderivEqZero fun i => (y i).im), ?_⟩
  rw [matrixIdentity_257]; ext i; apply Complex.ext <;> simp [fderivEqZero]

theorem nIdentity_22 {p : ι → ℂ} (hp : dEqAdd p) (h : ∀ y, rangeCast y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.differentiableAtGtTop.1.1
  have hf := submoduleMembership_27 D.form D.differentiableAtGtTop p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, hvImpl, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := denseRangeCast (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v hvImpl, D.differentiableAtGtTop.2 v hvImpl, norm_mul, norm_mul, hfd, subringIdentityIdentity_4, norm_mul, this, expIdentity_10 (-subringIdentity Ω p r / 2)]
    simp [subringIdentityEqZero_5 Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.differentiableAtGtTop.1.2 y q
    have hNeInProof : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (hNeInProof.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (hNeInProof.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, hNeInProof] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, subringIdentityIdentity_4, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (zeroLocusGt m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.mulEqSubmonoid m)
  rw [hfd, subringIdentityIdentity_4, subringIdentityIdentity_4, add_right_comm, D.addEqSubringIdentity_2, D.addEqSubringIdentity_2] at h5
  obtain ⟨n, hn⟩ := expIdentity_7 (a := -subringIdentity Ω p (y + zeroLocusGt m) / 2 + subringIdentity Ω (zeroLocusGt m) (y + p) / 2)
    (b := -subringIdentity Ω p y / 2 + subringIdentity Ω (zeroLocusGt m) y / 2) (by
      rw [addEqMul, addEqMul]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have h6Impl : subringIdentity Ω p (zeroLocusGt m) = p i := by
    rw [← matrixIdentity_73, D.form.evalIdentity_3]; simp [dotProduct, matrixMatrixEq, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [subringIdentityIdentity_5] at hn
  push_cast; linear_combination -hn - h6Impl + (1 / 2) * D.form.specIdentity_2 p (zeroLocusGt m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleInProof_44 Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (zeroLocusGt (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, rangeCast x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (zeroLocusGt m) with hM
  have hMulEqOne_2 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := subringIdentityEqN Ω (addSubgroupMembership_2 m) (addSubgroupMembership_2 m')
    simp only [hM, LinearMap.smul_apply, map_smul, subringIdentityIdentity_8 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← addEqMul, add_halves, mulEqPow]
    have h2 := D.mulEqSubringIdentity m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let grpOver : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + grpOver m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + grpOver m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, grpOver, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + grpOver m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.addEqOne, one_smul]
    rw [hMulEqOne_2, h1, ← hMulEqOne_2, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.oneIdentity_82, fIdentity_20, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have seqInProof : ∀ m, ψ (k ⬝ᵥ grpOver m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (grpOver m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := matrixInProof_8 (-Ω) *ᵥ ((e : ℂ)⁻¹ • zeroLocusGt (lift k)) with hx
  have hxq : rangeCast x := ((rangeCast_2 (addSubgroupMembership_2 _)).evalLePow (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ grpOver m) = ex (subringIdentity Ω (zeroLocusGt m) x) := fun m => by
    have : k ⬝ᵥ grpOver m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, grpOver]
    rw [this, hx, D.form.evalIdentity_3, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, matrixMatrixEq, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ submoduleInProof_44 Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (submoduleMembership_27 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (submoduleMembership_27 D.form hGH x) fun m => by
    conv_rhs => rw [← seqInProof m]
    simp only [hM, LinearMap.smul_apply, map_smul, subringIdentityIdentity_8 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (subringIdentity Ω (zeroLocusGt m) x) * ex (subringIdentity Ω x (zeroLocusGt m) / 2) = ex (subringIdentity Ω (zeroLocusGt m) x / 2) := by
      rw [← addEqMul]; congr 1; linear_combination (1 / 2) * D.form.specIdentity_2 x (zeroLocusGt m)
    linear_combination -this - ex (subringIdentity Ω (zeroLocusGt m) x) * ex (subringIdentity Ω x (zeroLocusGt m) / 2) * D.mulEqSubmonoid m
  have hc0 : c ≠ 0 := fun h => valueNeZero_138 x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, subringIdentityIdentity_8 D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (rangeCast_2 (addSubgroupMembership_2 _)), rfl⟩)))
end BaseRedAlgebraMapOnFunData

theorem subringIdentityIdentity_21 (x y : ι ⊕ ι → ℂ) :
    subringIdentity (fromBlocks Ω 0 0 Ω) x y = subringIdentity Ω (x ∘ .inl) (y ∘ .inl) + subringIdentity Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [subringIdentity, dotProduct, mulVec, matrixIdentity_70]
theorem matrixIff_44 (v : ι ⊕ ι → ℂ) : matrixInProof_12 (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    matrixInProof_12 J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ matrixInProof_12 J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, matrixIdentity_199]
theorem BaseRedAlgebraMapOnFunData.inlMemInr (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) : BaseRedAlgebraMapOnFunData (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have hMLeR_2 : matrixInProof_6 (fromBlocks Ω 0 0 Ω) = fromBlocks (matrixInProof_6 Ω) 0 0 (matrixInProof_6 Ω) := by
    ext (i | i) (j | j) <;> simp [matrixIdentity_214]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v hvImpl y => ?_⟩, fun m => subringIdentityIff.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.equivPerm_3, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [hMLeR_2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.mulEqSubmonoid (m ∘ .inl) + D.mulEqSubmonoid (m ∘ .inr)
  · have := (D.differentiableAtGtTop.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.differentiableAtGtTop.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (matrixIff_44 v).1 hvImpl
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.differentiableAtGtTop.2 _ h1, D.differentiableAtGtTop.2 _ h2, subringIdentityIdentity_21, neg_add, add_div, addEqMul]; ring
  · change Θ (y ∘ .inl + zeroLocusGt (m ∘ .inl)) * Θ (y ∘ .inr + zeroLocusGt (m ∘ .inr)) = _
    rw [D.addEqSubringIdentity_2, D.addEqSubringIdentity_2, subringIdentityIdentity_21, add_div, addEqMul]
    change _ = _ * (ex (subringIdentity Ω (zeroLocusGt (m ∘ .inl)) _ / 2) * ex (subringIdentity Ω (zeroLocusGt (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v hvImpl y => ?_⟩ fun m => subringIdentityIff.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((matrixIff_44 _).2 ⟨hvImpl, by simp⟩) (Sum.elim y z)
        rw [subringIdentityIdentity_21] at this
        simpa [subringIdentityEqZero, ← Sum.elim_add_add] using this
      · have := subringIdentityIff.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : zeroLocusGt (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (zeroLocusGt m) 0 := by ext (i | i) <;> simp [matrixMatrixEq]
        rw [h, subringIdentityIdentity_21] at this
        simpa [subringIdentityEqZero, ← Sum.elim_add_add, D.oneIdentity_82] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v hvImpl y => ?_⟩ fun m => subringIdentityIff.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((matrixIff_44 _).2 ⟨by simp, hvImpl⟩) (Sum.elim y₀ y)
        rw [subringIdentityIdentity_21] at this
        simpa [subringIdentityEqZero, ← Sum.elim_add_add] using this
      · have := subringIdentityIff.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : zeroLocusGt (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (zeroLocusGt m) := by ext (i | i) <;> simp [matrixMatrixEq]
        rw [h, subringIdentityIdentity_21] at this
        simpa [subringIdentityEqZero, ← Sum.elim_add_add, D.oneIdentity_82] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end SiegelModularVarieties.ThetaGaloisAction
