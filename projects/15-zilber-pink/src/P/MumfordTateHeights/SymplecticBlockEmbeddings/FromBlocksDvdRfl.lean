import P.SiegelModularVarieties.LieNormalizers.CenterInvariant
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem BaseRedAlgebraMapOnFunData.addEqSubringIdentity_4 (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + zeroLocusGt m) Θ = (ex (-subringIdentity Ω x (zeroLocusGt m) / 2) * χ m) • L Ω x Θ := by
  have := subringIdentityIdentity_8 D.form x (zeroLocusGt m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← addEqMul, neg_div, neg_add_cancel, oneIdentity, one_smul]
theorem BaseRedAlgebraMapOnFunData.addIdentity_450 (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ addSubgroupInProof_5 ι) (hvImpl : v ∈ addSubgroupInProof_5 ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := subringIdentityEqN Ω hx hvImpl
  obtain ⟨m, hm⟩ := addSubgroupMembership_4 N hvImpl
  rw [mul_smul, two_smul, ← hm, ← map_add, D.addEqSubringIdentity_4, D.addEqOne, map_add, subringIdentityIdentity_5, hm, subringIdentityIdentity_2, ← subringIdentityIdentity, hn,
    mulOneMulRightCancelEq (b := 0) (-n) (by push_cast; ring), oneIdentity, one_mul, one_smul]
theorem BaseRedAlgebraMapOnFunData.matrixIdentity_428 (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : expSym N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ addSubgroupInProof_5 ι) : L Ω (matrixInProof_8 X *ᵥ x) Θ = L Ω (matrixInProof_8 Y *ᵥ x) Θ := by
  obtain ⟨v, hvImpl, e⟩ := h.matrixIdentity_175 hd hx
  rw [e, D.addIdentity_450 (matrixMemAddSubgroup Y hx) hvImpl]
theorem polynomialDvdP_2 {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem addMemAddSubgroup_3 {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ addSubgroupInProof_5 ι) (hy : c • y ∈ addSubgroupInProof_5 ι) : c • (x + y) ∈ addSubgroupInProof_5 ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ addSubgroupInProof_5 ι → σ (Θ y) = κ * carrierInProof (matrixInProof_8 (u N') *ᵥ y)
def submonoidInProof_3 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ addSubgroupInProof_5 ι → σ (L Ω x Θ y) = c * L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ x) carrierInProof y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ carrierInProof u κ) (hN : 0 < N) : submonoidInProof_3 Ω σ Θ carrierInProof u N 0 0 κ := fun x hx => by
  simpa [subringIdentityIdentity_4, subringIdentityEqZero_2, oneIdentity] using h.2 N _ (by positivity) dvd_rfl x hx
theorem submonoidInProof_3.at (p : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ addSubgroupInProof_5 ι) :
    σ (L Ω x Θ y) = c * L Ω (matrixInProof_8 (u M') *ᵥ x) carrierInProof y' := by
  rw [p x (addSubgroupMembership_3 hd hx), ← D'.matrixIdentity_428 (h.zModIdentity _ _ (by positivity) (polynomialDvdP_2 hd)) dvd_rfl hx,
    D'.matrixIdentity_428 (h.zModIdentity _ _ h0 hd') dvd_rfl hx]
theorem submonoidInProof_3.mulIdentity_10 (p : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : submonoidInProof_3 Ω σ Θ carrierInProof u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem submonoidInProof_3.pImpl (p : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (F : SubfieldWittVectorCondition Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ addSubgroupInProof_5 ι) (hx : (N : ℂ) • x ∈ addSubgroupInProof_5 ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ t) (L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ x) carrierInProof) y' := by
  have e : ∀ a b, subringIdentity Ω a b = -subringIdentity Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.specIdentity_2 a b)
  rw [subringIdentityIdentity_8 F, subringIdentityIdentity_8 F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (addMemAddSubgroup_3 ht hx), e t, e (_ *ᵥ t),
    h.subringIdentityIdentity_28 (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem submonoidInProof_3.algebraicIndependentEqZero (p : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (F : SubfieldWittVectorCondition Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ addSubgroupInProof_5 ι) : submonoidInProof_3 Ω σ Θ carrierInProof u N (y + t) (y' + matrixInProof_8 (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-subringIdentity Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-subringIdentity Ω t y / 2))) := fun x hx => by
  have := p.pImpl h F hN ht hx
  rw [subringIdentityIdentity_4, subringIdentityIdentity_4 _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (valueNeZero _)), mul_comm, this, mul_assoc]
theorem submonoidInProof_3.shift (p : submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y y' c) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) {v : ι → ℂ} (hvImpl : v ∈ addSubgroupInProof_5 ι) :
    submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * subringIdentity Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := subringIdentityEqN Ω hvImpl (matrixMemAddSubgroup (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize matrixInProof_8 _ *ᵥ x = z at hn
  rw [subringIdentityIdentity_4, subringIdentityIdentity_4, add_right_comm, mul_smul, D'.measureInProof_3 (addSubgroupMembership_4 N hvImpl), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← addEqMul, ← addEqMul]
  congr 2
  refine mulOneMulRightCancelEq (-n) ?_
  simp only [subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.specIdentity_2 z v

def SubmonoidAddSubgroupCondition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', ContinuousDifferentiableCondition f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c → submonoidInProof_3 Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ addSubgroupInProof_5 ι → ∀ v ∈ addSubgroupInProof_5 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem MatrixExpSymHNData.totalDegreeEqZero_2 (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (D : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, rangeCast x ∧ f = L Ω x Θ}) : SubmonoidAddSubgroupCondition Ω σ Θ carrierInProof u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := matrixMemAddSubgroup (u (2 * d ^ 2)) hx
    refine ⟨_, (submoduleMembership_27 D.form D.differentiableAtGtTop (matrixInProof_8 (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v hvImpl => ?_⟩⟩
    · rw [p.pImpl h D.form hN ht (addSubgroupMembership_3 h1 hx), D.matrixIdentity_428 (h.zModIdentity _ _ (by positivity) (polynomialDvdP_2 h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := subringIdentityEqN Ω (addSubgroupMembership_3 h1 hx') hvImpl
      rw [subringIdentityIdentity_4, subringIdentityIdentity_4, add_right_comm, D.mapsToIdentity (addMemAddSubgroup_3 hy (addSubgroupMembership_3 h1 hx')) hvImpl]
      congr 1
      refine (mulOneMulRightCancelEq n ?_).symm
      simp only [subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, continuousConstDifferentiableConstGt 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v hvImpl => by simp only [Pi.add_apply, q y hy v hvImpl, q' y hy v hvImpl]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (continuousConstDifferentiableConstGt _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v hvImpl => by simp only [Pi.smul_apply, q y hy v hvImpl]⟩

theorem frameSubring {χ₁ χ₂ centerInvariantMatrix_3 centerInvariantMatrix_4 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' centerInvariantMatrix : Matrix ι ι ℝ} {carrierInProof_14 hOneNeZero centerInvariantMatrix_2 carrierInProof_37 : (ι → ℂ) → ℂ}
    {u₁ lamSubmodule : ℕ → Matrix ι ι ℤ} (D₁ : BaseRedAlgebraMapOnFunData Ω χ₁ J₁ carrierInProof_14) (D₂ : BaseRedAlgebraMapOnFunData Ω χ₂ J₂ hOneNeZero) (D₁' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_3 J₁' centerInvariantMatrix_2)
    (D₂' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_4 centerInvariantMatrix carrierInProof_37) (h₁ : MatrixExpSymHNData Ω σ carrierInProof_14 centerInvariantMatrix_2 u₁) (h₂ : MatrixExpSymHNData Ω σ hOneNeZero carrierInProof_37 lamSubmodule) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ carrierInProof_14 centerInvariantMatrix_2 u₁ κ₁) (v₂ : Val σ hOneNeZero carrierInProof_37 lamSubmodule κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hJImpl : matrixInProof_6 A * J₁ = J₂ * matrixInProof_6 A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → expSym N (lamSubmodule N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      submonoidInProof_3 Ω σ carrierInProof_14 centerInvariantMatrix_2 u₁ (N * N₀) y y' c →
      submonoidInProof_3 Ω σ hOneNeZero carrierInProof_37 lamSubmodule N ((D : ℂ)⁻¹ • matrixInProof_8 A *ᵥ y) ((D : ℂ)⁻¹ • matrixInProof_8 B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := matrixIdentity_233 hD hA
  have hβ := matrixIdentity_233 hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • matrixInProof_8 A with sumBound
  set β := (D : ℂ)⁻¹ • matrixInProof_8 B with hSqrtBound_3
  obtain ⟨i1Impl, i2Impl⟩ := fromBlocksEqNorm hF ha
  have hMatrixIdentity_116 : -(matrixInProof_8 Ω * aᵀ * matrixInProof_8 Ω) = (D : ℂ)⁻¹ • matrixInProof_8 (-(Ω * Aᵀ * Ω)) := by simp [sumBound, matrixIdentity_75]
  rw [hMatrixIdentity_116] at i1Impl i2Impl
  generalize -(Ω * Aᵀ * Ω) = A' at i1Impl i2Impl
  set a' := (D : ℂ)⁻¹ • matrixInProof_8 A' with matrixInProof_997
  have ha' : a'ᵀ * matrixInProof_8 Ω * a' = matrixInProof_8 Ω := by
    calc a'ᵀ * matrixInProof_8 Ω * a' = (a * a')ᵀ * matrixInProof_8 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [i2Impl]; simp
  have hInrEqEval : a * matrixInProof_12 J₁ = matrixInProof_12 J₂ * a := by
    rw [sumBound, smul_mul_assoc, mul_smul_comm, ← matrixIdentity_55, ← map_mul, ← map_mul, hJImpl]
  have hMulEqEqNegOfAddEqZeroLeft : a' * matrixInProof_12 J₂ = matrixInProof_12 J₁ * a' := by
    rw [← mul_one (a' * _), ← i2Impl, ← mul_assoc, mul_assoc a', ← hInrEqEval, ← mul_assoc, i1Impl, one_mul]
  have hp := D₂.proj (submoduleMembership_38 ha' hMulEqEqNegOfAddEqZeroLeft D₁.differentiableAtGtTop) (fun h => D₁.ne (funext fun y => by
      simpa [i1Impl] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ zeroLocusGt (((2 * D : ℕ) : ℤ) • m) = zeroLocusGt (A' *ᵥ m + A' *ᵥ m) := by
      rw [matrixMatrixEq_2, matrixInProof_997, mulVec_smul, smul_mulVec, smul_smul, matrixIdentity_73, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [mulVecAddStarIdentityGt ha', this, D₁.law, D₁.addEqOne, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.totalDegreeEqZero_2 D₁' (f := fun y => hOneNeZero (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [matrixInProof_997, smul_mulVec]; exact (hx.mul _).evalLePow hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, mulVecAddStarIdentityGt ha', mulVec_mulVec, i1Impl, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.fderivIdentity D₁'
  have hallImpl : G = (κ₂ / κ₁) • fun y => carrierInProof_37 (β *ᵥ y) := by
    refine funext (ContinuousDifferentiableCondition.mvPolynomialEqAeval_4 hG ((continuousConstDifferentiableConstGt _).mul (by simpa using D₂'.differentiableAtGtTop.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.evalLePow hD
    replace ht := addSubgroupMembership_3 (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ addSubgroupInProof_5 ι := by
      have := addSubgroupMembership_4 D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (matrixMemAddSubgroup (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, hvImpl, e⟩ := (subalgebraIffIdeal.2 (by simpa using (hw _ c).2) : expSym _ (u₁ _ * w _) 1).matrixIdentity_175 dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (subalgebraIffIdeal.2 (by
      rw [map_mul, subalgebraIffIdeal.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        expSym (2 * (N * N₀) ^ 2) (lamSubmodule (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).matrixIdentity_175 dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (matrixMemAddSubgroup A (matrixMemAddSubgroup (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (matrixInProof_8 (lamSubmodule _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.mapsToIdentity (matrixMemAddSubgroup _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [subringIdentityIdentity_4, subringIdentityEqZero_2, neg_zero, zero_div, oneIdentity, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (matrixInProof_8 (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v hvImpl, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ addSubgroupInProof_5 ι := by
    have := addSubgroupMembership_4 N₀ (matrixMemAddSubgroup A' hx)
    rw [matrixInProof_997, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ addSubgroupInProof_5 ι := by
    have := addSubgroupMembership_4 D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.matrixIdentity_428 (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (matrixInProof_8 A), mulVec_smul (matrixInProof_8 (u₁ _)),
    mulVec_smul (matrixInProof_8 B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, i2Impl, one_mulVec] at e2
  rw [mulVecAddStarIdentityGt ha, mulVec_mulVec, i2Impl, one_mulVec, hallImpl, map_smul, Pi.smul_apply, mulVecAddStarIdentityGt hβ, ← e2,
    ← D₂'.matrixIdentity_428 (h₂.zModIdentity _ _ (by positivity) (polynomialDvdP_2 (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem fromBlocksEqInl (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [subringIdentityIdentity_4, subringIdentityIdentity_4, subringIdentityIdentity_4, subringIdentityIdentity_21, neg_add, add_div, addEqMul, mul_mul_mul_comm]; rfl
theorem matrixEqFromBlocks_3 (a b c d : Matrix ι ι ℤ) : matrixInProof_8 (fromBlocks a b c d) = fromBlocks (matrixInProof_8 a) (matrixInProof_8 b) (matrixInProof_8 c) (matrixInProof_8 d) := by
  ext (i | i) (j | j) <;> rfl
theorem mulEqMatrix_10 {p p' q q' : ι → ℂ} : submonoidInProof_3 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => carrierInProof (y ∘ .inl) * carrierInProof (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ addSubgroupInProof_5 ι → (N : ℂ) • z ∈ addSubgroupInProof_5 ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ x) carrierInProof p' * L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ z) carrierInProof q') := by
  simp only [submonoidInProof_3, fromBlocksEqInl, matrixEqFromBlocks_3, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem submonoidInProof_3.inlMemInr {q q' : ι → ℂ} {d : ℂ} (h : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h' : submonoidInProof_3 Ω σ Θ carrierInProof u N q q' d) :
    submonoidInProof_3 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => carrierInProof (y ∘ .inl) * carrierInProof (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  mulEqMatrix_10.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem submonoidEqC {p p' q q' : ι → ℂ} (h : submonoidInProof_3 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => carrierInProof (y ∘ .inl) * carrierInProof (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ addSubgroupInProof_5 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ addSubgroupInProof_5 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, submonoidInProof_3 Ω σ Θ carrierInProof u N p p' a ∧ submonoidInProof_3 Ω σ Θ carrierInProof u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := mulEqMatrix_10.1 h
  refine ⟨c * L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ z₀) carrierInProof q' / σ (L Ω z₀ Θ q), c * L Ω (matrixInProof_8 (u (2 * N ^ 2)) *ᵥ x₀) carrierInProof p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem submonoidInProof_3.const {c' : ℂ} (h : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h' : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ addSubgroupInProof_5 ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end SiegelModularVarieties.ThetaGaloisAction
