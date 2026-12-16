import P.MumfordTateHeights.SymplecticBlockEmbeddings.FromBlocksFromBlocksMultiply
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {Θ carrierInProof : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def idealMvPolynomial {a b : Type} (X : Matrix a b ℤ) : Matrix a b ℂ := X.map Int.cast
def subringInProof_28 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ i j, (X i j).im = 0
def MatrixAddSubgroupCondition_5 {a b : Type} (N : ℕ) (X Y : Matrix a b ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (X - Y) i j
theorem addSubgroupMembership_10 {a b : Type} [Fintype b] (X : Matrix a b ℤ) {c : ℂ} {v : b → ℂ} (h : c • v ∈ addSubgroupInProof_5 b) : c • idealMvPolynomial X *ᵥ v ∈ addSubgroupInProof_5 a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨X *ᵥ m, by rw [← mulVec_smul, ← hm]; ext i; simp [idealMvPolynomial, mulVec, dotProduct, matrixMatrixEq]⟩
theorem subringInProof_28.inlIdentity {a b : Type} [Fintype b] {X : Matrix a b ℂ} (h : subringInProof_28 X) {v : b → ℂ} (hvImpl : dEqAdd v) : dEqAdd (X *ᵥ v) :=
  fun i => by simp [mulVec, dotProduct, h i, hvImpl _]
theorem subringInProof_328 {a b : Type} (X : Matrix a b ℤ) : subringInProof_28 (idealMvPolynomial X) := fun _ _ => by simp [idealMvPolynomial]
theorem subringInProof_28.intermediateFieldGt {a b : Type} {X Y : Matrix a b ℂ} (h : subringInProof_28 X) (h' : subringInProof_28 Y) : subringInProof_28 (X - Y) := fun i j => by simp [h i j, h' i j]
def SubmoduleValuationConditionCondition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) (v v' : Matrix ι ρ ℂ)
    (s s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ) : Prop :=
  ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ addSubgroupInProof_5 ρ → submonoidInProof_3 Ω σ Θ carrierInProof u N (v *ᵥ m) ((v' - idealMvPolynomial (B K)) *ᵥ m)
    (κ * ex ((m ⬝ᵥ (s' - idealMvPolynomial (C K)) *ᵥ m + subringIdentity Ω (idealMvPolynomial (B K) *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
theorem addEqMul_48 {S : Matrix ρ ρ ℂ} {K : ℕ} (hK : 0 < K) (h : ∀ m, (K : ℂ) • m ∈ addSubgroupInProof_5 ρ → ex (m ⬝ᵥ S *ᵥ m / 2) = 1)
    (i j : ρ) : ∃ z : ℤ, S i j + S j i = 2 * K * z := by
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : ∀ n : ρ → ℤ, ∃ z : ℤ, zeroLocusGt n ⬝ᵥ S *ᵥ zeroLocusGt n = 2 * K ^ 2 * z := fun n => by
    obtain ⟨z, hz⟩ := aEqN (h ((K : ℂ)⁻¹ • zeroLocusGt n) (by rw [smul_inv_smul₀ h0]; exact addSubgroupMembership_2 n))
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hz
    exact ⟨z, by field_simp at hz; linear_combination hz⟩
  have h2 : ∀ i : ρ, zeroLocusGt (Pi.single i 1 : ρ → ℤ) = Pi.single i 1 := fun i => by ext; simp [matrixMatrixEq, Pi.single_apply]
  obtain ⟨a, ha⟩ := h1 (Pi.single i 1)
  obtain ⟨b, hb⟩ := h1 (Pi.single j 1)
  obtain ⟨c, hc⟩ := h1 (Pi.single i 1 + Pi.single j 1)
  simp only [map_add, h2, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul,
    col_apply] at ha hb hc
  exact ⟨K * (c - a - b), by push_cast; linear_combination hc - ha - hb⟩
theorem mulEqZero_65 (F : SubfieldWittVectorCondition Ω) (X : Matrix ι ρ ℤ) (m : ρ → ℂ) : m ⬝ᵥ idealMvPolynomial (Xᵀ * Ω * X) *ᵥ m = 0 := by
  have : idealMvPolynomial (Xᵀ * Ω * X) = (idealMvPolynomial X)ᵀ * matrixInProof_8 Ω * idealMvPolynomial X := by ext; simp [idealMvPolynomial, mul_apply, matrixIdentity_70]
  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]; exact F.self _

theorem MatrixValFromBlocksData.lift (S : MatrixValFromBlocksData Ω σ Θ carrierInProof u κ) {v : Matrix ι ρ ℂ} (hvImpl : subringInProof_28 v) (s : Matrix ρ ρ ℂ) {L₀ : ℕ} (hL : 0 < L₀) :
    ∃ (v' : Matrix ι ρ ℂ) (s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ), subringInProof_28 v' ∧ s'.IsSymm ∧
      B L₀ = 0 ∧ C L₀ = 0 ∧ (∀ N N', 0 < N' → N ∣ N' → MatrixAddSubgroupCondition_5 N (B N) (B N') ∧ MatrixAddSubgroupCondition_5 N (C N) (C N')) ∧
      (∀ N, 0 < N → C N - (C N)ᵀ = -((B N)ᵀ * Ω * B N)) ∧ SubmoduleValuationConditionCondition Ω σ Θ carrierInProof u κ v v' s s' B C := by
  obtain ⟨χ', J', D'⟩ := S.D'
  have : ∀ K j, ∃ w, dEqAdd w ∧ ∀ hK : 0 < K, (v.col j, w) ∈ S.mulMembership hK := fun K j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact ⟨0, fun _ => rfl, by simp⟩
    obtain ⟨w, c, a, b⟩ := S.existsSubmonoid hK (y := v.col j) fun i => hvImpl i j
    exact ⟨w, a, fun _ => ⟨fun i => hvImpl i j, a, c, b⟩⟩
  choose w wr hw using this
  let W : ℕ → Matrix ι ρ ℂ := fun K => (Matrix.of (w K))ᵀ
  have submoduleInProof_53 : ∀ K, subringInProof_28 (W K) := fun K i j => wr K j i
  have uniformPointsIffValuationSubring : ∀ K K', 0 < K' → K ∣ K' → ∃ Δ, W K = W K' + (2 * K : ℂ) • idealMvPolynomial Δ := fun K K' h hd => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    have : ∀ j, ∃ m, w K j = w K' j + (2 * K : ℂ) • zeroLocusGt m := fun j => by
      obtain ⟨a, b, c, p⟩ := hw K j hK
      obtain ⟨-, b', c', p'⟩ := hw K' j h
      obtain ⟨_, ⟨m, rfl⟩, e, -⟩ := S.toPIdentity hK a b' b (p'.mulIdentity_10 S.h D' (by omega) (Nat.mul_dvd_mul_left 2 hd)) p
      exact ⟨m, e⟩
    choose m hm using this
    exact ⟨(Matrix.of m)ᵀ, by ext i j; exact congrFun (hm j) i⟩
  have IsOpenConvexCondition : ∀ K, ∃ X, 0 < K → W K = W L₀ - idealMvPolynomial ((2 : ℤ) • X) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := uniformPointsIffValuationSubring K (K * L₀) (by positivity) (Dvd.intro _ rfl)
    obtain ⟨b, hb⟩ := uniformPointsIffValuationSubring L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl)
    exact ⟨(L₀ : ℤ) • b - (K : ℤ) • a, fun _ => by rw [ha, hb]; ext; simp [idealMvPolynomial, -zsmul_eq_mul]; ring⟩
  choose X hX using IsOpenConvexCondition
  let Q : ℕ → ℕ → (ρ → ℂ) → ℂ → Prop := fun N K m e => submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) (v *ᵥ m) (W K *ᵥ m)
    (κ * e * ex (-subringIdentity Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
  have s0 : ∀ a, σ (ex a) ≠ 0 := fun a => (map_ne_zero σ).2 (valueNeZero a)
  have mvPolynomialInProof := S.v.1
  have IsNoetherianRingIsAlgebraicCondition : ∀ N K : ℕ, 0 < N → 0 < K → N * N ∣ K → ∀ m, (N : ℂ) • m ∈ addSubgroupInProof_5 ρ → ∃ e, Q N K m e := by
    rintro N K hN hK hd m ⟨n, hn⟩
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : (v *ᵥ zeroLocusGt n, W K *ᵥ zeroLocusGt n) ∈ S.mulMembership hK := by
      convert (S.mulMembership hK).sum_mem fun j (_ : j ∈ Finset.univ) => (S.mulMembership hK).zsmul_mem (hw K j hK) (n j) using 1
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, matrixMatrixEq, W, mul_comm]
    obtain ⟨-, -, c, p⟩ := S.presheafMemLocalRing hN hK hd h1
    simp only [hn, mulVec_smul, inv_smul_smul₀ h0] at p
    refine ⟨c * σ (ex (m ⬝ᵥ s *ᵥ m / 2)) / κ / ex (-subringIdentity Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2), ?_⟩
    convert p using 1
    have := s0 (m ⬝ᵥ s *ᵥ m / 2)
    have := valueNeZero (-(subringIdentity Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2))
    field_simp
  have valuationSubringInProof_4 : ∀ {N K m e e'}, dEqAdd m → Q N K m e → Q N K m e' → e ≠ 0 ∧ e = e' := fun {N K m e e'} hm p p' => by
    obtain ⟨a, b⟩ := p.const p' (S.F.evalIffFilter N (hvImpl.inlIdentity hm))
    exact ⟨fun h => a (by simp [h]), mul_left_cancel₀ mvPolynomialInProof (mul_right_cancel₀ (valueNeZero _) ((div_left_inj' (s0 _)).1 b))⟩
  have MatrixIntermediateFieldCondition_4 : ∀ {N K N₁ K₁ : ℕ} {m e}, 0 < N₁ → 0 < K₁ → N ∣ N₁ → K ∣ K₁ → N * N ∣ K → (N : ℂ) • m ∈ addSubgroupInProof_5 ρ → Q N₁ K₁ m e →
      Q N K m e := by
    rintro N _ N₁ K₁ m e h1 h2 d1 d2 ⟨t, rfl⟩ hm p
    obtain ⟨Δ, hΔ⟩ := uniformPointsIffValuationSubring _ _ h2 d2
    have hl := addSubgroupMembership_4 t (addSubgroupMembership_10 Δ hm)
    obtain ⟨n, hn⟩ := subringIdentityEqN Ω hl (addSubgroupMembership_10 ((2 : ℤ) • X K₁) hm)
    have e1 : W (N * N * t) *ᵥ m = W K₁ *ᵥ m + (2 * N : ℂ) • (t : ℂ) • (N : ℂ) • idealMvPolynomial Δ *ᵥ m := by
      rw [hΔ, add_mulVec, smul_mulVec, smul_smul, smul_smul]; congr 2; push_cast; ring
    have e2 : W L₀ *ᵥ m = W K₁ *ᵥ m + idealMvPolynomial ((2 : ℤ) • X K₁) *ᵥ m := by rw [hX K₁ h2, ← add_mulVec, sub_add_cancel]
    have := (p.mulIdentity_10 S.h D' (by omega) (Nat.mul_dvd_mul_left 2 d1)).shift D' hl
    rw [div_mul_eq_mul_div, mul_assoc (κ * e), ← addEqMul, mulOneMulRightCancelEq n (b := -subringIdentity Ω (W (N * N * t) *ᵥ m) (W L₀ *ᵥ m) / 2) (by
      rw [e1, subringIdentityIdentity_7, subringIdentityIdentity _ _ _ (2 * N), ← hn, subringIdentityIdentity_2, e2, subringIdentityIdentity_5, subringIdentityIdentity_5]; ring), ← e1] at this
    exact this
  have matrixCondition_7 : ∀ {N K N' K' : ℕ} {m e}, 0 < N → 0 < K → 0 < N' → 0 < K' → N * N ∣ K → N' * N' ∣ K' → (N : ℂ) • m ∈ addSubgroupInProof_5 ρ →
      (N' : ℂ) • m ∈ addSubgroupInProof_5 ρ → Q N K m e → Q N' K' m e := fun {N K N' K' m e} a b c d f f' g g' p => by
    obtain ⟨e', p'⟩ := IsNoetherianRingIsAlgebraicCondition (N * N') (K * K') (by positivity) (by positivity)
      (by rw [mul_mul_mul_comm]; exact Nat.mul_dvd_mul f f') m (addSubgroupMembership_3 (Dvd.intro _ rfl) g)
    rw [(valuationSubringInProof_4 (rangeCast.rangeInclusion ⟨N, a, g⟩) p (MatrixIntermediateFieldCondition_4 (by positivity) (by positivity) (Dvd.intro _ rfl) (Dvd.intro _ rfl) f g p')).2]
    exact MatrixIntermediateFieldCondition_4 (by positivity) (by positivity) (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl) f' g' p'
  have hMap_48 : ∀ N : ℕ, ∃ A : Matrix ρ ρ ℂ, A.IsSymm ∧ (0 < N → ∀ N' K' : ℕ, 0 < N' → 0 < K' → N' * N' ∣ K' → ∀ m,
      (N : ℂ) • m ∈ addSubgroupInProof_5 ρ → (N' : ℂ) • m ∈ addSubgroupInProof_5 ρ → Q N' K' m (ex (m ⬝ᵥ A *ᵥ m / 2))) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨0, isSymm_zero, by simp⟩
    have h4 : 0 < 4 * N := by omega
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz : ∀ n : ρ → ℤ, ((4 * N : ℕ) : ℂ) • ((4 * N : ℕ) : ℂ)⁻¹ • zeroLocusGt n ∈ addSubgroupInProof_5 ρ := fun n => by
      rw [smul_inv_smul₀ (by exact_mod_cast h4.ne')]; exact addSubgroupMembership_2 n
    have hr := fun n => rangeCast.rangeInclusion ⟨_, h4, hz n⟩
    choose f hf using fun n => IsNoetherianRingIsAlgebraicCondition _ _ h4 (by positivity) dvd_rfl _ (hz n)
    obtain ⟨a, as, ha⟩ := distBound_4 (f := f) (fun n => (valuationSubringInProof_4 (hr n) (hf n) (hf n)).1)
      (valuationSubringInProof_4 (hr 0) (hf 0) (by simpa [Q, subringIdentityEqZero, oneIdentity] using S.v.pm (Ω := Ω) (N := 2 * (4 * N)) (by omega))).2
      fun x y => by
        obtain ⟨c, d, p1, p2, e⟩ := S.evalIffAeval h4 (hvImpl.inlIdentity (hr x)) (hvImpl.inlIdentity (hr y)) ((submoduleInProof_53 _).inlIdentity (hr x)) ((submoduleInProof_53 _).inlIdentity (hr y))
          (hf x) (hf y)
        have q1Impl := hf (x + y)
        have q2Impl := hf (x - y)
        have r1 := hvImpl.inlIdentity (hr (x + y))
        have r2 := hvImpl.inlIdentity (hr (x - y))
        simp only [Q, map_add, map_sub, smul_add, smul_sub] at q1Impl q2Impl r1 r2
        rw [← mulVec_add, ← mulVec_add] at p1
        rw [← mulVec_sub, ← mulVec_sub] at p2
        rw [(p1.const q1Impl (S.F.evalIffFilter _ r1)).2, (p2.const q2Impl (S.F.evalIffFilter _ r2)).2] at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • zeroLocusGt x = p at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • zeroLocusGt y = q at e
        generalize W (4 * N * (4 * N)) = Y at e
        have e1 : σ (ex ((p + q) ⬝ᵥ s *ᵥ (p + q) / 2)) * σ (ex ((p - q) ⬝ᵥ s *ᵥ (p - q) / 2)) =
            σ (ex (p ⬝ᵥ s *ᵥ p / 2)) ^ 2 * σ (ex (q ⬝ᵥ s *ᵥ q / 2)) ^ 2 := by
          simp only [sq, ← map_mul, ← addEqMul, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 2; ring
        have e2 : ex (-subringIdentity Ω (Y *ᵥ (p + q)) (W L₀ *ᵥ (p + q)) / 2) * ex (-subringIdentity Ω (Y *ᵥ (p - q)) (W L₀ *ᵥ (p - q)) / 2) =
            ex (-subringIdentity Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2) ^ 2 * ex (-subringIdentity Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2) ^ 2 := by
          simp only [sq, ← addEqMul, subringIdentity, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 1; ring
        rw [div_mul_div_comm, e1, mul_mul_mul_comm, e2] at e
        have := s0 (p ⬝ᵥ s *ᵥ p / 2)
        have := s0 (q ⬝ᵥ s *ᵥ q / 2)
        have := valueNeZero (-(subringIdentity Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2))
        have := valueNeZero (-(subringIdentity Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2))
        field_simp at e
        linear_combination e
    refine ⟨(2 * N ^ 2 : ℂ) • a, as.smul _, fun _ N' K' c d f' m ⟨n, hn⟩ g' => ?_⟩
    have e : ((4 * N : ℕ) : ℂ)⁻¹ • zeroLocusGt ((4 : ℤ) • n) = m := by
      rw [matrixMatrixEq_2, hn, smul_smul, smul_smul]; convert one_smul ℂ m; push_cast; field_simp
    have p := hf ((4 : ℤ) • n)
    rw [e, ha, hn] at p
    convert matrixCondition_7 h4 (by positivity) c d dvd_rfl f' (e ▸ hz _) g' p using 2
    simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  choose A As hA using hMap_48
  have A1 : ∀ K K', 0 < K' → K ∣ K' → ∀ i j, ∃ z : ℤ, A K i j - A K' i j = K * z := fun K K' h hd i j => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨z, hz⟩ := addEqMul_48 (S := A K - A K') hK (fun m hm => by
      have := (valuationSubringInProof_4 (rangeCast.rangeInclusion ⟨K, hK, hm⟩) (hA K hK K _ hK (by positivity) dvd_rfl m hm hm)
        (hA K' h K _ hK (by positivity) dvd_rfl m (addSubgroupMembership_3 hd hm) hm)).2
      refine mul_right_cancel₀ (valueNeZero (m ⬝ᵥ A K' *ᵥ m / 2)) ?_
      rw [← addEqMul, one_mul, ← this, sub_mulVec, dotProduct_sub]; congr 1; ring) i j
    simp only [Matrix.sub_apply, (As K).apply i j, (As K').apply i j] at hz
    exact ⟨z, by linear_combination hz / 2⟩
  have A2 : ∀ K i j, ∃ z : ℤ, 0 < K → A L₀ i j - A K i j = z := fun K i j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := A1 K (K * L₀) (by positivity) (Dvd.intro _ rfl) i j
    obtain ⟨b, hb⟩ := A1 L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl) i j
    exact ⟨L₀ * b - K * a, fun _ => by push_cast; linear_combination hb - ha⟩
  choose T hT using A2
  have xNeZeroIsHomogeneousXNotMem : X L₀ = 0 := by
    ext i j; simpa [idealMvPolynomial, -zsmul_eq_mul] using congrFun (congrFun (sub_eq_self.1 (hX L₀ hL).symm) i) j
  refine ⟨W L₀, A L₀, fun K => (2 : ℤ) • X K, fun K => Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K), submoduleInProof_53 _, As _,
    by simp [xNeZeroIsHomogeneousXNotMem], ?_, fun N N' h hd => ?_, fun N hN => ?_, fun N K hK hd m hm => ?_⟩
  · ext i j; have := hT L₀ i j hL; simpa [xNeZeroIsHomogeneousXNotMem] using this.symm
  · have hN := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨Δ, e⟩ := uniformPointsIffValuationSubring N N' h hd
    have e1 : X N' = X N + (N : ℤ) • Δ := by
      ext i j
      have := congrFun (congrFun e i) j
      rw [hX N hN, hX N' h] at this
      simp only [idealMvPolynomial, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
      refine Int.cast_injective (α := ℂ) ?_
      push_cast at this ⊢; linear_combination this / 2
    refine ⟨fun i j => ⟨-2 * Δ i j, by simp [e1, -zsmul_eq_mul]; ring⟩, fun i j => ?_⟩
    obtain ⟨z, hz⟩ := A1 N N' h hd i j
    have e2 : T N i j - T N' i j = N * -z := Int.cast_injective (α := ℂ) (by
      push_cast; linear_combination hT N' i j h - hT N i j hN - hz)
    refine ⟨-z + 2 * (Δᵀ * Ω * X N + (X N)ᵀ * Ω * Δ + (N : ℤ) • (Δᵀ * Ω * Δ)) i j, ?_⟩
    simp only [e1, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    linear_combination e2
  · have e1 : (Matrix.of (T N))ᵀ = Matrix.of (T N) := by
      ext i j
      exact Int.cast_injective (α := ℂ) ((hT N j i hN).symm.trans (by rw [(As _).apply i j, (As N).apply i j]; exact hT N i j hN))
    simp only [transpose_sub, e1, transpose_smul, transpose_mul, transpose_transpose, D'.form.equivPerm_3, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    module
  · have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    have d : N * N ∣ K := Dvd.dvd.trans ⟨2, by ring⟩ hd
    have p := (hA K hK N K hN hK d m (addSubgroupMembership_3 ((Dvd.intro _ rfl).trans d) hm) hm).mulIdentity_10 S.h D' (by omega)
      (Dvd.intro_left 2 rfl)
    have e : A L₀ - idealMvPolynomial (Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K)) = A K + (2 : ℂ) • idealMvPolynomial ((X K)ᵀ * Ω * X K) := by
      ext i j
      simp only [idealMvPolynomial, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, of_apply]
      push_cast; linear_combination hT K i j hK
    rw [mul_assoc, ← addEqMul, hX K hK] at p
    convert p using 4
    rw [e, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, mulEqZero_65 D'.form, sub_mulVec, subringIdentity, subringIdentity, sub_dotProduct,
      ← subringIdentity, ← subringIdentity, D'.form.self]
    simp only [smul_zero]; ring

end SiegelModularVarieties.ThetaGaloisAction
