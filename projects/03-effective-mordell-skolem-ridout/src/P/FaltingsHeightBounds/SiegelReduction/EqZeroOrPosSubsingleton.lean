module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def matrixInProof_951 (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def matrixInProof_737 (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def matrixInProof_898 (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma wEqCoeff (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma matrixIdentity_998 {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (mvPowerSeriesConstantCoeff_4 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    matrixInProof_951 G * matrixInProof_737 Φ = matrixInProof_951 fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [matrixInProof_951, matrixInProof_737, Matrix.mul_apply, Fintype.sum_option, mvPowerSeriesConstantCoeff_4]
  | some p =>
    have hDifferentiableAtIdentity_12 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [mvPowerSeriesConstantCoeff_4]; exact hG s
    simp only [matrixInProof_951, matrixInProof_737, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 hDifferentiableAtIdentity_12 hΦ, ContinuousLinearMap.comp_apply, mvPowerSeriesConstantCoeff_4]
    conv_rhs => rw [wEqCoeff (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma matrixEqDiagonal_9 {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    matrixInProof_951 (fun s t => S t * κ s * F s t) =
      diagonal κ * (matrixInProof_951 F * matrixInProof_898 S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [matrixInProof_951, matrixInProof_898, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [matrixInProof_951, matrixInProof_898, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma matrixEqCard_13 (S : (ι → ℂ) → ℂ) :
    (matrixInProof_898 S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have hMatrixGtElim : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (matrixInProof_898 S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [matrixInProof_898, diagonal_apply]
  rw [hMatrixGtElim, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma matrixIdentity_1008 {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (mvPowerSeriesConstantCoeff_4 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (matrixInProof_951 G).det * (matrixInProof_737 Φ).det =
      (∏ s, κ s) * (matrixInProof_951 F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have hcongrImpl : matrixInProof_951 (fun s => G s ∘ Φ) =
      matrixInProof_951 (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [matrixInProof_951, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [matrixInProof_951, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, matrixIdentity_998 mvPowerSeriesConstantCoeff_4 hΦ hG, hcongrImpl, matrixEqDiagonal_9 κ hF hS,
    det_mul, det_mul, det_diagonal, matrixEqCard_13, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma matrixIdentity_289 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_77 τ 0 = τ := by
  simp [matrixInProof_77]

private lemma matrixEqAdd_28 (σ : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g)
    (t : ℂ) : matrixInProof_77 σ (t • Pi.single p 1) = σ + t • matrixInProof_67 p := by
  simp [matrixInProof_77, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma fderivIdentity_10 {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : CharZeroDerivationRankGermData g M} (p : arithmeticAbelianHeights g)
    (hd : DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 σ t) c) 0) :
    derivExp M σ c p = fderiv ℂ (fun t => expInProof M (matrixInProof_77 σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold derivExp
  have hfunImpl : (fun t : ℂ => expInProof M (σ + t • matrixInProof_67 p) c) =
      (fun t => expInProof M (matrixInProof_77 σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ) := by
    funext t
    simp [matrixEqAdd_28]
  have hLogBound_36 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : arithmeticAbelianHeights g → ℂ)
  rw [hfunImpl, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hLogBound_36 (by simp)).deriv]

private lemma matrixIdentity_872 {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 σ t) (f s)) 0) :
    genFinsuppMembership M σ f =
      (matrixInProof_951 fun s t => expInProof M (matrixInProof_77 σ t) (f s)).det := by
  unfold genFinsuppMembership
  congr 1
  ext s t
  cases t with
  | none => simp [matrixInProof_951, matrixIdentity_289]
  | some p => simp [matrixInProof_951, fderivIdentity_10 p (hd s)]


private def arithmeticAbelianHeights_81 (X : Matrix (Fin g) (Fin g) ℂ) : arithmeticAbelianHeights g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma addIdentity_316 (p : arithmeticAbelianHeights g) (i j : Fin g) :
    matrixInProof_67 p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [matrixInProof_67, Matrix.single_apply]

private lemma matrixEqAdd_27 (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    matrixInProof_77 σ (arithmeticAbelianHeights_81 X) = σ + X := by
  ext i j
  simp only [matrixInProof_77, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    addIdentity_316, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : arithmeticAbelianHeights g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : arithmeticAbelianHeights g, (if p.1.2 = i ∧ p.1.1 = j then arithmeticAbelianHeights_81 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [arithmeticAbelianHeights_81, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : arithmeticAbelianHeights g =>
      if p.1.2 = i ∧ p.1.1 = i then arithmeticAbelianHeights_81 X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [arithmeticAbelianHeights_81]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : arithmeticAbelianHeights g, (if p.1.1 = i ∧ p.1.2 = j then arithmeticAbelianHeights_81 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [arithmeticAbelianHeights_81, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma differentiableAtGtMul_6 {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma differentiableAtGtDet_2 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma differentiableAtGt_8 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((differentiableAtGtDet_2 hP).inv h0).mul (differentiableAtGtDet_2 fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma differentiableAtGtAdd_3 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (differentiableAtGtMul_6 (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma differentiableAtGtMatrix_3 (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : arithmeticAbelianHeights g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => matrixInProof_77 τ t i j) t₀ := by
  simp only [matrixInProof_77, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma differentiableAtGtMatrix_5
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (matrixInProof_79 γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => matrixInProof_70 γ (matrixInProof_77 τ t) i j) 0 := by
  have hC := differentiableAtGtMatrix_3 τ (0 : arithmeticAbelianHeights g → ℂ)
  unfold matrixInProof_70 matrixInProof_98 matrixInProof_79
  refine differentiableAtGtMul_6 (differentiableAtGtAdd_3 _ _ hC)
    (differentiableAtGt_8 (differentiableAtGtAdd_3 _ _ hC) ?_) i j
  simpa [matrixIdentity_289, matrixInProof_79] using h0

private def matrixInProof_918 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : arithmeticAbelianHeights g → ℂ) : arithmeticAbelianHeights g → ℂ :=
  arithmeticAbelianHeights_81 (matrixInProof_70 γ (matrixInProof_77 τ t) - matrixInProof_70 γ τ)

private lemma matrixEqZero_136 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_918 γ τ 0 = 0 := by
  ext p
  simp [matrixInProof_918, arithmeticAbelianHeights_81, matrixIdentity_289]

private lemma differentiableAtMatrix_3 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (matrixInProof_79 γ τ).det ≠ 0) :
    DifferentiableAt ℂ (matrixInProof_918 γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := differentiableAtGtMatrix_5 γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [matrixInProof_918, arithmeticAbelianHeights_81, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [matrixInProof_918, arithmeticAbelianHeights_81, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma differentiableAtGtMatrix_4 (hS : MatrixSiegelCondition_5) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : SiegelImpl σ) (c : CharZeroDerivationRankGermData g M) :
    DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem eqZeroOrPosSubsingleton : ArithmeticAbelianHeightsCondition_59 := by
  intro toBlocksInProof_3 dvdTrans_2 smoothModel g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (matrixInProof_70 γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := dvdTrans_2 g M hM γ hγ
  have hMPos : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have hValueNonneg_2 : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hValuePos_26 : ∀ τ', SiegelImpl τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      expInProof M (matrixInProof_70 γ τ') (π c) = s * ζ c * expInProof M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [expInProof] using h 0 c⟩
  obtain ⟨hden, hSiegelIdentity, -⟩ := toBlocksInProof_3 g γ hγ τ hτ
  obtain ⟨ε, hε, hAddBound_32, -⟩ := smoothModel g M τ hτ
  set Φ := matrixInProof_918 γ τ with depInProof_147
  set F : Option (arithmeticAbelianHeights g) → (arithmeticAbelianHeights g → ℂ) → ℂ :=
    fun s t => expInProof M (matrixInProof_77 τ t) (f s) with hArgIdentity
  set G : Option (arithmeticAbelianHeights g) → (arithmeticAbelianHeights g → ℂ) → ℂ :=
    fun s u => expInProof M (matrixInProof_77 (matrixInProof_70 γ τ) u) ((π ∘ f) s) with hGdef
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => differentiableAtGtMatrix_4 smoothModel hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => differentiableAtGtMatrix_4 smoothModel hSiegelIdentity (π (f s))
  have mvPowerSeriesConstantCoeff_4 : Φ 0 = 0 := matrixEqZero_136 γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := differentiableAtMatrix_3 γ τ hden.ne_zero
  have valuationAlgebraMap_5 : ∀ᶠ t in 𝓝 (0 : arithmeticAbelianHeights g → ℂ), SiegelImpl (matrixInProof_77 τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => hAddBound_32 t (by simpa using ht)⟩
  have hchart : ∀ᶠ t in 𝓝 (0 : arithmeticAbelianHeights g → ℂ),
      matrixInProof_77 (matrixInProof_70 γ τ) (Φ t) = matrixInProof_70 γ (matrixInProof_77 τ t) := by
    filter_upwards [valuationAlgebraMap_5] with t ht
    rw [depInProof_147, matrixInProof_918, matrixEqAdd_27 _ _
      (((toBlocksInProof_3 g γ hγ _ ht).2.1.1).sub hSiegelIdentity.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, expInProof M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [hArgIdentity, matrixIdentity_289] using hs₀
  have hDifferentiableAt : ∀ᶠ t in 𝓝 (0 : arithmeticAbelianHeights g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (arithmeticAbelianHeights g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with hSdef
  have hDifferentiableAtIdentity_12 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [mvPowerSeriesConstantCoeff_4]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) hDifferentiableAtIdentity_12 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (hValueNonneg_2 _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [valuationAlgebraMap_5, hchart, hDifferentiableAt] with t ht hc hNeInProof
    obtain ⟨σ, -, hσ⟩ := hValuePos_26 _ ht
    simp only [hGdef, hSdef, hArgIdentity, hc, Function.comp_apply, hσ] at hNeInProof ⊢
    field_simp [hValueNonneg_2 (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, algebraMapInProof_146, hσ⟩ := hValuePos_26 τ hτ
    simp only [hSdef, hGdef, hArgIdentity, mvPowerSeriesConstantCoeff_4, matrixIdentity_289, Function.comp_apply, hσ] at hF0 ⊢
    simp [algebraMapInProof_146, hValueNonneg_2 (f s₀), hF0]
  have key := matrixIdentity_1008 (fun s => ζ (f s)) mvPowerSeriesConstantCoeff_4 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [matrixIdentity_872 _ _ hG] at h
  rw [← matrixIdentity_872 _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => hValueNonneg_2 _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end Arithmetic.AbelianHeights
