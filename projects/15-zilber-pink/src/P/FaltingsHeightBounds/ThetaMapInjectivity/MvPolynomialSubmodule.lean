module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Filter Topology

private theorem evalEqZero_180 {g M : ℕ} (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :
    P ∈ idealMvPolynomial_15 g M ↔
      ∀ (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → eval (s • expInProof M τ) P = 0 := by
  have key : ∀ σ : ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ},
      mvPolynomialMatrix_3 g M P σ = eval (σ.1 • expInProof M σ.2.1) P := by
    intro σ
    induction P using MvPolynomial.induction_on with
    | C a => simp [mvPolynomialMatrix_3]
    | add p q hp hq => simp [hp, hq]
    | mul_X p c hp =>
      rw [map_mul, Pi.mul_apply, hp]
      simp [mvPolynomialMatrix_3]
  rw [idealMvPolynomial_15, RingHom.mem_ker]
  constructor
  · intro h s τ hτ
    rw [← key ⟨s, ⟨τ, hτ⟩⟩]
    exact congrFun h ⟨s, ⟨τ, hτ⟩⟩
  · intro h
    funext σ
    rw [key]
    exact h σ.1 σ.2.1 σ.2.2

private theorem siegelMatrix_2 (g : ℕ) :
    SiegelImpl (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij]
  rw [h]
  exact PosDef.one

private def matrixZMod_5 {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (x : Fin g → ℝ) : ℝ :=
  x ⬝ᵥ (τ.map Complex.im *ᵥ x) + t.re * (x ⬝ᵥ (Δ.map Complex.im *ᵥ x)) +
    t.im * (x ⬝ᵥ (Δ.map Complex.re *ᵥ x))

private def metricSphere {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {t | ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < matrixZMod_5 τ Δ t x}

variable {g : ℕ}

private theorem addIdentity_628 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (τ + t • Δ).map Complex.im =
      τ.map Complex.im + t.re • Δ.map Complex.im + t.im • Δ.map Complex.re := by
  ext i j
  simp [Complex.mul_im]
  ring

private theorem addEqMatrixZMod_4 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (x : Fin g → ℝ) :
    x ⬝ᵥ ((τ + t • Δ).map Complex.im *ᵥ x) = matrixZMod_5 τ Δ t x := by
  rw [addIdentity_628]
  simp [matrixZMod_5, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem matrixZModIdentity_65 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (c : ℝ)
    (x : Fin g → ℝ) : matrixZMod_5 τ Δ t (c • x) = c ^ 2 * matrixZMod_5 τ Δ t x := by
  simp only [matrixZMod_5, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem tMemMetricSphere {τ Δ : Matrix (Fin g) (Fin g) ℂ} {t : ℂ}
    (h : SiegelImpl (τ + t • Δ)) : t ∈ metricSphere τ Δ := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [← addEqMatrixZMod_4]
  simpa using h.2.dotProduct_mulVec_pos hx0

private theorem siegel_15 {τ Δ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hΔ : Δ.IsSymm) {t : ℂ} (ht : t ∈ metricSphere τ Δ) : SiegelImpl (τ + t • Δ) := by
  have hs : (τ + t • Δ).IsSymm := hτ.add (hΔ.smul t)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · change ((τ + t • Δ).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs.eq]
  · rw [star_trivial, addEqMatrixZMod_4]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn]
    have hpos := ht _ hy
    have e : matrixZMod_5 τ Δ t x = ‖x‖ ^ 2 * matrixZMod_5 τ Δ t (‖x‖⁻¹ • x) := by
      rw [matrixZModIdentity_65, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
    rw [e]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hx) 2) hpos

private theorem isOpenMetricSphere (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    IsOpen (metricSphere τ Δ) := by
  have hq : ∀ A : Matrix (Fin g) (Fin g) ℝ,
      Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A *ᵥ p.2) := fun A =>
    continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hc : Continuous fun p : ℂ × (Fin g → ℝ) => matrixZMod_5 τ Δ p.1 p.2 :=
    ((hq _).add ((Complex.continuous_re.comp continuous_fst).mul (hq _))).add
      ((Complex.continuous_im.comp continuous_fst).mul (hq _))
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun s x => 0 < matrixZMod_5 τ Δ s x) fun x hx =>
      (isOpen_lt continuous_const hc).mem_nhds (ht x hx)

private theorem convexMetricSphere (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ (metricSphere τ Δ) := by
  intro s hs t ht a b ha hb hab x hx
  have e : matrixZMod_5 τ Δ (a • s + b • t) x = a * matrixZMod_5 τ Δ s x + b * matrixZMod_5 τ Δ t x := by
    simp only [matrixZMod_5, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    linear_combination (-(x ⬝ᵥ (τ.map Complex.im *ᵥ x))) * hab
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ht x hx
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hs x hx)) (mul_nonneg hb (ht x hx).le)

private theorem differentiableOnGtEval_4 (hθ : MatrixIsSymmCondition_8) {M : ℕ}
    (a b : ℂ) (τ Δ : Matrix (Fin g) (Fin g) ℂ) (hΔ : Δ.IsSymm)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :
    DifferentiableOn ℂ (fun t : ℂ => eval ((a + t * b) • expInProof M (τ + t • Δ)) P)
      {t | SiegelImpl (τ + t • Δ)} := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiableOn_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p c hp =>
    simp only [eval_mul, eval_X, Pi.smul_apply, smul_eq_mul]
    exact hp.mul (((differentiableOn_const a).add (differentiableOn_id.mul
      (differentiableOn_const b))).mul (hθ g M c τ Δ hΔ))

theorem mvPolynomialSubmodule_7 : ArithmeticAbelianHeightsCondition_104 := by
  intro hθ g M
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) ∈ idealMvPolynomial_15 g M := htop ▸ Submodule.mem_top
    have := (evalEqZero_180 1).1 h1 1 _ (siegelMatrix_2 g)
    simp at this
  · by_contra hNeInProof
    obtain ⟨hP, hQ⟩ := not_or.1 hNeInProof
    simp only [evalEqZero_180, not_forall] at hP hQ
    obtain ⟨s₁, τ₁, hτ₁, hP₁⟩ := hP
    obtain ⟨s₂, τ₂, hτ₂, hQ₂⟩ := hQ
    have hΔ : (τ₂ - τ₁).IsSymm := hτ₂.1.sub hτ₁.1
    have hUS : metricSphere τ₁ (τ₂ - τ₁) ⊆ {t | SiegelImpl (τ₁ + t • (τ₂ - τ₁))} :=
      fun t ht => siegel_15 hτ₁.1 hΔ ht
    have h0 : (0 : ℂ) ∈ metricSphere τ₁ (τ₂ - τ₁) := tMemMetricSphere (by simpa using hτ₁)
    have h1 : (1 : ℂ) ∈ metricSphere τ₁ (τ₂ - τ₁) := tMemMetricSphere (by simpa using hτ₂)
    have hUo := isOpenMetricSphere τ₁ (τ₂ - τ₁)
    have hf := (differentiableOnGtEval_4 hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ P).mono hUS
    have hh := (differentiableOnGtEval_4 hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ Q).mono hUS
    have rEqZero : eval ((s₁ + (0 : ℂ) * (s₂ - s₁)) • expInProof M (τ₁ + (0 : ℂ) • (τ₂ - τ₁))) P
        ≠ 0 := by simpa using hP₁
    have logHeightLeFinrank : (fun t : ℂ => eval ((s₁ + t * (s₂ - s₁)) •
        expInProof M (τ₁ + t • (τ₂ - τ₁))) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(hf.continuousOn.continuousAt (hUo.mem_nhds h0)).eventually_ne rEqZero,
        hUo.mem_nhds h0] with t hft htU
      have hz := (evalEqZero_180 (P * Q)).1 hPQ (s₁ + t * (s₂ - s₁)) _ (hUS htU)
      rw [eval_mul] at hz
      exact (mul_eq_zero.1 hz).resolve_left hft
    have hzeroImpl := (hh.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convexMetricSphere τ₁ (τ₂ - τ₁)).isPreconnected h0 logHeightLeFinrank h1
    exact hQ₂ (by simpa using hzeroImpl)

end Arithmetic.AbelianHeights
