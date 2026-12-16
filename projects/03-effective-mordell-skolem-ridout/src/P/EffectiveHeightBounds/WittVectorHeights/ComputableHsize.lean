module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.MaxLeMaxRight

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module depthInProof

private lemma logHeightEqFinrank_4 {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  let e := (Finite.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := Arithmetic.Roth.Subspace.heightIdentity (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

private lemma logHeightIdentity_14 {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] (x : F) :
    logHeight ![(1 : M), algebraMap F M x] / finrank ℚ M =
      logHeight ![(1 : F), x] / finrank ℚ F := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have h : ![(1 : M), algebraMap F M x] = fun i => algebraMap F M (![(1 : F), x] i) := by
    ext i; fin_cases i <;> simp
  have h1 : (0 : ℝ) < finrank F M := by exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [h, logHeightEqFinrank_4, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  field_simp

private lemma logHeightIdentity_17 (x : ℚ) : logHeight ![(1 : ℚ), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma hLeMax {h C₀ J : ℝ} {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) (hJImpl : 0 ≤ J)
    (h' : h / n ≤ C₀ * (J + 1)) : h ≤ d * max C₀ 0 * (J + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h'
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have h3 : 0 ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  nlinarith

private lemma cIdentity_2 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ F) → ℚ}
    (h : ∑ k, (c k : F) * θ ^ (k : ℕ) = ∑ k, (c' k : F) * θ ^ (k : ℕ)) : c = c' := by
  have hdegImpl : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hli : LinearIndependent ℚ fun i : Fin (finrank ℚ F) => θ ^ (i : ℕ) :=
    (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast hdegImpl.symm) (Fin.cast_injective _)
  funext k
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    rw [h, sub_self]) k
  exact sub_eq_zero.mp this

private lemma expIdentity_74 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ : ℝ}
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (α : F) (B : ℝ) (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := by
  obtain ⟨c, hc, hcb⟩ := hB α B hα
  obtain ⟨c', hc', hch⟩ := hH α
  have := cIdentity_2 hθ (hc.symm.trans hc')
  subst this
  exact ⟨c, hc, hcb, hch⟩

private lemma expIdentity_60 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ matrixInProof_20 T J : ℝ} (hJImpl : 0 ≤ J)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (logHeightInProof_14 : logHeight ![(1 : F), θ] ≤ T * (J + 1)) (α : F)
    (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp matrixInProof_20) (logHeightInProof_15 : logHeight ![(1 : F), α] ≤ T * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (matrixInProof_20 + max C₂ 0)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  obtain ⟨c, hc, hcb, hch⟩ := expIdentity_74 hθ hB hH α matrixInProof_20 hα
  refine ⟨c, hc, fun k => (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0])),
    fun k => ?_⟩
  have h0 : 0 ≤ logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 := by
    linarith [logHeight_nonneg ![(1 : F), θ], logHeight_nonneg ![(1 : F), α]]
  have hm : 0 ≤ max C₃ 0 := le_max_right _ _
  calc logHeight ![(1 : ℚ), c k]
      ≤ C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := hch k
    _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hm

private lemma minpolyEqPolynomial_2 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    minpoly ℚ θ = Polynomial.X ^ finrank ℚ F + ∑ k : Fin (finrank ℚ F),
      Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ (k : ℕ) := by
  have hdegImpl : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hmonImpl : (minpoly ℚ θ).Monic := minpoly.monic (IsIntegral.of_finite ℚ θ)
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((minpoly ℚ θ).coeff i) * Polynomial.X ^ i),
    ← hdegImpl]
  exact hmonImpl.as_sum

private lemma minpolyCoeff {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ matrixInProof_20 T J : ℝ} (hJImpl : 0 ≤ J) (hT : 0 ≤ T)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hCoeffEqZero : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
      C₃ * (logHeight ![(1 : F), θ] + 1))
    (logHeightInProof_14 : logHeight ![(1 : F), θ] ≤ T * (J + 1))
    (hα : ∀ φ : F →+* ℂ, ‖φ (θ ^ finrank ℚ F)‖ ≤ Real.exp matrixInProof_20) (k : Fin (finrank ℚ F)) :
    |((minpoly ℚ θ).coeff k : ℝ)| ≤ Real.exp (matrixInProof_20 + max C₂ 0) ∧
      logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  have hsum : -(θ ^ finrank ℚ F) = ∑ k : Fin (finrank ℚ F),
      (((minpoly ℚ θ).coeff k : ℚ) : F) * θ ^ (k : ℕ) := by
    have h0 := minpoly.aeval ℚ θ
    rw [minpolyEqPolynomial_2 hθ] at h0
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      eq_ratCast] at h0
    linear_combination -h0
  obtain ⟨c, hc, hcb⟩ := hB _ matrixInProof_20 (fun φ => by rw [map_neg, norm_neg]; exact hα φ)
  have hcc := cIdentity_2 hθ (hc.symm.trans hsum)
  have hk : (minpoly ℚ θ).coeff k = c k := (congr_fun hcc k).symm
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0]))
  · have h0 : 0 ≤ logHeight ![(1 : F), θ] + 1 := by linarith [logHeight_nonneg ![(1 : F), θ]]
    have hm : 0 ≤ max C₃ 0 := le_max_right _ _
    calc logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C₃ * (logHeight ![(1 : F), θ] + 1) := hCoeffEqZero k
      _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hT]) hm

private lemma minpolyEqFinrank {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : ℤ) (N : Fin (finrank ℚ F) → ℤ)
    (hN : ∀ k : Fin (finrank ℚ F), ((N k : ℚ) / n) = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = polynomialInProof_10 (finrank ℚ F) n N := by
  rw [minpolyEqPolynomial_2 hθ, polynomialInProof_10]
  simp only [hN]

private lemma normLeB_3 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {x : L} {B : ℝ}
    (h : ∀ φ : L' →+* ℂ, ‖φ (algebraMap L L' x)‖ ≤ B) (ψ : L →+* ℂ) : ‖ψ x‖ ≤ B := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have := h (NumberField.ComplexEmbedding.lift L' ψ)
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply] at this

private def supportCoeff_17 {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : ℝ :=
  ∑ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v

private lemma supportCoeffNonneg {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : 0 ≤ supportCoeff_17 P E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos E).le _)

private lemma aevalLeSupport {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (φ : K →+* ℂ) (E : ℝ) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp E) :
    ‖φ (aeval x P)‖ ≤ supportCoeff_17 P E := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, map_pow, norm_pow]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _) (abs_nonneg _)

private lemma normLeExp_5 {F : Type} [Field F] {x : F} {φ : F →+* ℂ} {C₀ : ℝ} {n d : ℕ}
    (hn : n ≤ d) (hx : ‖φ x‖ ≤ Real.exp C₀) : ‖φ (x ^ n)‖ ≤ Real.exp (d * max C₀ 0) := by
  rw [map_pow, norm_pow]
  calc ‖φ x‖ ^ n ≤ Real.exp (max C₀ 0) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (hx.trans (Real.exp_le_exp.mpr (le_max_left _ _))) n
    _ = Real.exp (n * max C₀ 0) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (d * max C₀ 0) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (le_max_right _ _))

private lemma cardBound_129 (𝒞 : Cone) {d₀ d' d : ℕ} (h₀ : d₀ ≤ d) (h' : d' ≤ d) :
    Fintype.card (depthInProof_7 𝒞 d₀ d') ≤
      1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := by
  simp only [depthInProof_7, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h₀
  have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h'
  have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h'
  nlinarith

private lemma qIdentity_7 {K : Type} [Field K] [CharZero K] {z n : ℤ} {q : ℚ} (hn : n ≠ 0)
    (h : (z : ℚ) = q * n) : (z : K) / n = q := by
  have h' : (z : ℚ) / n = q := by
    rw [h]; field_simp
  have := congrArg (fun x : ℚ => (x : K)) h'
  simpa using this

private lemma sumCongrInProof {K : Type} [Field K] {m : ℕ} {θ α : K} {n : ℤ} {N : Fin m → ℤ}
    {c : Fin m → ℚ} (h : α = ∑ k, (c k : K) * θ ^ (k : ℕ)) (hN : ∀ k, (N k : K) / n = c k) :
    PadicValNatCondition θ n N α := by
  rw [PadicValNatCondition, h]
  exact Finset.sum_congr rfl fun k _ => by rw [hN k]

private lemma sumBound_19 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases hvImpl : v ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hvImpl
  · rw [Finsupp.notMem_support_iff.mp hvImpl]
    exact Nat.zero_le _

private lemma supportLeTotalDegree {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hdegImpl : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  calc P.support.card = (P.support.image fun m : σ →₀ ℕ => (m : σ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ (Fintype.piFinset fun _ : σ => Finset.range (N + 1)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        refine Fintype.mem_piFinset.mpr fun v => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact (sumBound_19 m v).trans ((le_totalDegree hm).trans hdegImpl)
    _ = (N + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private lemma supportCoeffLeCard_5 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {E : ℝ}
    (hE : 0 ≤ E) {N : ℕ} (hdegImpl : P.totalDegree ≤ N) (hc : ∀ m, |P.coeff m| ≤ N) :
    supportCoeff_17 P E ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ * (N * Real.exp E ^ N) := by
  have htermImpl : ∀ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v ≤
      N * Real.exp E ^ N := by
    intro m hm
    rw [Finset.prod_pow_eq_pow_sum]
    have h1 : ∑ v ∈ m.support, m v ≤ N := (le_totalDegree hm).trans hdegImpl
    have h2 : |(P.coeff m : ℝ)| ≤ N := by exact_mod_cast hc m
    exact mul_le_mul h2 (pow_le_pow_right₀ (Real.one_le_exp hE) h1) (by positivity)
      (Nat.cast_nonneg _)
  have hcard : (P.support.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ := by
    exact_mod_cast supportLeTotalDegree P hdegImpl
  calc supportCoeff_17 P E ≤ ∑ _m ∈ P.support, (N * Real.exp E ^ N : ℝ) := Finset.sum_le_sum htermImpl
    _ = P.support.card * (N * Real.exp E ^ N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma logLeAdd_26 (𝒞 : Cone) {N C₀ : ℕ} (h : 𝒞.CardEqnCondition N) (hC₀ : C₀ ≤ N) :
    Real.log (∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0) + 1) ≤ N * (2 * N + 2) + N * N := by
  obtain ⟨_, _, _, _, _, _, hθ, hη, hΦ, _, _, _, hW, _⟩ := h
  have hE0 : 0 ≤ max (C₀ : ℝ) 0 := le_max_right _ _
  have primesInProof_23 : max (C₀ : ℝ) 0 ≤ N := max_le (by exact_mod_cast hC₀) (Nat.cast_nonneg _)
  have hexpImpl : Real.exp (max (C₀ : ℝ) 0) ^ N ≤ Real.exp (N * N) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left primesInProof_23 (Nat.cast_nonneg _))
  have hσ : ((N + 1 : ℕ) : ℝ) ^ Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (by simp) (by rw [Fintype.card_sum]; omega)
  have hP : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) := by positivity
  have honeImpl : (1 : ℝ) ≤ Real.exp (N * N) := Real.one_le_exp (by positivity)
  have hsum : ∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0) ≤
      N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
    calc ∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0)
        ≤ ∑ _f : 𝒞.Φ, ((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N)) :=
          Finset.sum_le_sum fun f _ => (supportCoeffLeCard_5 _ hE0 (hW f).1 (hW f).2).trans
            (mul_le_mul hσ (mul_le_mul_of_nonneg_left hexpImpl (Nat.cast_nonneg _)) (by positivity)
              hP)
      _ = Fintype.card 𝒞.Φ * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ) (by positivity)
  have hnatImpl : N * ((N + 1) ^ (2 * N) * N) + 1 ≤ (N + 1) ^ (2 * N + 2) := by
    have hQ : 1 ≤ (N + 1) ^ (2 * N) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_add]
    nlinarith
  have hPowIdentity_27 : (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1 ≤
      ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) := by
    exact_mod_cast hnatImpl
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ Real.exp N := by
    push_cast
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hpos : 0 < ∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0) + 1 := by
    linarith [Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => supportCoeffNonneg (𝒞.W f)
      (max (C₀ : ℝ) 0)]
  have hfin : ∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0) + 1 ≤
      Real.exp (N * (2 * N + 2) + N * N) := by
    calc ∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0) + 1
        ≤ (N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1) * Real.exp (N * N) := by nlinarith
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right hPowIdentity_27 (Real.exp_pos _).le
      _ ≤ Real.exp N ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN1 _) (Real.exp_pos _).le
      _ = Real.exp (N * (2 * N + 2) + N * N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          push_cast
          ring_nf
  calc Real.log (∑ f, supportCoeff_17 (𝒞.W f) (max (C₀ : ℝ) 0) + 1)
      ≤ Real.log (Real.exp (N * (2 * N + 2) + N * N)) := Real.log_le_log hpos hfin
    _ = _ := Real.log_exp _

private def arithmeticAbelianHeights_244 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

private lemma computableInProof_138 {b h : ℕ → ℕ} (hb : Computable b)
    (hh : Computable h) : Computable (arithmeticAbelianHeights_244 b h) := by
  have add : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have c : ∀ k : ℕ, Computable fun _ : ℕ => k := fun k => Computable.const k
  have i : Computable fun n : ℕ => n := Computable.id
  exact add (mul (add (c 1) (mul (add (c 4) (mul (c 3) i)) i))
      (mul hh (add (mul (c 2) (mul i i)) (c 1))))
    (add (add (add (mul i i) (add (mul i (add (mul (c 2) i) (c 2))) (mul i i))) i) hb)

theorem computableHsize : ComputableConditionCondition_14 := by
  rintro ⟨repEqZero, modelInProof_49, hBC⟩ ⟨naturalInProof_55, isHomogeneousInProof_97, hCLeH_2⟩
  refine ⟨arithmeticAbelianHeights_244 repEqZero naturalInProof_55, computableInProof_138 modelInProof_49 isHomogeneousInProof_97, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize _ hDLeN _ hgood_5
  have hC₂ := hBC N d C₀ hDLeN hgood_5
  have hValuePos_31 := hCLeH_2 N d hDLeN
  generalize hLInProof_15 : (repEqZero N : ℝ) = C₂ at hC₂
  generalize hLInProof_16 : (naturalInProof_55 N : ℝ) = C₃ at hValuePos_31
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (C₀ : ℝ) 0 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ le_max_right _ _
  have hECImpl : C₀ ≤ E := hE ▸ le_max_left _ _
  obtain ⟨BallEvalCondition, hBMemW⟩ : ∃ BallEvalCondition : ℝ, BallEvalCondition = ∑ f, supportCoeff_17 (𝒞.W f) E := ⟨_, rfl⟩
  have hSumNonnegIdentity_9 : 0 ≤ BallEvalCondition := hBMemW ▸ Finset.sum_nonneg fun f _ => supportCoeffNonneg _ _
  have hLogNonneg : 0 ≤ Real.log (BallEvalCondition + 1) := Real.log_nonneg (by linarith)
  have hSubmoduleIdentity_3 : 0 ≤ (d : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) hE0
  obtain ⟨matrixInProof_20, hMatrixBound_2⟩ : ∃ matrixInProof_20 : ℝ, matrixInProof_20 = d * E + Real.log (BallEvalCondition + 1) + E := ⟨_, rfl⟩
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by rw [hMatrixBound_2]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = d * E := ⟨_, rfl⟩
  have hT0Impl : 0 ≤ T := hT ▸ hSubmoduleIdentity_3
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℝ, Hc = max C₃ 0 * (2 * T + 1) := ⟨_, rfl⟩
  have hHcNonneg : 0 ≤ Hc := hHc ▸ mul_nonneg (le_max_right _ _) (by linarith)
  obtain ⟨Cb, sizesInProof_6⟩ : ∃ Cb : ℝ, Cb = matrixInProof_20 + max C₂ 0 := ⟨_, rfl⟩
  have hLeMaxRightIdentity_4 : 0 ≤ Cb := by rw [sizesInProof_6]; linarith [le_max_right C₂ 0]
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      M = 1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := ⟨_, rfl⟩
  have primesInProof_23 : E ≤ N := by rw [hE]; exact max_le (by exact_mod_cast hgood_5) (Nat.cast_nonneg _)
  have hHLInProof : (d : ℝ) ≤ N := by exact_mod_cast hDLeN
  have hMulEqMulLeMul_4 : (d : ℝ) * E ≤ N * N := mul_le_mul hHLInProof primesInProof_23 hE0 (Nat.cast_nonneg _)
  have hM' : (M : ℝ) ≤ ((1 + (4 + 3 * N) * N : ℕ) : ℝ) := by
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, _⟩ := hsize
    rw [hM]
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul (by omega) hDLeN) 1
  have hStarRingEndIdentity_3 : Hc ≤ naturalInProof_55 N * (2 * (N * N) + 1) := by
    rw [hHc, ← hLInProof_16, max_eq_left (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (Nat.cast_nonneg _)
  have hAddEqBy_44 : Cb ≤ N * N + (N * (2 * N + 2) + N * N) + N + repEqZero N := by
    have differentiableOnEqExp : Real.log (BallEvalCondition + 1) ≤ N * (2 * N + 2) + N * N := by
      rw [hBMemW, hE]; exact logLeAdd_26 𝒞 hsize hgood_5
    rw [sizesInProof_6, hMatrixBound_2, ← hLInProof_15, max_eq_left (Nat.cast_nonneg _)]
    linarith
  have key : (M : ℝ) * Hc + Cb ≤ arithmeticAbelianHeights_244 repEqZero naturalInProof_55 N := by
    have h := mul_le_mul hM' hStarRingEndIdentity_3 hHcNonneg (Nat.cast_nonneg _)
    rw [arithmeticAbelianHeights_244]
    push_cast at h ⊢
    linarith
  intro L L' _ _ _ _ _ t y D hgood hvalid hbdd hPolynomialIdentity_8 intermediateFieldAdjoin_53 hptImpl hG hA
  obtain ⟨hd', -, -, -, -, -, -⟩ := hgood
  obtain ⟨hIcoMembership, hθ, -, hG0Impl, -⟩ := hvalid
  obtain ⟨hSep_5, valuationBoundTransEq, hSep_4, sep, hSep_3, subringIdentityLePow, bAImpl⟩ := hbdd
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have algebraMapInProof_150 : finrank ℚ L ≤ d := le_trans (by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos) hd'
  have hB' := (hC₂ L' hd').1 D.padicValNatInProof hIcoMembership hSep_5 valuationBoundTransEq
  have hB := (hC₂ L algebraMapInProof_150).1 D.polynomialMvPolynomial hθ hSep_4 sep
  obtain ⟨hHHHd, hHImpl⟩ := hValuePos_31 L' hd' D.padicValNatInProof hIcoMembership
  obtain ⟨hCoeffEqZero, hH⟩ := hValuePos_31 L algebraMapInProof_150 D.polynomialMvPolynomial hθ
  have hL' : ∀ x : L', logHeight ![(1 : L'), x] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L'), x] ≤ T * (logHeightFinrank t + 1) := fun x hx => by
    rw [hT, hE]; exact hLeMax Module.finrank_pos hd' hJImpl hx
  have hL : ∀ x : L, logHeight ![(1 : L), x] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), x] ≤ T * (logHeightFinrank t + 1) := fun x hx => by
    rw [hT, hE]; exact hLeMax Module.finrank_pos algebraMapInProof_150 hJImpl hx
  have hExpEqExpLeExp_8 : Real.exp C₀ ≤ Real.exp matrixInProof_20 := Real.exp_le_exp.mpr (by rw [hMatrixBound_2]; linarith)
  have hExpIdentity_42 : Real.exp (d * max (C₀ : ℝ) 0) ≤ Real.exp matrixInProof_20 :=
    Real.exp_le_exp.mpr (by rw [hMatrixBound_2, ← hE]; linarith)
  have hBaseMembership : ∀ φ : L' →+* ℂ, ‖φ D.G‖ ≤ Real.exp matrixInProof_20 := by
    intro φ
    obtain ⟨f, hf⟩ := (subringIdentityLePow φ).1
    have hW : ‖φ (aeval (D.valuationIdentity_4 t y) (𝒞.W f))‖ ≤ BallEvalCondition + 1 := by
      have h1 := aevalLeSupport (𝒞.W f) (D.valuationIdentity_4 t y) φ E
        (fun v => ((hSep_3 φ).2 v).trans (Real.exp_le_exp.mpr hECImpl))
      have h2 : supportCoeff_17 (𝒞.W f) E ≤ BallEvalCondition := hBMemW ▸
        Finset.single_le_sum (fun f _ => supportCoeffNonneg (𝒞.W f) E) (Finset.mem_univ f)
      linarith
    have hom : D.omega t y f * D.G = aeval (D.valuationIdentity_4 t y) (𝒞.W f) := div_mul_cancel₀ _ hG0Impl
    have hprodImpl : ‖φ D.G‖ * Real.exp (-C₀) ≤ BallEvalCondition + 1 := by
      calc ‖φ D.G‖ * Real.exp (-C₀) ≤ ‖φ D.G‖ * ‖φ (D.omega t y f)‖ :=
            mul_le_mul_of_nonneg_left hf (norm_nonneg _)
        _ = ‖φ (aeval (D.valuationIdentity_4 t y) (𝒞.W f))‖ := by rw [← hom, map_mul, norm_mul, mul_comm]
        _ ≤ BallEvalCondition + 1 := hW
    calc ‖φ D.G‖ = ‖φ D.G‖ * Real.exp (-C₀) * Real.exp C₀ := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (BallEvalCondition + 1) * Real.exp C₀ := mul_le_mul_of_nonneg_right hprodImpl (Real.exp_pos _).le
      _ = Real.exp (Real.log (BallEvalCondition + 1) + C₀) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp matrixInProof_20 := Real.exp_le_exp.mpr (by rw [hMatrixBound_2]; linarith)
  have hm' := minpolyCoeff hIcoMembership hJImpl hT0Impl hB' hHHHd (hL' _ hPolynomialIdentity_8)
    (fun φ => (normLeExp_5 hd' (hSep_5 φ)).trans hExpIdentity_42)
  have hm := minpolyCoeff hθ hJImpl hT0Impl hB hCoeffEqZero (hL _ intermediateFieldAdjoin_53)
    (fun φ => (normLeExp_5 algebraMapInProof_150 (hSep_4 φ)).trans hExpIdentity_42)
  obtain ⟨prim, hprim, hPrimHprim, hUnivIdentity_12⟩ := expIdentity_60 hIcoMembership hJImpl hB' hHImpl (hL' _ hPolynomialIdentity_8)
    (algebraMap L L' D.polynomialMvPolynomial) (fun φ => (hSep_4 (φ.comp (algebraMap L L'))).trans hExpEqExpLeExp_8)
    (hL' _ (by rw [logHeightIdentity_14]; exact intermediateFieldAdjoin_53))
  have hlowImpl := fun a => expIdentity_60 hθ hJImpl hB hH (hL _ intermediateFieldAdjoin_53) (D.s * t a)
    (normLeB_3 fun φ => ((hSep_3 φ).2 (Sum.inl a)).trans hExpEqExpLeExp_8)
    (hL _ (by rw [← logHeightIdentity_14 (M := L')]; exact hptImpl (Sum.inl a)))
  choose low hBaseIdentity_5 hZModIdentity_17 hCoeffIdentity_18 using hlowImpl
  have hAddBound_17 := fun j => expIdentity_60 hIcoMembership hJImpl hB' hHImpl (hL' _ hPolynomialIdentity_8) (D.valuationIdentity_4 t y (Sum.inr j))
    (fun φ => ((hSep_3 φ).2 (Sum.inr j)).trans hExpEqExpLeExp_8) (hL' _ (hptImpl (Sum.inr j)))
  choose high hLInProof_8 hLInProof_13 hLInProof_11 using hAddBound_17
  obtain ⟨scale, hEvalIffEqSystem, hScale_5, hScale_4⟩ :=
    expIdentity_60 hIcoMembership hJImpl hB' hHImpl (hL' _ hPolynomialIdentity_8) D.G hBaseMembership (hL' _ hG)
  have hrootsInProof_8 := fun f => expIdentity_60 hIcoMembership hJImpl hB' hHImpl (hL' _ hPolynomialIdentity_8) (D.A f)
    (fun φ => (bAImpl φ f).trans hExpEqExpLeExp_8) (hL' _ (hA f))
  choose cardMemIdeal hLInProof_12 hLInProof_10 hLInProof_14 using hrootsInProof_8
  obtain ⟨r, hr⟩ : ∃ r : depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ, r =
      (Sum.elim (fun _ => (1 : ℚ)) (Sum.elim (fun k => (minpoly ℚ D.polynomialMvPolynomial).coeff k)
        (Sum.elim (fun k => (minpoly ℚ D.padicValNatInProof).coeff k) (Sum.elim prim
          (Sum.elim (fun p : 𝒞.θ × Fin (finrank ℚ L) => low p.1 p.2)
            (Sum.elim (fun p : 𝒞.η × Fin (finrank ℚ L') => high p.1 p.2)
            (Sum.elim scale fun p : 𝒞.Φ × Fin (finrank ℚ L') => cardMemIdeal p.1 p.2)))))) :
        depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ) := ⟨_, rfl⟩
  have hExpEqBy_40 : ∀ l, |(r l : ℝ)| ≤ Real.exp Cb ∧ logHeight₁ (r l) ≤ Hc * (logHeightFinrank t + 1) := by
    subst sizesInProof_6 hHc
    intro l
    rcases l with u | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩ <;>
      simp only [hr, Sum.elim_inl, Sum.elim_inr] <;> rw [← logHeightIdentity_17]
    · refine ⟨?_, ?_⟩
      · simpa using Real.one_le_exp (by linarith [le_max_right C₂ 0] : 0 ≤ matrixInProof_20 + max C₂ 0)
      · rw [logHeightIdentity_17, logHeight₁_one]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
    · exact hm k
    · exact hm' k
    · exact ⟨hPrimHprim k, hUnivIdentity_12 k⟩
    · exact ⟨hZModIdentity_17 a k, hCoeffIdentity_18 a k⟩
    · exact ⟨hLInProof_13 j k, hLInProof_11 j k⟩
    · exact ⟨hScale_5 k, hScale_4 k⟩
    · exact ⟨hLInProof_10 f k, hLInProof_14 f k⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ l, ((r l).den : ℤ) := ⟨_, rfl⟩
  have hn0Impl : 0 < n := hn ▸ Finset.prod_pos fun l _ => by exact_mod_cast (r l).den_pos
  have hint : ∀ l, ∃ z : ℤ, (z : ℚ) = r l * n := by
    intro l
    obtain ⟨m, hm⟩ : ((r l).den : ℤ) ∣ n := hn ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine ⟨(r l).num * m, ?_⟩
    rw [hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ,
      ∀ l, (ζ (Sum.inl (true, l)) : ℚ) = r l * n := by
    choose z hz using hint
    exact ⟨Sum.elim (fun p => z p.2) 0, fun l => hz l⟩
  have hden : ζ (den true) = n := by
    have h := hζ (Sum.inl ())
    rw [hr] at h
    simp only [Sum.elim_inl, one_mul] at h
    exact_mod_cast h
  have hK : ∀ (K : Type) [Field K] [CharZero K] (l : depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')),
      (ζ (Sum.inl (true, l)) : K) / n = (r l : K) := fun K _ _ l => qIdentity_7 hn0Impl.ne' (hζ l)
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hden]; exact hn0Impl
  · rw [hden]
    exact minpolyEqFinrank hIcoMembership n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]
    exact minpolyEqFinrank hθ n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]; exact sumCongrInProof hprim fun k => (hK L' _).trans (by simp [hr])
  · intro a; rw [hden]; exact sumCongrInProof (hBaseIdentity_5 a) fun k => (hK L _).trans (by simp [hr])
  · intro j; rw [hden]; exact sumCongrInProof (hLInProof_8 j) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden]; exact sumCongrInProof hEvalIffEqSystem fun k => (hK L' _).trans (by simp [hr])
  · intro f; rw [hden]; exact sumCongrInProof (hLInProof_12 f) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden, hn]
    push_cast
    rw [Real.log_prod fun l _ => by exact_mod_cast (r l).den_pos.ne']
    have hcard : (Fintype.card (depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
      rw [hM]; exact_mod_cast cardBound_129 𝒞 algebraMapInProof_150 hd'
    have hHJ : 0 ≤ Hc * (logHeightFinrank t + 1) := mul_nonneg hHcNonneg (by linarith)
    calc ∑ l, Real.log ((r l).den : ℝ) ≤ ∑ _l : depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L'),
          Hc * (logHeightFinrank t + 1) := Finset.sum_le_sum fun l _ => by
            refine le_trans ?_ (hExpEqBy_40 l).2
            rw [Rat.logHeight₁_eq_log_max]
            exact Real.log_le_log (by exact_mod_cast (r l).den_pos)
              (by exact_mod_cast le_max_right _ _)
      _ = Fintype.card (depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')) *
          (Hc * (logHeightFinrank t + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M * (Hc * (logHeightFinrank t + 1)) := mul_le_mul_of_nonneg_right hcard hHJ
      _ ≤ (M * Hc + Cb) * (logHeightFinrank t + 1) := by nlinarith
      _ ≤ arithmeticAbelianHeights_244 repEqZero naturalInProof_55 N * (logHeightFinrank t + 1) :=
          mul_le_mul_of_nonneg_right key (by linarith)
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · have hc : c = true := hl
      subst hc
      have h1 : (ζ (Sum.inl (true, l)) : ℝ) = (r l : ℝ) * n := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hζ l)
        push_cast at this
        exact this
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0Impl
      have infinitePlaceInProof_45 : 0 ≤ (M : ℝ) * Hc := mul_nonneg (Nat.cast_nonneg _) hHcNonneg
      rw [h1, hden, abs_mul, abs_of_pos hnR, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((hExpEqBy_40 l).1.trans (Real.exp_le_exp.mpr (by linarith))) hnR.le
    · exact (hl : False).elim

end Arithmetic.AbelianHeights
