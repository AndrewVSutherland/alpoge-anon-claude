module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

private def MvPolynomialFrameCondition_11 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (frameInProof_22 g M) k →
    (∀ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      LeReflMatrixCondition g L (ρ * k) (fun τ => aeval (frameInProof_42 σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → aeval (frameInProof_23 M τ) G = 0

private abbrev ArithmeticAbelianHeightsCarrier_7 (g M : ℕ) : Type :=
  {p : (CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) × (CharZeroDerivationRankGermData g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem frameIdentity_10 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    frameInProof_42 (Equiv.refl (CharZeroDerivationRankGermData g M)) (fun _ => 1) τ = frameInProof_23 M τ := by
  funext x
  cases x <;> simp [frameInProof_42, frameInProof_23]

private theorem arithmeticAbelianHeights_264 {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : LeReflMatrixCondition g L t F) :
    LeReflMatrixCondition g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem renameInl_4 {g M k : ℕ}
    {G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (frameInProof_22 g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [frameInProof_22]

private theorem aevalFrame_3 {g M L : ℕ} {ρ : ℝ} (h : MvPolynomialFrameCondition_11 g M L ρ) :
    MvPolynomialIsHomogeneousCondition_51 g M L ρ := by
  intro k G hk hG hexpImpl τ hτ
  have e : ∀ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (fun τ => aeval (frameInProof_42 σ ζ τ)
        (rename (Sum.inl : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * expInProof M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have hvImpl := h k _ hk (renameInl_4 hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact hexpImpl σ ζ hζ) τ hτ
  rw [aeval_rename] at hvImpl
  exact hvImpl

private theorem equivRefl_13 {M L : ℕ} : MvPolynomialFrameCondition_11 0 M L 1 := by
  intro k G hk _ hexpImpl τ hτ
  obtain ⟨a, ha, hsum⟩ := hexpImpl (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [leReflInProof, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : arithmeticAbelianHeights 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : arithmeticAbelianHeights 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have hvImpl : aeval (frameInProof_42 (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [frameIdentity_10] at hvImpl

private theorem polynomialNthRoots_2 {g M : ℕ} (hM : 0 < M) : Finite (ArithmeticAbelianHeightsCarrier_7 g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : ArithmeticAbelianHeightsCarrier_7 g M → (CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) ×
      (CharZeroDerivationRankGermData g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ hEqImpl
  simp only [e, Prod.mk.injEq] at hEqImpl
  obtain ⟨h1, h2⟩ := hEqImpl
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem matrixEqDet_32 (toBlocksInProof_3 : MatrixSymplecticGroupCondition) (hI : MatrixSymplecticGroupCondition_21) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {h : ℂ}
    (hh : h ^ 2 = (matrixInProof_79 γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((matrixInProof_70 γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (matrixInProof_79 γ τ).det ≠ 0 :=
    (toBlocksInProof_3 g γ hγ τ hτ).1.ne_zero
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr listHeightLog
  have hnd : ‖(matrixInProof_79 γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have hpowImpl : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), hpowImpl]
  field_simp

private theorem existsMaxCastNonneg (symplecticGroupInProof_18 : SymplecticGroupMatrixCondition_5) (hTsubC : MvPolynomialFrameCondition_10)
    (toBlocksInProof_3 : MatrixSymplecticGroupCondition) (hI : MatrixSymplecticGroupCondition_21) (hR : MatrixSiegelCondition_8)
    (hMax : MatrixSiegelCondition_130)
    (isWeightedHomogeneous_33 : MatrixSiegelCondition_126) (isWeightedHomogeneous_34 : MvPolynomialFrameCondition_7) {g M L : ℕ} (hM2 : 2 ∣ M)
    (hM0Impl : 0 < M) (hL0Impl : 0 < L) {ρ' : ℝ} (mvPolynomialInProof_1019 : MvPolynomialIsHomogeneousCondition_51 g M L ρ') :
    ∃ ρ, MvPolynomialFrameCondition_11 (g + 1) M L ρ := by
  obtain ⟨mvPolynomialInProof_19, hs⟩ := isWeightedHomogeneous_34 g M L hM2 hM0Impl hL0Impl ρ' mvPolynomialInProof_1019
  obtain ⟨c, hc, hred⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := isWeightedHomogeneous_33 (g + 1) L c hL0Impl hc
  refine ⟨max mvPolynomialInProof_19 ρ₀, fun k G hk hG hexpImpl τ hτ => ?_⟩
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hPowEqSubring : ∀ (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M)
      (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      LeReflMatrixCondition (g + 1) L (mvPolynomialInProof_19 * k) (fun τ => aeval (frameInProof_42 σ ζ τ) G) :=
    fun σ ζ hζ => arithmeticAbelianHeights_264
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hk0Impl) (hexpImpl σ ζ hζ)
  have := polynomialNthRoots_2 (g := g + 1) hM0Impl
  let j₀ : ArithmeticAbelianHeightsCarrier_7 (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (ArithmeticAbelianHeightsCarrier_7 (g + 1) M) := ⟨j₀⟩
  let F : ArithmeticAbelianHeightsCarrier_7 (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (frameInProof_42 i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, isSymmInProof_32, hIsWeightedHomogeneous_3, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (ArithmeticAbelianHeightsCarrier_7 (g + 1) M) F hc
    (by positivity) hred (fun i => hTsubC _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := symplecticGroupInProof_18 (g + 1) M hM2 hM0Impl γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact matrixEqDet_32 toBlocksInProof_3 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG hPowEqSubring ε hε
      exact ⟨R, fun i τ hτ hRInProof_10 castInProof_96 => hR' i.1.1 i.1.2 i.2 τ hτ hRInProof_10 castInProof_96⟩)
  have hzeroImpl : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (arithmeticAbelianHeights_264
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0Impl) (hexpImpl i.1.1 i.1.2 i.2)) isSymmInProof_32 hIsWeightedHomogeneous_3
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [hzeroImpl, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have hvImpl := norm_eq_zero.mp hn
  simpa [F, j₀, frameIdentity_10] using hvImpl

theorem hTsubCKey : ArithmeticAbelianHeightsCondition_274 := by
  intro symplecticGroupInProof_18 hTsubC toBlocksInProof_3 hI hR hMax isWeightedHomogeneous_33 isWeightedHomogeneous_34 g M hM2 hM0Impl L hL0Impl
  have key : ∀ g : ℕ, ∃ ρ, MvPolynomialFrameCondition_11 g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, equivRefl_13⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact existsMaxCastNonneg symplecticGroupInProof_18 hTsubC toBlocksInProof_3 hI hR hMax isWeightedHomogeneous_33 isWeightedHomogeneous_34 hM2 hM0Impl hL0Impl
        (aevalFrame_3 h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG hexpImpl => hρ k G hk hG hexpImpl⟩

end Arithmetic.AbelianHeights
