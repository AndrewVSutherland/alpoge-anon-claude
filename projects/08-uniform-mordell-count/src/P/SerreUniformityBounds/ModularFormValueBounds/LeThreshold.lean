module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition2
public import P.SerreUniformityBounds.ModularFormValueBounds.NeZeroHspan

@[expose] public section

noncomputable section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace NumberFieldWeierstrassCurveCondition_100

variable {F : Type} [Field F] [NumberField F]

theorem appEqRel {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem finCasesEq_14 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem powDistinct_27 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := finCasesEq_14 W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem powNeJInv (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (jInv W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← finCasesEq_14, jInv, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem jInvEqModularForm_2 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : ModularFormCondition (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, h6Impl⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := finCasesEq_14 W φ
    rw [h4, h6Impl, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have hValueNeZero_15 : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact hValueNeZero_15 hD
  rw [jInv, map_div₀, map_pow, hD, h4]
  field_simp

theorem vAddLeFinrank_2 (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hvImpl : w.valuation F (p : F) < 1) : vAdd w (p : F) ≤ finrank ℚ F := by
  rw [Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition.neZeroHspan F w p hp hvImpl]
  have := Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition.NumberFieldHeightOneSpectrum_50.asIdealLiesOver_3 w hp hvImpl
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ≤ finrank ℚ F := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ↦
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨w.asIdeal, w.isPrime, inferInstance⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hf : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ ℤ
  have : w.asIdeal.ramificationIdx ℤ ≤ finrank ℚ F := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  exact_mod_cast this

theorem oneBound_9 {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem valuationValuationLeOne_2 (argumentInProof_10 : NumberFieldWeierstrassCurveCondition_57) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (memComplSingletonIff : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : CorollariesCondition_9 W p)
    (hj : 1 < w.valuation F (jInv W)) (hvImpl : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle hvImpl
  have h1 := argumentInProof_10 F W p w hΔ hp memComplSingletonIff hd hN hlt
  have h2 := vAddLeFinrank_2 w hp hlt
  have h3 : vAdd w (jInv W) ≤ -1 := by
    have h0 : w.valuation F (jInv W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold vAdd
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast memComplSingletonIff
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem heightLogHeight {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact oneBound_9 hfin v)
  have hi : ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * M := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
    exact hinf _
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * M = finrank ℚ F * M := by
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
    push_cast
    rfl
  unfold ht
  rw [NumberField.logHeight₁_eq, hf, add_zero, div_le_iff₀ hd, mul_comm]
  exact hi.trans hsum.le

private def discrInProof (m : ℕ) : ℕ := 2 ^ m

private theorem powBoundInProof_549 (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ discrInProof m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem le_threshold : (2 : ℕ) ^ 16 ≤ corollariesInProof_4 := powBoundInProof_549 (2 ^ 160) (by norm_num)

theorem logBound_523 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : 8 ≤ log p := by
  have expInProof_148 : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast le_threshold.trans hp
  have h := Real.log_le_log (by positivity) expInProof_148
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem pBound_8 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : 20 ≤ p := by
  have := le_threshold
  omega

theorem tagLePow {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem mulEqOne_118 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem zModIdentity_46 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zMod_13 ρ g (fun y ↦ φ y * c) x = zMod_13 ρ g φ x * c := by
  simp only [zMod_13, Finset.sum_mul, mul_assoc]

theorem zModIdentity_211 {p n s k : ℕ} [Fact p.Prime] (hMod : PrimeZModCondition_6) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (memComplSingletonIff : 20 ≤ p) (hT : CorollariesCondition_3 p n s k)
    (hS : ZMODIsCoprimeCondition n κ) (hW : SubringZModCondition ρ) (τ : ℍ) :
    zMod_13 ρ (-1) (expInProof_4 κ τ) = expInProof_4 κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ memComplSingletonIff hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ dualInProof κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = dualInProof κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := zModIdentity_46 ρ (-1) (expInProof_4 κ τ) (ModularForm.eta τ ^ s) x
  have h'' : expInProof_4 κ τ x * ModularForm.eta τ ^ s =
      zMod_13 ρ (-1) (expInProof_4 κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end NumberFieldWeierstrassCurveCondition_100

open NumberFieldWeierstrassCurveCondition_100 in
theorem pBoundPrime : NumberFieldWeierstrassCurveCondition_100 := by
  intro onePointData argumentInProof_10 hValueNonneg_34 hMod intermediateFieldInProof_131 F _ _ W p n s k _ κ ρ hΔ hFieldTermLeMul hd hN hT hS hW
  have memComplSingletonIff := pBound_8 hFieldTermLeMul
  have hp : p.Prime := Fact.out
  by_cases valuationWithZero_4 : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W)
  · obtain ⟨w, hw⟩ := valuationWithZero_4
    by_cases hvImpl : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := appEqRel (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (powDistinct_27 W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J hJImpl ↦ onePointData p n s k κ ρ J F (ι.comp (algebraMap F _)) (jInv W) τ w
        hFieldTermLeMul hT hS hW hJImpl (jInvEqModularForm_2 W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw hvImpl⟩
    · exact (valuationValuationLeOne_2 argumentInProof_10 W w hΔ hp memComplSingletonIff hd hN hw hvImpl).elim
  · push Not at valuationWithZero_4
    by_cases finsuppSingle_53 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((heightLogHeight valuationWithZero_4 finsuppSingle_53).trans (tagLePow (logBound_523 hFieldTermLeMul)))
    · right
      push Not at finsuppSingle_53
      obtain ⟨σ, hσ⟩ := finsuppSingle_53
      obtain ⟨ι, hι⟩ := appEqRel σ
      obtain ⟨τ, μ, hτ, hM, -, differentiableOnEqExp⟩ := hMod (σ W.c₄) (σ W.c₆) (powDistinct_27 W hΔ σ)
      rw [← powNeJInv] at differentiableOnEqExp
      have himImpl : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J hJImpl ↦ ?_⟩
      exact hValueNonneg_34 p n κ ρ J τ hFieldTermLeMul hT.1 hS hW (mulEqOne_118 ρ) (zModIdentity_211 intermediateFieldInProof_131 memComplSingletonIff hT hS hW τ)
        hJImpl hτ himImpl

end Arithmetic.Variants.ModularFormHeights
