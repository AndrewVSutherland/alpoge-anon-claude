import P.SiegelModularVarieties.ProductLieSubalgebras.ValuationEqOne
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}

theorem symEqArithmeticAction (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) (hvImpl : v ∈ submoduleInProof_11 g) : sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (j2Impl g).2.2.2 γ v hvImpl
  rw [← Matrix.fromBlocks_toBlocks (castMatrix ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : arithmeticActionImpl γ.1 (sym v) = ((castMatrix ℂ γ).toBlocks₁₁ * sym v + (castMatrix ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem existsSingleLeSumNormNonneg (A : matrixSymplecticGroup g ℝ) : ∃ B, Bd B A :=
  ⟨∑ p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem aevalIdentityNonneg (τ : Pt g) (hτ : τ ∈ pNeEval g) (x : idealMvPowerSeries_2 g → ℝ) : 0 ≤ aevalIdentity_28 τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, aevalIdentityEqAdd τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem powEqAdd_13 {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem prodEqOne : MvPolynomialSubgroupCondition_24 := by
  intro j2Impl hValuationSubringGtPowerSeries valuationEqOne_5 ha3Impl aevalIdentity mapsToIdentity g m β T han hm hm0 hT hper
  obtain ⟨C, hcomapImpl, hC⟩ := valuationEqOne_5 g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ HsInProof := fun y hy => by simpa [HsInProof] using hy
  have haddImpl : ∀ u ∈ HsInProof, ∀ n : ℕ, u + n * m ∈ HsInProof := fun u hu n => by simpa [HsInProof] using hu
  have iter : ∀ u ∈ HsInProof, ∀ n : ℕ, β (u + n * m) = submoduleInProof_13 (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (j2Impl g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((j2Impl g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (haddImpl u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (submoduleInProof_13 (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := ha3Impl g β han hm _ (hyI y hy) _ (haddImpl _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have matrixEqFinitePlace : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      aevalIdentity_28 (sym (β (y * I))) (castMatrix ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * aevalIdentity_28 (sym (β (y * I))) x := by
    intro y hy n x
    rw [← aevalIdentityIdentity_71 hValuationSubringGtPowerSeries (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ pNeEval g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := existsSingleLeSumNormNonneg (ofRealIdentity (sym (β ((1 : ℝ) * I))))
    refine aevalIdentity _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (castMatrix ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (matrixEqFinitePlace 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have a4Impl := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (aevalIdentityNonneg _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have honeImpl : T = 1 → ∃ b, subfieldInProof_3 β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    mapsToIdentity g m β han hm hm0 fun u hu => by rw [hper u hu, h, (j2Impl g).2.2.1 _ (hm hu)]
  have hrec : valuationSubringInProof_8 β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have hn0Impl : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hvImpl := hm (hyI y hy0)
    have hv' : sym (submoduleInProof_13 γ (β (y * I))) ∈ pNeEval g := ((j2Impl g).2.2.2 γ _ hvImpl).2.1
    have hCastMatrixIdentity_2 : (castMatrix ℝ T - 1) * (castMatrix ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : castMatrix ℝ (T ^ n) = 1 + n • (castMatrix ℝ T - 1) := by
      rw [← powEqAdd_13 _ hCastMatrixIdentity_2, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, aevalIdentity_28 (sym (β (y * I))) ((castMatrix ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * aevalIdentity_28 (sym (β (y * I))) x := by
      intro x
      have a1 := matrixEqFinitePlace y hy0 n x
      have a2 := aevalIdentityNonneg _ hvImpl x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have a4Impl := aevalIdentityNonneg _ hvImpl ((2 : ℝ) • x + (n : ℝ) • ((castMatrix ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (castMatrix ℝ T - 1) *ᵥ x = z at a1 a4Impl ⊢
      have ackBound_2 := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [aevalIdentity_28, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 a4Impl ackBound_2 ⊢
      nlinarith
    have hi : castMatrix ℝ γ * castMatrix ℝ γ⁻¹ = 1 := by rw [← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3]
    have e : castMatrix ℝ (γ * T * γ⁻¹) - 1 = castMatrix ℝ γ * ((castMatrix ℝ T - 1) * castMatrix ℝ γ⁻¹) := by
      rw [castMatrixIdentity_3, castMatrixIdentity_3, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (castMatrix ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, aevalIdentityIdentity_71 hValuationSubringGtPowerSeries γ _ hvImpl]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← aevalIdentityIdentity_71 hValuationSubringGtPowerSeries γ _ hvImpl, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one hn0Impl]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (castMatrix ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : submoduleAddSubmonoid g).1) i j : ℤ) : ℝ) := by
        rw [← castMatrixEqOne_3, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (honeImpl h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold SubringIsHomogeneousOneData
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, symEqArithmeticAction j2Impl _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := existsSingleLeSumNormNonneg (castAddNatAdd b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖castAddNatAdd (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((hValuationSubringGtPowerSeries g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := honeImpl (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(j2Impl g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end SiegelModularVarieties.GaloisOrbitLemmas
