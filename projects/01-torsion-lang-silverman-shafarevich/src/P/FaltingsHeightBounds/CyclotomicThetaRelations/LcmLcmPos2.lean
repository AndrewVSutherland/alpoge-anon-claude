module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma inlIdentity_44 (φ : ℂ ≃+* ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) :
    elimInProof_47 φ σ ε τ z (Sum.inl (σ c)) = φ (expInProof M τ c) / ε c := by
  simp [elimInProof_47]

private lemma inrIdentity_19 (φ : ℂ ≃+* ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) :
    elimInProof_47 φ σ ε τ z (Sum.inr (σ c)) = φ (expInProof_2 M τ z c) / ε c := by
  simp [elimInProof_47]

private lemma cMemT {T : Finset (CharZeroDerivationRankGermData g M)}
    (hT : BijOnCondition M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma valueNeZero_164 {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (CharZeroDerivationRankGermData g M)} (h : eval (expInProof_4 M τ) (mvPolynomialInProof_24 T) ≠ 0)
    {c : CharZeroDerivationRankGermData g M} (hc : c ∈ T) : expInProof M τ c ≠ 0 := by
  simp only [mvPolynomialInProof_24, map_prod, eval_X, expInProof_4] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma valueNeZero_122 (hscImpl : ExpModLtCondition) (hM : 0 < M) (k : ℕ)
    (c : CharZeroDerivationRankGermData g M) : expInProof_14 M k c ≠ 0 := fun h => by
  have := (hscImpl g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma hzeroToEmbeddingMem (hχ : MatrixSiegelCondition_2)
    (hT : CoprimeToEmbeddingCondition) (hvImpl : MatrixSiegelCondition_12) (hscImpl : ExpModLtCondition) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) →
      (∃ c : CharZeroDerivationRankGermData g M, x (Sum.inr c) ≠ 0) → x ∈ matrixSiegel g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (hzeroImpl : CoprimeMatrixCondition g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (hσ : ∀ c, σ c = modLt hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ) (z : Fin g → ℂ) :
    elimInProof_47 φ σ (expInProof_14 M k) τ z ∈ matrixSiegel g M := by
  obtain ⟨T₀, hT₀, hNeInProof⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => hzeroImpl φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [mvPolynomialInProof_24, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      inlIdentity_44]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (valueNeZero_164 hNeInProof hc))
        (valueNeZero_122 hscImpl hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hvImpl g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [inrIdentity_19]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (valueNeZero_122 hscImpl hM k c)

theorem lcmLcmPos_3 : ArithmeticAbelianHeightsCondition_163 := by
  intro hB hχ hT hvImpl hValuationIff hscImpl g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, hValuationIff⟩ := hValuationIff g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM hdivImpl hzeroImpl φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) hdivImpl
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) hdivImpl
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) hdivImpl
  have hmem := hzeroToEmbeddingMem hχ hT hvImpl hscImpl hB hM h4 h1 hzeroImpl φ k hk hφ σ hσ
    τ hτ
  simp only [matrixSiegel, Set.mem_ofPred_eq] at hmem
  choose mvPowerSeriesFac hCardIdentity_10 valuationSubringValuation sf ratFuncEqTop hxf using hmem
  have hε : ∀ c : CharZeroDerivationRankGermData g M, expInProof_14 M k c ≠ 0 := valueNeZero_122 hscImpl hM k
  have hinl : ∀ z c, sf z * expInProof M (mvPowerSeriesFac z) (σ c) =
      φ (expInProof M τ c) / expInProof_14 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [inlIdentity_44, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      expInProof_4] at this
    exact this.symm
  have hinr : ∀ z c, ratFuncEqTop z * expInProof_2 M (mvPowerSeriesFac z) (valuationSubringValuation z) (σ c) =
      φ (expInProof_2 M τ z c) / expInProof_14 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [inrIdentity_19, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, hNeInProof⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := cMemT hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (valueNeZero_164 hNeInProof hc₀))
      (hε c₀) this.symm
  refine ⟨mvPowerSeriesFac 0, (sf 0)⁻¹, hCardIdentity_10 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have mvPolynomialInProof_1019 : ExpCondition_9 M (mvPowerSeriesFac z) (mvPowerSeriesFac 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, hprop⟩ :=
      hValuationIff M hM h2 (mvPowerSeriesFac z) (mvPowerSeriesFac 0) (hCardIdentity_10 z) (hCardIdentity_10 0) mvPolynomialInProof_1019 (valuationSubringValuation z)
    refine ⟨ratFuncEqTop z / κ, z', funext fun c => ?_⟩
    have hp := congrFun hprop (σ c)
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end Arithmetic.AbelianHeights
