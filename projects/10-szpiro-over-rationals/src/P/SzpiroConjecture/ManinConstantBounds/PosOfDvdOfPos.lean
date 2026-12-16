module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace CountableConditionCardCondition

lemma gamma1InGamma0Gamma0MemMem {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma gamma1MemMem (N : ℕ) : matrixDetFinTwo N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [matrixDetFinTwo]

lemma modularGroupIdentity_8 (N : ℕ) :
    matrixDetFinTwo N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [matrixDetFinTwo, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma modularGroupFilterEq (hE : CuspFormAnalyticOnNhdCondition) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : QExpansionCoeffCondition f a) (τ : ℍ) :
    periodicQParam a (matrixDetFinTwo N • τ) = periodicQParam a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : matrixDetFinTwo N ∈ Gamma0 M := gamma1InGamma0Gamma0MemMem hMN (gamma1MemMem N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have himImpl : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, himImpl]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => periodicQParam a (matrixDetFinTwo N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => periodicQParam a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, modularGroupIdentity_8, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => periodicQParam a (matrixDetFinTwo N • ModularGroup.S • τ') -
      periodicQParam a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, periodicQParam a (matrixDetFinTwo N • ModularGroup.S • τ') -
      periodicQParam a (ModularGroup.S • τ') = periodicQParam a (matrixDetFinTwo N • τ) - periodicQParam a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma periodicMemMetric (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma metricIdentity_3 (hE : CuspFormAnalyticOnNhdCondition) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : QExpansionCoeffCondition f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | corollariesInProof_64 a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, hderImpl, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have hzeroImpl : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := hderImpl 1 τ
      have hc : (fun z : ℂ => periodicQParam a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (periodicMemMetric _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [hzeroImpl, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | corollariesInProof_64 a q = c}) h)

lemma countableMembership (hE : CuspFormAnalyticOnNhdCondition) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : QExpansionCoeffCondition f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (hZImpl : Z.Countable) : {τ : ℍ | periodicQParam a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | corollariesInProof_64 a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | corollariesInProof_64 a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | corollariesInProof_64 a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact hZImpl.biUnion fun c _ => metricIdentity_3 hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | corollariesInProof_64 a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | periodicQParam a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | corollariesInProof_64 a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, periodicMemMetric τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma mulEqCountable (hE : CuspFormAnalyticOnNhdCondition) (hY : WeierstrassCurvePeriodPairCondition_8) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : QExpansionCoeffCondition f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : periodicQParam a (γ • I) - periodicQParam a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | latticeDerivWeierstrassP W L (periodicQParam a ((γ * ρ) • τ)) =
      latticeDerivWeierstrassP W L (periodicQParam a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (countableMembership hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : periodicQParam a ((γ * ρ) • τ) =
      periodicQParam a ((γ' * ρ) • τ) + (periodicQParam a (γ • I) - periodicQParam a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma castRingHomGt_2 (hE : CuspFormAnalyticOnNhdCondition) (hY : WeierstrassCurvePeriodPairCondition_8) (hH : WeierstrassCurvePeriodPairCondition_6)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : QExpansionCoeffCondition f a) (modularGroup_2 : PrimeCardZModCondition W a) :
    MeromorphicOnMetricCondition fun τ => latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL modularGroup_2
  exact ⟨latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L ∘ corollariesInProof_64 a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end CountableConditionCardCondition

open CountableConditionCardCondition in
theorem posOfDvdOfPos : CountableConditionCardCondition := by
  intro sigmaInProof_5 powLePowRight_3 dualInProof_78 hY hH hE
  obtain ⟨C, hC⟩ := sigmaInProof_5
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN modularGroup_2 hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := modularGroup_2.2.1
  have hValueNonneg : ∀ i, δ i ∈ Gamma0 M := fun i => gamma1InGamma0Gamma0MemMem hMN (hδ i)
  have hHbound_3 := castRingHomGt_2 hE hY hH hΔ hL hM hf modularGroup_2
  have hCastRingHomIdentity_5 : ∀ τ : ℍ, latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a (matrixDetFinTwo N • τ)) =
      latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a τ) := fun τ => by
    rw [modularGroupFilterEq hE hM hMN hf τ]
  have hHbound_2 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a ((δ i * ρ) • τ)) =
        latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => mulEqCountable hE hY hM hf ha (hValueNonneg i) (hValueNonneg j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have differentiableOnEqExp : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hLogEqBy_113 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases extInProof_19 : 5 ≤ N
  · obtain ⟨w, hIsIntegralIdentity_10, hByIdentity_81, hHbound_11⟩ := powLePowRight_3 N extInProof_19
    obtain ⟨s, hs, hHbound_10⟩ := dualInProof_78 N hN
    have hbound := hC N w _ hN hIsIntegralIdentity_10 hHbound_3 (fun τ => hByIdentity_81 _ (gamma1MemMem N) τ)
      hCastRingHomIdentity_5 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) differentiableOnEqExp
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ hNeInProof
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => hNeInProof (by rw [h])
        exact (hHbound_2 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (hHbound_10 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (hHbound_10 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((hHbound_11 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, hByIdentity_81 _ (hδ i), hByIdentity_81 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have extInProof_11 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN hHbound_3 hHbound_3 hCastRingHomIdentity_5 hCastRingHomIdentity_5 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) differentiableOnEqExp)
      linarith
    · intro i j hij
      exact (hHbound_2 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end Corollaries
