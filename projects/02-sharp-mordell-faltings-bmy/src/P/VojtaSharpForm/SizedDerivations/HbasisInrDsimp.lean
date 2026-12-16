module
public import P.VojtaSharpForm.SizedDerivations.PolynomialIdentity
public import P.VojtaSharpForm.SizedDerivations.Derivation2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.SharpForm.ArithmeticCondition_122 Arithmetic.V.SharpForm.SizedCommutatorApplyTheory Submodule
open Fintype (card)

theorem hbasisInrDsimp : ArithmeticCondition_122 := by
  intro hbasisInr hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro pNat_3 hU hg hvImpl hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with hWdef
  have hsa : 𝒢.s ≤ a := pNat_3.1
  have hALeL : a ≤ L := pNat_3.2.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have ha1Impl : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have memComplSingletonIff : 20 ≤ dimInProof a 2 := by
    unfold dimInProof
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have hc4Impl : 20 * dimInProof a 2 ≤ dimInProof a 4 := by
    rw [show 4 = 2 + 2 from rfl, dimIdentity_6]
    exact Nat.mul_le_mul_right _ memComplSingletonIff
  have hMaxEqLeMaxRight_4 : dimInProof a 1 ≤ dimInProof a 2 := dimBound_2 a (by norm_num)
  have hDimEqDimBound_2 : dimInProof a 0 ≤ dimInProof a 2 := dimBound_2 a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.CoeffEvalCondition X L₁ x → 𝒢.CoeffEvalCondition X L₂ x :=
    fun h hx => sizedInProof_2 hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.CoeffEvalCondition X L₁ x → 𝒢.CoeffEvalCondition X L₁ y →
      𝒢.CoeffEvalCondition X (L₁ + dimInProof a 1) (x * y) := fun h => polynomialIdentity_5 hR hsa h hX ha1Impl
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.CoeffEvalCondition X L₁ x → 𝒢.CoeffEvalCondition X L₁ y →
      𝒢.CoeffEvalCondition X (L₁ + dimInProof a 1) (x - y) := fun h => dimInProof_12 hR hsa h hX ha1Impl
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.CoeffEvalCondition X L₁ (t i)) →
      𝒢.CoeffEvalCondition X (L₁ + dimInProof a 1) (∑ i, t i) := fun t h ht => cardMembership_4 hR hsa h hX hU.1 t ht
  have hderImpl : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.CoeffEvalCondition X L (d (𝒢.T j))) → 𝒢.CoeffEvalCondition X L x →
      𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (sizeDim pNat_3 le_rfl (by omega)) hx hd
  have hFinitePlace_2 : ∀ i, 𝒢.CoeffEvalCondition X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (sizeDim pNat_3 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have hLawsIdentity : 𝒢.LeadInlCarrier X L 𝒢.D := lawsInProof hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d (f i)) →
      𝒢.CoeffEvalCondition X (L + 2 * dimInProof a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (hFinitePlace_2 i)))
  have hDerivationDim_2 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d (f i))) →
      𝒢.CoeffEvalCondition X (L + 4 * dimInProof a 2) (aevalInProof_2 f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * dimInProof a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * dimInProof a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have hDerivationDim : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d (f i))) →
      (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d (g i))) → (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d' (f i))) →
      (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d' (g i))) → 𝒢.CoeffEvalCondition X (L + 5 * dimInProof a 2) (submoduleDerivation f g d d') :=
    fun d d' hdfImpl torsionPoints hdfImpl_2 hMaxEqBy_3 =>
    mono (by omega) (hsum (L₁ := L + 4 * dimInProof a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * dimInProof a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * dimInProof a 2) (by omega) (mono (by omega) (hMaxEqBy_3 i)) (hq d i (hdfImpl i))))
        (mono (by omega) (hmul (L₁ := L + 2 * dimInProof a 2) (by omega) (mono (by omega) (torsionPoints i)) (hq d' i (hdfImpl_2 i))))))
  have hDf : ∀ j i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (𝒢.D j (f i)) := fun j i => hderImpl _ (hLawsIdentity.2 j) (hU.2 i).1
  have hCastSuccIdentity : ∀ j i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (𝒢.D j (g i)) := fun j i => hderImpl _ (hLawsIdentity.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (v b (f i)) := fun b i => hderImpl _ (hvImpl.2 b) (hU.2 i).1
  have hValuationIdentity_4 : ∀ b i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (v b (g i)) := fun b i => hderImpl _ (hvImpl.2 b) (hg i)
  obtain ⟨nu, u, hHVspanSizeDim, hVspan⟩ := ((hL ℚ 𝒢 a X L (sizeDim pNat_3 le_rfl (by omega))).2.2 μ v hvImpl).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with hVdef
  have hDmem : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (hVspan (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (hDmem j)
  have hDimIdentity_9 : ∀ j x, 𝒢.CoeffEvalCondition X (L + 2 * dimInProof a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + dimInProof a 2) (sizeDim pNat_3 (by omega) (by omega))).2.2 _ V hHVspanSizeDim).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (hLawsIdentity.2 j i)) x
    exact mono (by omega) h
  obtain ⟨AnalyticOnNhdMetricCondition, hBD⟩ : ∃ AnalyticOnNhdMetricCondition : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, AnalyticOnNhdMetricCondition j b = submoduleDerivation f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨natDenominatorInProof_2, natDenominatorInProof_3⟩ : ∃ natDenominatorInProof_2 : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, natDenominatorInProof_2 k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hPowIdentity_86, hAeval_6⟩ : ∃ hPowIdentity_86 : Fin 𝒢.s → 𝒢.K, ∀ j, hPowIdentity_86 j = aevalInProof_2 f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨hExpand, hExpand_2⟩ : ∃ hExpand : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      hExpand p j = AnalyticOnNhdMetricCondition j p.1 * aevalInProof_2 f g (v p.2) - AnalyticOnNhdMetricCondition j p.2 * aevalInProof_2 f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have hProjectiveVarietiesBound : ∀ k j, 𝒢.CoeffEvalCondition X (L + 7 * dimInProof a 2) (natDenominatorInProof_2 k j) := fun k j => by
    rw [natDenominatorInProof_3]; exact mono (by omega) (hDimIdentity_9 j _)
  have hDimIdentity_7 : ∀ j, 𝒢.CoeffEvalCondition X (L + 7 * dimInProof a 2) (hPowIdentity_86 j) := fun j => by
    rw [hAeval_6]; exact mono (by omega) (hDerivationDim_2 _ (hDf j))
  have hAr : ∀ p j, 𝒢.CoeffEvalCondition X (L + 7 * dimInProof a 2) (hExpand p j) := fun p j => by
    have hB : ∀ b, 𝒢.CoeffEvalCondition X (L + 5 * dimInProof a 2) (AnalyticOnNhdMetricCondition j b) := fun b => by
      rw [hBD]; exact hDerivationDim _ _ (hDf j) (hCastSuccIdentity j) (hvf b) (hValuationIdentity_4 b)
    rw [hExpand_2]
    exact mono (by omega) (hsub (L₁ := L + 6 * dimInProof a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * dimInProof a 2) (by omega) (hB _) (mono (by omega) (hDerivationDim_2 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * dimInProof a 2) (by omega) (hB _) (mono (by omega) (hDerivationDim_2 _ (hvf p.1))))))
  have hDEqSum : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hSubmoduleIdentity_19 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, natDenominatorInProof_2 k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [natDenominatorInProof_3]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← hDEqSum d, Fintype.sum_sum_type]
        simp [hVdef, he]
      have := Fintype.linearIndependent_iff.1 hHVspanSizeDim.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [hDEqSum d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have hAevalEqSum : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, aevalInProof_2 f g d = ∑ j, hPowIdentity_86 j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← derivationEqAeval_4, map_sum]
    simp only [map_smul, derivationEqAeval_4, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hAeval_6, mul_comm]
  have hSumIdentity_14 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, derivationInProof_28 f g d (v b) = ∑ j, AnalyticOnNhdMetricCondition j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, derivationEqSubmoduleDerivation, hBD, mul_comm]
  have hAevalIdentity_103 : ∀ e : μ → 𝒢.K, aevalInProof_2 f g (∑ b, e b • v b) = ∑ b, e b * aevalInProof_2 f g (v b) := fun e => by
    rw [← derivationEqAeval_4, map_sum]
    simp only [map_smul, derivationEqAeval_4, smul_eq_mul]
  obtain ⟨w₀, hHsurjSingle, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have hAevalIdentity_116 : aevalInProof_2 f g w₀ = 1 := by
    simp only [aevalInProof_2, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, aevalInProof_2 f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hHsurjSingle
    rw [← he, hAevalIdentity_103] at hAevalIdentity_116
    simp [hcon] at hAevalIdentity_116
  have ha₀' : derivationInProof_26 f g (v a₀) ≠ 0 := by rwa [derivationEqAeval_4]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (derivationInProof_26 f g) := ⟨_, rfl⟩
  have hHEqSpan : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (derivationInProof_26 f g) := hH
  have hkerH : ∀ d ∈ H, aevalInProof_2 f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have hDerivation_7 : ∀ d, d ∈ H ↔ (∀ k, ∑ j, natDenominatorInProof_2 k j * d (𝒢.T j) = 0) ∧ ∑ j, hPowIdentity_86 j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, derivationEqAeval_4, hSubmoduleIdentity_19, hAevalEqSum]
  have hDerivation_4 : ∀ d b b', ∑ j, hExpand (b, b') j * d (𝒢.T j) =
      derivationInProof_28 f g d (v b) * aevalInProof_2 f g (v b') - derivationInProof_28 f g d (v b') * aevalInProof_2 f g (v b) := by
    intro d b b'
    rw [hSumIdentity_14 d b, hSumIdentity_14 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hExpand_2]; ring
  have placeCondition_2 : ∀ d, (d ∈ H ∧ ∀ x ∈ H, derivationInProof_28 f g d x = 0) ↔
      ((∀ k, ∑ j, natDenominatorInProof_2 k j * d (𝒢.T j) = 0) ∧ ∑ j, hPowIdentity_86 j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, hExpand p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := spanIffMul (derivationInProof_28 f g) (derivationInProof_26 f g) v ha₀' d
    rw [← hHEqSpan] at hk
    simp only [derivationEqAeval_4] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(hDerivation_7 d).1 hd, fun p => by rw [hDerivation_4]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(hDerivation_7 d).2 hd, hk.2 fun b b' => by rw [← hDerivation_4]; exact h (b, b')⟩
  obtain ⟨nR, mvPolynomialInProof_95, hMvPolynomialDim_3, hSubmoduleIdentity_37⟩ := ((hL ℚ 𝒢 a X (L + 7 * dimInProof a 2)
    (sizeDim pNat_3 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim natDenominatorInProof_2 fun _ => hPowIdentity_86) hExpand)
    (by rintro ((k | _) | p) i; exacts [hProjectiveVarietiesBound k i, hDimIdentity_7 i, hAr p i]) (fun _ x => x.elim0)
  have hClosedBallEqClosedBallSubsetBall : ∀ d, d ∈ span 𝒢.K (Set.range mvPolynomialInProof_95) ↔ d ∈ H ∧ ∀ x ∈ H, derivationInProof_28 f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) mvPolynomialInProof_95) = Set.range mvPolynomialInProof_95 := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, hSubmoduleIdentity_37, placeCondition_2]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have hSpecEqFromSpec : 𝒢.LeadInlCarrier X (L + 8 * dimInProof a 2) mvPolynomialInProof_95 := by
    have := arithmeticInProof_89 hMvPolynomialDim_3 Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have hSubsetSpanIdentity_2 : ∀ x, mvPolynomialInProof_95 x ∈ H := fun x => ((hClosedBallEqClosedBallSubsetBall _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨mulIdentityNatAbs_2, w, hHHspanDim, hHspan⟩ := ((hL ℚ 𝒢 a X (L + 8 * dimInProof a 2)
    (sizeDim pNat_3 (by omega) (by omega))).2.2 _ mvPolynomialInProof_95 hSpecEqFromSpec).2.2 (Fin nu ⊕ Unit) (Sum.elim natDenominatorInProof_2 fun _ => hPowIdentity_86)
    (by rintro (k | _) i; exacts [mono (by omega) (hProjectiveVarietiesBound k i), mono (by omega) (hDimIdentity_7 i)])
    (by
      intro m x
      have := (hDerivation_7 (mvPolynomialInProof_95 x)).1 (hSubsetSpanIdentity_2 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have hSubmoduleIdentity_72 : span 𝒢.K (Set.range (Sum.elim mvPolynomialInProof_95 w)) = H := by
    ext d
    rw [hHspan, hDerivation_7]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have hElimEqSubsetSpan : ∀ x, Sum.elim mvPolynomialInProof_95 w x ∈ H := fun x => hSubmoduleIdentity_72 ▸ subset_span ⟨x, rfl⟩
  have hkerImpl : ∀ x, derivationInProof_26 f g (Sum.elim mvPolynomialInProof_95 w x) = 0 := fun x => by
    rw [derivationEqAeval_4]; exact hkerH _ (hElimEqSubsetSpan x)
  have hElimIdentity_4 := linearIndependentInProof_18 (derivationInProof_26 f g) (Sum.elim (Sum.elim mvPolynomialInProof_95 w) fun _ : Unit => v a₀)
    hHHspanDim.1 hkerImpl ha₀'
  have hbspanImpl := spanEqW (derivationInProof_26 f g) W (Sum.elim (Sum.elim mvPolynomialInProof_95 w) fun _ : Unit => v a₀)
    (hSubmoduleIdentity_72.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, hExpand_7, hExpand_3, hExpand_5, hExpand_8, hExpand_6, hExpand_9, hExpand_4⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have memSpanPair : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [spanIdentity_106 (derivationInProof_26 f g) b₀ (fun x => by rw [derivationEqAeval_4]; exact hExpand_8 x)
      (by rwa [derivationEqAeval_4]), hExpand_3, hH]
  have hAevalIdentity_220 : ∀ x y, x ∈ H → y ∈ H → aevalInProof_2 f g ⁅x, y⁆ = derivationInProof_28 f g x y := fun x y hx hy => by
    rw [derivationEqSubmoduleDerivation]
    exact hbasisInr 𝒢.K κ f g x y (hkerH x hx) (hkerH y hy)
  have hInlEqSubsetSpan : ∀ y, b₀ (.inl y) ∈ H := fun y => memSpanPair ▸ subset_span ⟨y, rfl⟩
  have hInlIdentity_71 : ∀ x y, derivationInProof_28 f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (hAevalIdentity_220 _ _ (hInlEqSubsetSpan _) (hInlEqSubsetSpan _)).symm.trans (hExpand_9 x y)
  have schemeAt_5 : (Matrix.of fun c c' => derivationInProof_28 f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert hExpand_4 using 2
    ext c c'
    exact (hAevalIdentity_220 _ _ (hInlEqSubsetSpan _) (hInlEqSubsetSpan _)).symm
  have hSpanIdentity_4 : span 𝒢.K (Set.range mvPolynomialInProof_95) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [spanIff_4 (derivationInProof_28 f g) (b₀ ∘ Sum.inl) hInlIdentity_71 schemeAt_5 d, memSpanPair, hClosedBallEqClosedBallSubsetBall]
  have hLinearIndependentEqInlInjective_2 : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := hExpand_7.comp _ Sum.inl_injective
  have hLinearIndependentEqInlInjective : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := hLinearIndependentEqInlInjective_2.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card hSpecEqFromSpec.1
    rw [hSpanIdentity_4, finrank_span_eq_card hLinearIndependentEqInlInjective] at h1
    simpa using h1.symm
  have hnCImpl : nR + mulIdentityNatAbs_2 = r₀ + c₀ := by
    have h1 := finrank_span_eq_card hHHspanDim.1
    rw [hSubmoduleIdentity_72, ← memSpanPair, finrank_span_eq_card hLinearIndependentEqInlInjective_2] at h1
    simpa using h1.symm
  refine ⟨nR, mulIdentityNatAbs_2, Sum.elim (Sum.elim mvPolynomialInProof_95 w) fun _ => v a₀, ⟨hElimIdentity_4, ?_⟩, hbspanImpl,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (hHHspanDim.2 (.inl x) i)
    · exact mono (by omega) (hHHspanDim.2 (.inr x) i)
    · exact mono (by omega) (hvImpl.2 a₀ i)
  · rw [hbspanImpl]
    exact hinv
  · show ArithmeticCondition_18 (span 𝒢.K (Set.range mvPolynomialInProof_95))
    rw [hSpanIdentity_4]
    exact hExpand_5
  · intro x
    exact hkerH _ (hElimEqSubsetSpan x)
  · intro x y
    show aevalInProof_2 f g ⁅mvPolynomialInProof_95 x, Sum.elim mvPolynomialInProof_95 w y⁆ = 0
    rw [hAevalIdentity_220 _ _ (hSubsetSpanIdentity_2 x) (hElimEqSubsetSpan y)]
    exact ((hClosedBallEqClosedBallSubsetBall _).1 (subset_span ⟨x, rfl⟩)).2 _ (hElimEqSubsetSpan y)
  · have key := matrixNeZero_4 (derivationInProof_28 f g) (Sum.elim mvPolynomialInProof_95 w) hHHspanDim.1
      (fun d => by rw [Sum.elim_comp_inl, hSubmoduleIdentity_72, hClosedBallEqClosedBallSubsetBall]) fun x _ y _ => derivationIdentity_42 f g x y
    convert key using 2
    ext c c'
    exact hAevalIdentity_220 _ _ (hElimEqSubsetSpan (.inr c)) (hElimEqSubsetSpan (.inr c'))

end Arithmetic.V.SharpForm
