module
public import P.VojtaSharpForm.GermDepthBounds.GermCondition2
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.VojtaSharpForm.GermDepthBounds.NeZeroUnit

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm.ValuationSubringAlgebraMapCondition_10
open Fintype (card)

theorem hfindHbasis : GermCondition_14 := by
  intro extInProof_5 uniformPoints_4 updateInProof_19 hgateInProof finrankInProof_22 hIB hPW F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hsetImpl f hτ
    hfU hfind hsatImpl w C A B
  classical
  obtain ⟨hb2, hsa, pNat_3, hTopologicalSpaceIdentity, hbasis, -, -, -, -, hjacImpl, -, -⟩ := hsetImpl
  have hHbasis : 𝒢.s ≤ a' := pNat_3.1
  have hHbasis_2 : a' ≤ L := pNat_3.2.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hSubtypeDistinct : 0 < a' := oneBound_136 hb2
  have hLogEqLogBound_5 : logInProof_15 r a ≤ a' := logBound_328 hb2
  have hALeB : a ≤ logInProof_15 r a := aBound r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have isAlgebraicInProof_152 : r ≤ a' := by omega
  have hCardIdentity_127 : card β ≤ a' := by omega
  have hAlgebraMapIdentity_97 : card ι ≤ a' := by have := hTopologicalSpaceIdentity.1; omega
  have hFInProof_2 : 𝒢.LeadInlCarrier X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.LeadInlCarrier X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have hSumMemPowerset := dimBound_19 a' L r isAlgebraicInProof_152
  obtain ⟨c1, hc1⟩ : ∃ c, c = dimInProof a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2Impl⟩ : ∃ c, c = dimInProof a' 2 := ⟨_, rfl⟩
  obtain ⟨c3Impl, hc3⟩ : ∃ c, c = dimInProof a' 3 := ⟨_, rfl⟩
  obtain ⟨ofNatCond, hc4Impl⟩ : ∃ c, c = dimInProof a' 4 := ⟨_, rfl⟩
  obtain ⟨dvdRflAlg, hc6Impl⟩ : ∃ c, c = dimInProof a' 6 := ⟨_, rfl⟩
  obtain ⟨R1Impl, hR1⟩ : ∃ R, R = (r + 1) * dimInProof a' 1 := ⟨_, rfl⟩
  have hDimEqAdd : (r + 6) * dimInProof a' 1 = R1Impl + 5 * c1 := by rw [hR1, hc1]; ring
  rw [hDimEqAdd] at hSumMemPowerset
  have h21 : c1 ≤ c2 := by rw [hc1, hc2Impl]; exact dimBound_2 a' (by norm_num)
  have h32 : c2 ≤ c3Impl := by rw [hc2Impl, hc3]; exact dimBound_2 a' (by norm_num)
  have idealInProof_69 : c3Impl ≤ ofNatCond := by rw [hc3, hc4Impl]; exact dimBound_2 a' (by norm_num)
  have hValuationIdentity_50 : 1 ≤ c1 := by rw [hc1]; exact dimPos a' 1
  rw [← hc1, ← hc2Impl, ← hc3, ← hc4Impl, ← hc6Impl] at hSumMemPowerset
  obtain ⟨hLNonneg, hL0Impl⟩ : ∃ L', L' = L + c1 + c3Impl := ⟨_, rfl⟩
  obtain ⟨L1, hL1Impl⟩ : ∃ L', L' = hLNonneg + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨SubmoduleFinrankCondition, hL3⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨ConstantCoeffRingHomCondition, hunitInProof_8⟩ : ∃ L', L' = L + c1 + c3Impl + c2 + (R1Impl + 5 * c1) := ⟨_, rfl⟩
  have hInsertNotMem : ∀ L' k, L ≤ L' → L' + dimInProof a' k ≤ L + dvdRflAlg → 𝒢.IntermediateFieldValMaskMaskData a' X L' k := fun L' k h1 h2 =>
    ⟨hHbasis, hHbasis_2.trans h1, hX, fun H hH hs => pNat_3.2.2.2 H hH
      (sizeInProof_2 hX1 le_rfl (sizeBound_2 (hc6Impl ▸ h2)) hs)⟩
  have primesCondition_5 : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.CoeffEvalCondition X L' g → 𝒢.CoeffEvalCondition X L'' g :=
    fun h hg => 𝒢.sizedInProof_2 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + dvdRflAlg →
      𝒢.CoeffEvalCondition X L' g → (∀ i, 𝒢.CoeffEvalCondition X L' (d (𝒢.T i))) → 𝒢.CoeffEvalCondition X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      hc2Impl ▸ (updateInProof_19 F 𝒢 a' X L').2.2.2.2.2.1 g d (hInsertNotMem L' 2 h1 (hc2Impl ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + dvdRflAlg → 𝒢.CoeffEvalCondition X L' g →
      𝒢.CoeffEvalCondition X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((updateInProof_19 F 𝒢 a' X L').2.2.2.2.1 g (hInsertNotMem L' 0 h1 (by simpa [dimInProof] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.CoeffEvalCondition X L' g → 𝒢.CoeffEvalCondition X L' g' →
      𝒢.CoeffEvalCondition X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ polynomialIdentity_5 𝒢 (updateInProof_19 F 𝒢 a' X L').2.2.2.1 hHbasis hSubtypeDistinct h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.CoeffEvalCondition X L' g → 𝒢.CoeffEvalCondition X L' g' →
      𝒢.CoeffEvalCondition X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ dimInProof_12 𝒢 (updateInProof_19 F 𝒢 a' X L').2.2.2.1 hHbasis hSubtypeDistinct h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have hAMembership_2 : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(hTopologicalSpaceIdentity.2 l).1.1, (hTopologicalSpaceIdentity.2 l).2⟩
  have hValueNeZero_17 : ∀ l, ξ l ≠ 0 := fun l h => (hAMembership_2 l).2 (by rw [h]; exact valueEqZero_2 _)
  have hfR : ∀ m, 𝒢.CoeffEvalCondition X hLNonneg (f m) := fun m => primesCondition_5 (by omega) ((hfU.2 m).1)
  have rationalPoint_11 : ∀ l, 𝒢.CoeffEvalCondition X hLNonneg (ξ l) := fun l => primesCondition_5 (by omega) (hTopologicalSpaceIdentity.2 l).1
  have hIsLocal_3 : ∀ b m, 𝒢.CoeffEvalCondition X L1 (u b (f m)) := fun b m =>
    hL1Impl ▸ hD hLNonneg _ _ (by omega) (by omega) (hfR m) fun i => primesCondition_5 (by omega) (huF.2 b i)
  have hIsLocal_2 : ∀ i l, 𝒢.CoeffEvalCondition X L1 (v i (ξ l)) := fun i l =>
    hL1Impl ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun k => primesCondition_5 (by omega) (hFInProof_2.2 i k)
  obtain ⟨If, hIf, hUniformPoints_4⟩ := uniformPoints_4 F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval u f) (fun m => (hfA m).2)
    hfind
  have hIsLocal_5 := linearIndependentGtRow 𝒢 hgateInProof (hInsertNotMem L1 2 (by omega) (by rw [← hc2Impl]; omega))
    hAlgebraMapIdentity_97 v ξ I hIsLocal_2 hjacImpl
  obtain ⟨hMap_311, hUpdateOfNe, hUniformPoints_6⟩ := uniformPoints_4 F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.mvPolynomialIffEval v ξ) (fun l => (hAMembership_2 l).2)
    hIsLocal_5
  have castGt_2 := valueNeZero_276 𝒢 u f If hfA (fun b m => (hIsLocal_3 b m).1) hIf
  have hSpecMapIdentity := valueNeZero_276 𝒢 v ξ hMap_311 hAMembership_2 (fun i l => (hIsLocal_2 i l).1) hUpdateOfNe
  obtain ⟨ComapIdentityIsGaloisCondition, hAsIdealIff⟩ := finrankInProof_22 F 𝒢 a' X (L + dimInProof a' 1) β (f ∘ If) u
    (hInsertNotMem _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨hCardIdentity_127, fun b => hfU.2 (If b)⟩
    (𝒢.sizedInProof_5 hX1 le_rfl (by omega) huF) castGt_2
  obtain ⟨hIsLocal_11, hIsLocal_10, -, hSubmoduleMatrixEqBy_6, -, -⟩ := hAsIdealIff
  obtain ⟨elimInProof_6, hPv⟩ := finrankInProof_22 F 𝒢 a' X L (Fin r) (ξ ∘ hMap_311) v (hInsertNotMem L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using isAlgebraicInProof_152, fun k => hTopologicalSpaceIdentity.2 (hMap_311 k)⟩ hFInProof_2 hSpecMapIdentity
  obtain ⟨hIsLocal_9, hIsLocal_7, -, hIsLocal_6, hIsLocal_8, -⟩ := hPv
  rw [← hc1, ← hc3] at hIsLocal_11 hSubmoduleMatrixEqBy_6
  rw [← hc3] at hIsLocal_9 hIsLocal_6
  set submoduleInProof_69 := matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval u f) If with boundedDegree_139
  set SubgroupEquivSubmoduleCondition := matrixInProof_80 (𝒢.z.val ∘ ξ) (𝒢.mvPolynomialIffEval v ξ) hMap_311 with hZInProof
  have hSubmoduleIdentity_134 : ComapIdentityIsGaloisCondition.map 𝒢.z.val = submoduleInProof_69⁻¹ := hIsLocal_10
  have hElimIdentity_44 : elimInProof_6.map 𝒢.z.val = SubgroupEquivSubmoduleCondition⁻¹ := hIsLocal_7
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', ComapIdentityIsGaloisCondition b b' • u b' with hu'
  set matrixIdentity_263 : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, elimInProof_6 k i • v i with hSubmoduleIdentity_5
  set W : Fin r → ι → 𝒢.K := fun k l => matrixIdentity_263 k (ξ l) / ξ l with hWdef
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l with isLocalInProof
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l :=
    fun i l => sumIdentity_283 v elimInProof_6 ξ hMap_311 hValueNeZero_17 hIsLocal_8 i l
  have hIsLocal : ∀ b m, 𝒢.CoeffEvalCondition X L1 (u' b (f m)) := fun b m =>
    hL1Impl ▸ hD hLNonneg _ _ (by omega) (by omega) (hfR m) fun i => hL0Impl ▸ hSubmoduleMatrixEqBy_6.2 b i
  have hIsLocal_4 : ∀ b l, 𝒢.CoeffEvalCondition X L1 (u' b (ξ l)) := fun b l =>
    hL1Impl ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun i => hL0Impl ▸ hSubmoduleMatrixEqBy_6.2 b i
  have hMatrixIdentityIdentity_10 : ∀ k l, 𝒢.CoeffEvalCondition X L1 (matrixIdentity_263 k (ξ l)) := fun k l =>
    hL1Impl ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun i => primesCondition_5 (by omega) (hIsLocal_6.2 k i)
  have hfI : ∀ m, 𝒢.CoeffEvalCondition X L1 (f m)⁻¹ := fun m =>
    primesCondition_5 (by omega) (hInv hLNonneg _ (by omega) (by omega) (hfR m))
  have hMulNeMulNeZero_3 : ∀ l, 𝒢.CoeffEvalCondition X L1 (ξ l)⁻¹ := fun l =>
    primesCondition_5 (by omega) (hInv hLNonneg _ (by omega) (by omega) (rationalPoint_11 l))
  have hMulBound_24 : ∀ b m, 𝒢.CoeffEvalCondition X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hIsLocal b m) (hfI m)
  have hMulLeM : ∀ b l, 𝒢.CoeffEvalCondition X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hIsLocal_4 b l) (hMulNeMulNeZero_3 l)
  have extInProof_6 : ∀ k l, 𝒢.CoeffEvalCondition X L2 (W k l) := fun k l => by
    simp only [hWdef]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hMatrixIdentityIdentity_10 k l) (hMulNeMulNeZero_3 l)
  have hHMemR : ∀ b l, 𝒢.CoeffEvalCondition X ConstantCoeffRingHomCondition (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.CoeffEvalCondition X SubmoduleFinrankCondition (u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l) := fun k => by
      rw [hL3]; exact hMul L2 (by omega) (hMulLeM b (hMap_311 k)) (extInProof_6 k l)
    have h2 := cardMembership_4 𝒢 (fun L' => (updateInProof_19 F 𝒢 a' X L').2.2.2.1) hHbasis hSubtypeDistinct hX
      (fun k => u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l) Finset.univ SubmoduleFinrankCondition (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (SubmoduleFinrankCondition + R1Impl) (by omega) (primesCondition_5 (by omega) (hMulLeM b l)) h2
    exact primesCondition_5 (by omega) h3
  have hHbasis_7 : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (hIsLocal_3 b m).1
  have hHbasis_4 : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (hL1Impl ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun i => primesCondition_5 (by omega) (huF.2 b i)).1
  have hHbasis_6 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (hIsLocal_2 i l).1
  have hrf : 𝒢.mvPolynomialIffEval u' f = submoduleInProof_69⁻¹ * 𝒢.mvPolynomialIffEval u f := by
    rw [← hSubmoduleIdentity_134]; exact 𝒢.sumEqMul_12 ComapIdentityIsGaloisCondition u f (fun b b' => (hIsLocal_11 b b').1) hHbasis_7
  have hSubmoduleIdentity_91 : 𝒢.mvPolynomialIffEval u' ξ = submoduleInProof_69⁻¹ * 𝒢.mvPolynomialIffEval u ξ := by
    rw [← hSubmoduleIdentity_134]; exact 𝒢.sumEqMul_12 ComapIdentityIsGaloisCondition u ξ (fun b b' => (hIsLocal_11 b b').1) hHbasis_4
  have hrv : 𝒢.mvPolynomialIffEval matrixIdentity_263 ξ = SubgroupEquivSubmoduleCondition⁻¹ * 𝒢.mvPolynomialIffEval v ξ := by
    rw [← hElimIdentity_44]; exact 𝒢.sumEqMul_12 elimInProof_6 v ξ (fun k i => (hIsLocal_9 k i).1) hHbasis_6
  have hgvImpl : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (submoduleInProof_69⁻¹ * 𝒢.mvPolynomialIffEval u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(mvPolynomialIdentity_17 𝒢.z 𝒢.isLocal (hIsLocal b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (submoduleInProof_69⁻¹ * 𝒢.mvPolynomialIffEval u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(mvPolynomialIdentity_17 𝒢.z 𝒢.isLocal (hIsLocal_4 b l).1 (hAMembership_2 l).1 (hAMembership_2 l).2).2, ← hSubmoduleIdentity_91]; rfl
  have hAlgebraMapCoeff : ∀ k l, 𝒢.z.val (W k l) = (SubgroupEquivSubmoduleCondition⁻¹ * 𝒢.mvPolynomialIffEval v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [hWdef]
    rw [(mvPolynomialIdentity_17 𝒢.z 𝒢.isLocal (hMatrixIdentityIdentity_10 k l).1 (hAMembership_2 l).1 (hAMembership_2 l).2).2, ← hrv]; rfl
  have hhv : ∀ b l, 𝒢.z.val (h b l) = (submoduleInProof_69⁻¹ * 𝒢.mvPolynomialIffEval u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (submoduleInProof_69⁻¹ * 𝒢.mvPolynomialIffEval u ξ) b (hMap_311 k) / 𝒢.z.val (ξ (hMap_311 k)) *
        ((SubgroupEquivSubmoduleCondition⁻¹ * 𝒢.mvPolynomialIffEval v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (hMulLeM b (hMap_311 k)).1 (extInProof_6 k l).1
    simp only [isLocalInProof]
    rw [valuationBound_11 𝒢.z (hMulLeM b l).1 (algebraMapEqSum 𝒢.z _ _ fun k _ => hm k).1,
      (algebraMapEqSum 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [algebraMapInProof_2 𝒢.z (hMulLeM b (hMap_311 k)).1 (extInProof_6 k l).1, hqv, hAlgebraMapCoeff]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPolynomialIffEval u ξ) (hMap_311 k) / 𝒢.z.val (ξ (hMap_311 k))) ᵥ*
    SubgroupEquivSubmoduleCondition⁻¹) with hC'
  have hGInProof_3 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := matrixIdentity_659 (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.mvPolynomialIffEval u f) (𝒢.mvPolynomialIffEval u ξ) (𝒢.mvPolynomialIffEval v ξ) If
      hMap_311 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, hhv]
    rw [← hZInProof] at e
    rw [← boundedDegree_139] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [hgvImpl]; exact hUniformPoints_4 b m
  have hsizeInProof_2 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [hAlgebraMapCoeff]; exact hUniformPoints_6 k l
  have hValuationSubringAlgebraic_2 : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ logInProof_15 r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have h1Impl := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm h1Impl (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (ConstantCoeffRingHomCondition + dimInProof a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        isIntegralAdjoin_35 y' (h b l) fun O hQ hO =>
          algebraMapMemO_7 𝒢 hsatImpl hValueNeZero_17 extInProof_5 (u' b) hMap_311 W hW O (hValuationSubringAlgebraic_2 O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact addBound_395 (by simpa using hfU.1) hTopologicalSpaceIdentity.1 (by omega) hb2
      refine hIB F 𝒢 a' X ConstantCoeffRingHomCondition d _ y' (h b l) w hHbasis (by omega) hX hμ ?_ (hHMemR b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact primesCondition_5 (by omega) (hMulBound_24 b m)
        · exact primesCondition_5 (by omega) (extInProof_6 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact hsizeInProof_2 k l'
    have hS : card β * X ^ ((d + 1) * size (ConstantCoeffRingHomCondition + dimInProof a' 4)) ≤
        (X ^ size (L + dimInProof a' 6)) ^ (d + 1) := by
      set S := size (ConstantCoeffRingHomCondition + dimInProof a' 4)
      have h1 : card β ≤ X ^ S := nLeSize hX (by rw [← hc4Impl]; omega)
      have h2 : 2 * S ≤ size (L + dimInProof a' 6) :=
        (sizeBound_14 _).trans (sizeBound_2 (by rw [← hc4Impl, ← hc6Impl]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + dimInProof a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + dimInProof a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + dimInProof a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [hGInProof_3]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (ConstantCoeffRingHomCondition + dimInProof a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (ConstantCoeffRingHomCondition + dimInProof a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := hPW 𝒢.K F 𝒢.z (logInProof_15 r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have hAlgebraMapIdentity_112 : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have hh1Impl : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (hAlgebraMapIdentity_112 _ (hHMemR b l).1).mpr (algebraMapMemO_7 𝒢 hsatImpl hValueNeZero_17 extInProof_5 (u' b) hMap_311 W hW O 𝒲.nat
        (fun m => (hAlgebraMapIdentity_112 _ (hMulBound_24 b m).1).mp (hgb b m)) (fun k l' => (hAlgebraMapIdentity_112 _ (extInProof_6 k l').1).mp (hsizeInProof_2 k l'))
        l)
    rw [hGInProof_3]
    refine sumLeOne_3 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (hh1Impl b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end Arithmetic.V.SharpForm
