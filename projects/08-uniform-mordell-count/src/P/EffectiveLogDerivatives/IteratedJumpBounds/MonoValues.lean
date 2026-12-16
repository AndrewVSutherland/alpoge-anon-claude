module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.UltrafilterFrames.IntermediateField
public import P.EffectiveVojtaInequality.UltrafilterFrames.ExistsIsTranscendenceBasisSuperset
public import P.EffectiveLogDerivatives.TangentVectorBounds.Indep

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory

private theorem xLePow_50 {G G₁ H G' : ℕ → ℕ} (hA : LiftCondition_17 G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.powLeSize (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem jBound_5 {G G₁ H G' : ℕ → ℕ} (hA : LiftCondition_17 G G₁ H G') {X : EtaleCoordinates} {g : ℕ} {J : ℝ}
    (hd : X.DisjointSubgroupEquivCondition G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', toNatInProof_17, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (xLePow_50 hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.powLeSize le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans toNatInProof_17.1

private theorem rBound_38 (X : EtaleCoordinates) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hvImpl : X.LinearIndependentCondition g v) :
    r ≤ X.s := by
  classical
  have hexpImpl := (Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.existsIsTranscendenceBasisSuperset Arithmetic.V.DerivationCharZeroTheory.intermediateFieldAdjoin).1
  have hSpanGtWithLp : Arithmetic.V.DerivationCharZeroTheory.DetIdentityCondition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hspanImpl : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [hexpImpl X.K X.κ X.s X.T X.D X.basis hSpanGtWithLp (v a) (hvImpl.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v hvImpl.2.1 _ (by rintro _ ⟨a, rfl⟩; exact hspanImpl a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem powLeLog {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.valuationStrictBound_2 g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.mulLeMax a₂ (hG.mulLeMax a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.add_memInProof a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.powBoundInProof_4 a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.powBoundInProof_4 a₅
  exact ⟨a₃, a₄, a₅, hG.mulLeMax (hG.up a₄ (by norm_num)) a₆⟩

private theorem midBound (g : ℕ) {J : ℝ} (hJImpl : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hJImpl]

theorem monoValues : LiftConditionSubmoduleCondition_2 := by
  intro mono n G G₁ H G' hA values mvPolynomialNeZero_4 exceptionalInProof_2 cardMembership space step below X E Φ r g v J hr algebraMapInProof_156 hΦ hvImpl
  have hG : ValuationCondition G := hA.1.1
  have hH : ValuationCondition H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (xLePow_50 hA le_rfl hi).2.2
  have hJImpl : 0 ≤ J := by
    obtain ⟨-, -, g', -, toNatInProof_17, -⟩ := algebraMapInProof_156
    exact EtaleCoordinates.jNonneg X toNatInProof_17
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) algebraMapInProof_156) hΦ hvImpl
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, hLe_60, b₆⟩ := powLeLog hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have hHGG_9 : g ≤ g₂ := by rw [hg₂]; nlinarith
  have hHGG : g₂ ≤ g₃ := (hG.valuationStrictBound_2 g₂).le
  have hHGG_3 : g ≤ g₃ := hHGG_9.trans hHGG
  have hHGG_14 : X.IntermediateFieldValMaskMaskData g₂ (G g₂) J :=
    EtaleCoordinates.valuationConditionHk X mono values hG (k := 3) hHGG_9 b₃ (fun b _ => hGG' _ (by norm_num) b) algebraMapInProof_156
  have hHGG_8 : X.IntermediateFieldValMaskMaskData g₃ (G g₃) J :=
    EtaleCoordinates.valuationConditionHk X mono values hG (k := 4) hHGG_3 hLe_60 (fun b _ => hGG' _ (by norm_num) b) algebraMapInProof_156
  have hPowIdentity_192 : X.DisjointSubgroupEquivCondition H g₃ J := by
    refine mono H G' X g g₃ 1 J hH hHGG_3 (by simpa using (xLePow_50 hA hLe_60 (by norm_num)).1) ?_ algebraMapInProof_156
    intro b _
    exact (hH.powLeSize (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have hHGG_7 : X.DisjointSubgroupEquivCondition G g₃ J :=
    mono G G' X g g₃ 4 J hG hHGG_3 hLe_60 (fun b _ => hGG' _ (by norm_num) b) algebraMapInProof_156
  have hrgImpl : r ≤ g := by
    have h := algebraMapInProof_156.1.card_le
    have := rBound_38 X hvImpl.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have hIdealIdentityNotMem : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast jBound_5 hA algebraMapInProof_156 b₆ (by norm_num)
  have hUnpairPairIdentity : (2 * g + 5) * u ≤ J / (g + 1) := midBound g hJImpl
  have hAddIdentity_422 : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left hJImpl hp₂ (by exact_mod_cast Nat.succ_le_succ hHGG)
  have hint : X.AlgebraicIndependentCondition (G g₂) v := by
    refine cardMembership X E Φ r g₂ v J hHGG_14 (EtaleCoordinates.unfoldInProof_2 X hΦ hHGG_9) (EtaleCoordinates.arithmeticInProof_225 X hvImpl hHGG_9) ?_
    intro Φ' latticeInProof_18 hsub
    rcases mvPolynomialNeZero_4 X E Φ' r g₃ v (-2 * u) J hHGG_8 latticeInProof_18 (EtaleCoordinates.arithmeticInProof_55 X hvImpl.1 hHGG_3) with hform | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self hJImpl (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.addBound_4 g₂)
        nlinarith
      obtain ⟨X', hGt_14, r', g₁, v', hr', hg₁, maxNonnegative_10, hHrHv, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J hPowIdentity_192 latticeInProof_18 (EtaleCoordinates.arithmeticInProof_225 X hvImpl hHGG_3) hΛ hform
      have h₁ := below X' E hGt_14 r' g₁ v' J hr' maxNonnegative_10 hHrHv hv'
      have h₂ := exceptionalInProof_2 X E Φ Φ' r g₃ v J hHGG_8 (EtaleCoordinates.unfoldInProof_2 X hΦ hHGG_3) latticeInProof_18 hsub
        (EtaleCoordinates.arithmeticInProof_55 X hvImpl.1 hHGG_3)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast hrgImpl
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left hJImpl (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact EtaleCoordinates.logBound_226 X hbasis (by linarith)
  have h := space X E Φ r g₃ v J hHGG_7 (EtaleCoordinates.unfoldInProof_2 X hΦ hHGG_3) (EtaleCoordinates.arithmeticInProof_55 X hvImpl.1 hHGG_3) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left hJImpl (by positivity) (by exact_mod_cast Nat.succ_le_succ hHGG_3)
  linarith

end Arithmetic.V.EffectiveLogDerivatives
