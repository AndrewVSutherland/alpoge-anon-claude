import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework NumberField Module AbcStatement Height Arithmetic.V
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData PrimeWittVectorCondition_4)
open Arithmetic.V.EffectiveForm (ValuationCondition Bounded CardBoundedDegreeCondition)

private def arithmeticAllDegreesForm_62 (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem mvPolynomialBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ModelInProof γ s Φ B}
    {g g' : ℕ} (h : CardBoundedDegreeCondition g 𝓜) (hg : g ≤ g') : CardBoundedDegreeCondition g' 𝓜 :=
  ⟨h.1.trans hg, boundedDegree h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => boundedDegree (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => boundedDegree ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => boundedDegree (h.2.2.2.2 β) hg⟩

private theorem xLePow_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.bLePow i b)

private theorem powBoundInProof_457 {G : ℕ → ℕ} (hG : ValuationCondition G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.addBound_4 (G^[i] b)
  omega

private theorem addLePow_125 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.add_memInProof hx (hG.up hy hji)

private theorem addLePow_147 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.add_memInProof (hG.up hx hji) hy

private theorem powBoundInProof_958 {G : ℕ → ℕ} (hG : ValuationCondition G) {g D c s m b : ℕ} (hg : g ≤ b) (hDrestrict : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : arithmeticAllDegreesForm_62 g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact hDrestrict.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := addLePow_125 hG h1 (xLePow_4 hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.add_memInProof h2 ((by norm_num : 3 ≤ 1000).trans (hG.powBoundInProof_7 b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.mulLeMax h3 (xLePow_4 hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.mulLeMax h4 (xLePow_4 hG hg 4)
  have h6Impl : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.add_memInProof h5 (powBoundInProof_457 hG 4 b)
  exact hG.mulLeMax (xLePow_4 hG hg 6) h6Impl

private theorem addLePow_140 {G : ℕ → ℕ} (hG : ValuationCondition G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have h8Impl : g + l ≤ G^[8] b := addLePow_147 hG (xLePow_4 hG hg 0) hl (by norm_num)
  have h9Impl : G (g + l) ≤ G^[9] b := hG.powBoundInProof_4 h8Impl
  have h10Impl : g + G (g + l) ≤ G^[10] b := addLePow_147 hG (xLePow_4 hG hg 0) h9Impl (by norm_num)
  exact ⟨h9Impl, h10Impl, hG.powBoundInProof_4 h10Impl⟩

private theorem addLePow_159 {G : ℕ → ℕ} (hG : ValuationCondition G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.mulLeMax ((by norm_num : 3 ≤ 1000).trans (hG.powBoundInProof_7 b)) (xLePow_4 hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.mulLeMax h2 (xLePow_4 hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.powBoundInProof_7 b)) (by norm_num)
  exact hG.add_memInProof h3 h4

private theorem addLePow_133 {G : ℕ → ℕ} (hG : ValuationCondition G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (hAddIdentity_12 : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨h9Impl, h10Impl, -⟩ := addLePow_140 hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) h9Impl
  have hW : W ≤ G^[9] g' := le_trans (by omega) h9Impl
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.add_memInProof hW ((by norm_num : 1 ≤ 2).trans (powBoundInProof_457 hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ addLePow_159 hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := addLePow_147 hG (xLePow_4 hG le_rfl 0) h10Impl (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := addLePow_125 hG s1 hl (by norm_num)
  have s3Impl : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := addLePow_125 hG s2 hD' (by norm_num)
  have s4Impl : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    addLePow_125 hG s3Impl (addLePow_147 hG hk hA' (by norm_num)) (by norm_num)
  have cardGt : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := addLePow_125 hG s4Impl hC' (by norm_num)
  have synthInstanceCheckSynthOrder : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := addLePow_125 hG cardGt hW (by norm_num)
  have valuationSubringMembership : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.add_memInProof synthInstanceCheckSynthOrder ((by norm_num : 1 ≤ 2).trans (powBoundInProof_457 hG 15 g'))
  exact hG.up (hG.powBoundInProof_4 valuationSubringMembership) (by norm_num)

private theorem addBound_272 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem valuationConditionHDrestrict : EffectiveFormLiftCondition_9 := by
  intro gInProof_3 hGG G G' hG hRootInProof_4 argumentInProof_44 γ Φ B _ _ _ s 𝓜 I g δ C hs logHeightInProof_19 logHeightInProof_23 extInProof_2 hδ hC
  have differentiableAtInProof_33 : ValuationCondition G := hG.1
  obtain ⟨D, c₀, hDrestrict, hHDrestrict⟩ := hRootInProof_4 γ Φ B s 𝓜 g hs extInProof_2
  have hsg : s ≤ g := by have := extInProof_2.1; omega
  have quotInProof_5 : Fintype.card Φ ≤ g := by have := extInProof_2.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hExpSymNonneg : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, starInProof_9⟩ : ∃ l, l = arithmeticAllDegreesForm_62 g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [starInProof_9, arithmeticAllDegreesForm_62]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left hExpSymNonneg hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, hHGG_2, hn, hMulNonposOfNonnegOfNonpos_3⟩ := hHDrestrict l
  have hLeTransIdentity_15 : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := argumentInProof_44 γ Φ B s 𝓜 I n k (g + G (g + l)) C logHeightInProof_19 logHeightInProof_23 (mvPolynomialBoundedDegree_2 extInProof_2 hLeTransIdentity_15) hn
    (by omega) (hC.trans (by exact_mod_cast hLeTransIdentity_15))
  refine ⟨e, he.trans (hG.le (addLePow_140 differentiableAtInProof_33 le_rfl (starInProof_9 ▸ powBoundInProof_958 differentiableAtInProof_33 le_rfl hDrestrict hsg quotInProof_5)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have hAckMembershipIdentity_2 : l ≤ G^[7] g' := starInProof_9 ▸ powBoundInProof_958 differentiableAtInProof_33 (by omega) hDrestrict (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ addLePow_133 differentiableAtInProof_33 (by omega) (by omega) (le_trans (by omega) hDrestrict) hAckMembershipIdentity_2 (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : FrameTopSideSideData Φ B s | κ.NatAbsMinCondition l c₀ W A}, EffectiveForm.ModelProximityRelations.NatAbsCondition g₂ κ := by
    intro κ hκ
    obtain ⟨hExpIdentity_8, hκ⟩ := hκ
    refine ⟨fun i => (hExpIdentity_8 i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have hMulNonposOfNonnegOfNonpos : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', hLamBound_4, hMaxInProof_4⟩ := hF {κ | κ.NatAbsMinCondition l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right hMulNonposOfNonnegOfNonpos hr0.le; linarith) hsize (hMulNonposOfNonnegOfNonpos_3 A I logHeightInProof_19)
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have hWpos : (0 : ℝ) < 3 * W + 1 := by positivity
  have evalInProof_32 : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := addBound_272 differentiableAtInProof_33 g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have liftInProof_38 : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have hOneBound_40 : 1 ≤ G' g' := by have := differentiableAtInProof_33.valuationStrictBound_2 g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right liftInProof_38 hValuePos_38.le
      linarith
    · rw [mul_one_div, le_div_iff₀ hWpos]; linarith
  intro F _ _ J c t ϑ v hquotInProof logHeightInProof_20 hc hValuePos_4 hvImpl hDl hW hNormLeMul a b hclosedInProof
  have reflInProof_14 : IsUnit (derivationInProof_2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDl
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (logHeightInProof_19 F c t ϑ v logHeightInProof_20 reflInProof_14 hW hNormLeMul).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hOrdNonneg⟩ :=
    hGG γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨hMulNonposOfNonnegOfNonpos_4, hMulNonposOfNonnegOfNonpos_2⟩ := gInProof_3 F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min hValuePos_38 (by positivity)
  have hMinEqMinLeRight : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have hW1Impl : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one hWpos]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have hIsLocalRingEqIdeal : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((hMulNonposOfNonnegOfNonpos_2 _).1).trans hquotInProof
  have hJ0Impl : 0 < J := by
    rcases le_or_gt J 0 with hJ0Impl | hJ0Impl
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le hJ0Impl]
    · exact hJ0Impl
  have hAddEqBy_160 : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := hIsLocalRingEqIdeal.trans (mul_le_mul_of_nonneg_right hMinEqMinLeRight hJ0Impl.le)
    rw [one_div_mul_eq_div, le_div_iff₀ hWpos, one_mul] at h1
    exact h1
  have hmle : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (hMinEqMinLeRight.trans hW1Impl) hJ0Impl.le
    linarith
  have hMinEqMulLeMulOfNonnegRight : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) hJ0Impl.le
  have hFE : cfInProof_2 F ≤ J := by
    rw [← hMulNonposOfNonnegOfNonpos_4]
    exact (((hMulNonposOfNonnegOfNonpos_2 1).2.2 _ hOneBound_40).trans hquotInProof).trans hmle
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by linarith
  have expInProof_149 : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := hvImpl f
    simp only [AbcStatement.ht] at h
    rw [div_le_iff₀ hd0Impl] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg hJ0Impl.le hd0Impl.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => expInProof_149 f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hEquivPerm : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (hvImpl f).trans (mul_le_mul_of_nonneg_right hC hJ0Impl.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hAr : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have hToRealEqENNReal : (0 : ℝ) < A := by rw [hAr]; positivity
  have hq0Impl : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have hq1Impl : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one hToRealEqENNReal, hAr]; linarith
  have coefficientNormInProof : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq0Impl
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left hq1Impl (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have hT2Impl : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left hAddEqBy_160 hd0Impl.le
    linarith
  have hDMemJ : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hclosedInProof (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl hDMemJ
  have frameInProof_2 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hMaxInProof_4 F J c t ϑ v u a' b' (((hMulNonposOfNonnegOfNonpos_2 _).2.2 _ hG₂).trans (hquotInProof.trans hMinEqMulLeMulOfNonnegRight)) logHeightInProof_20
    (fun g => (hc g).trans hMinEqMulLeMulOfNonnegRight) hValuePos_4 hvImpl ?_ hDl hW hNormLeMul
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have hCardIdentity_102 : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [hCardIdentity_102]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at hOrdNonneg
    linarith

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
