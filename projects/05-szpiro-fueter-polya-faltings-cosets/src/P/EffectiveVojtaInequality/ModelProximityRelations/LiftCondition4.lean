module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework NumberField Module AbcStatement Height Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)

variable {G : ℕ → ℕ}

private theorem mulLePow_3 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => mulLePow_3 hG b) hij b).trans (hG.1.iterate j hb)

private theorem xLePow_4 (hG : ValuationCondition G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (powBoundInProof_6 hG hij hb)

private theorem powBoundInProof_765 (hG : ValuationCondition G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem addLeMax (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := xLePow_4 hG hx (le_max_left i j) le_rfl
  have hy' := xLePow_4 hG hy (le_max_right i j) le_rfl
  have := powBoundInProof_765 hG (max i j) b
  nlinarith

private theorem mulLeMax_2 (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := xLePow_4 hG hx (le_max_left i j) le_rfl
  have hy' := xLePow_4 hG hy (le_max_right i j) le_rfl
  have := powBoundInProof_765 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem powBoundInProof_131 (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem powBoundInProof_1398 (hG : ValuationCondition G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (mulLePow_3 hG _))

private theorem boundedDegree {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded a P) : Bounded b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedDegree_7 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : NatDegreeBoundedDegreeCondition a q) : NatDegreeBoundedDegreeCondition b q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

private theorem mvPolynomialBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ModelInProof γ s Φ B} (hM : CardBoundedDegreeCondition a 𝓜) : CardBoundedDegreeCondition b 𝓜 :=
  ⟨hM.1.trans h, boundedDegree h hM.2.1, boundedDegree_7 h hM.2.2.1,
    fun f => boundedDegree_7 h (hM.2.2.2.1 f), fun β => boundedDegree h (hM.2.2.2.2 β)⟩

private theorem minLeRightNatAbs {Φ B : Type} {s l c W A b : ℕ} {κ : FrameTopSideSideData Φ B s}
    (hκ : κ.NatAbsMinCondition l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : NatAbsCondition b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem liftCondition_57 : LiftCondition_197 := by
  intro hGG G G' hGG' hRootInProof_4 argumentInProof_44 γ Φ B _ _ _ s 𝓜 I g δ C hs logHeightInProof_19 logHeightInProof_23 constructionInProof hOneBound_51 hExpSymNonneg
  have hG := hGG'.1
  obtain ⟨D, c₀, hDrestrict, hHDrestrict_2⟩ := hRootInProof_4 γ Φ B s 𝓜 g hs constructionInProof
  obtain ⟨l, starInProof_9⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, hHGG_2, hn, hHDrestrict⟩ := hHDrestrict_2 l
  obtain ⟨g₁, hHgg_3⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have hHgg_2 : CardBoundedDegreeCondition g₁ 𝓜 := mvPolynomialBoundedDegree_2 (by omega) constructionInProof
  have hLeAddRightIdentity_8 : C ≤ g₁ := hExpSymNonneg.trans (by rw [hHgg_3]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, toWInProof⟩ := argumentInProof_44 γ Φ B s 𝓜 I n k g₁ C logHeightInProof_19 logHeightInProof_23 hHgg_2 hn (by omega) hLeAddRightIdentity_8
  have hsg : s ≤ G^[0] g := by have := constructionInProof.1; simp only [Function.iterate_zero_apply]; omega
  have quotInProof_5 : Fintype.card Φ ≤ G^[0] g := by
    have := constructionInProof.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have hCastSuccIdentity : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := starInProof_9 ▸ xLePow_4 hG (mulLeMax_2 hG hgg (addLeMax hG
    (mulLeMax_2 hG (mulLeMax_2 hG (addLeMax hG (addLeMax hG
      (addLeMax hG hCastSuccIdentity hcg) hsg) (powBoundInProof_1398 hG g)) quotInProof_5) hgg)
    ((by omega : 2 ≤ 3).trans (powBoundInProof_1398 hG g)))) (by norm_num) le_rfl
  have subgroupInProof_125 : G (g + l) ≤ G^[10] g :=
    xLePow_4 hG (powBoundInProof_131 hG (addLeMax hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    hHgg_3 ▸ xLePow_4 hG (addLeMax hG hgg subgroupInProof_125) (by norm_num) le_rfl
  refine ⟨e, he.trans ((xLePow_4 hG (powBoundInProof_131 hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hMaxEqBy_3 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have hPowEqLeRfl_16 : g' ≤ G^[0] g' := le_rfl
  have hDivNeZeroDistinct : g ≤ G^[0] g' := hgg'
  have h3 := powBoundInProof_1398 hG g'
  have hW' : W ≤ G^[10] g' :=
    xLePow_4 hG (((by omega : W ≤ n + W + k).trans hHGG_2).trans subgroupInProof_125) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    xLePow_4 hG (((by omega : k ≤ n + W + k).trans hHGG_2).trans subgroupInProof_125) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := xLePow_4 hG (addLeMax hG
    (mulLeMax_2 hG hW' hMaxEqBy_3) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := xLePow_4 hG (addLeMax hG
    (mulLeMax_2 hG (mulLeMax_2 hG (mulLeMax_2 hG ((by omega : 2 ≤ 3).trans h3) hDivNeZeroDistinct)
      hMaxEqBy_3) hDivNeZeroDistinct) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, hmonoInProof_2⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := hmonoInProof_2 ▸ xLePow_4 hG (addLeMax hG (addLeMax hG
    (addLeMax hG (addLeMax hG (addLeMax hG (addLeMax hG
      (addLeMax hG (xLePow_4 hG hg₁ le_rfl hgg') (xLePow_4 hG hl le_rfl hgg'))
      (xLePow_4 hG hCastSuccIdentity le_rfl hgg')) (addLeMax hG hk' hA')) hMaxEqBy_3)
      (addLeMax hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') hPowEqLeRfl_16) (by norm_num) le_rfl
  have hHmonoIdentity_4 : G g₂ ≤ G' g' :=
    (xLePow_4 hG (powBoundInProof_131 hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have pointInProof_17 : W * d + 1 ≤ G' g' :=
    (xLePow_4 hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hCmax : max C 0 ≤ g := max_le hExpSymNonneg (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast constructionInProof.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left hCmax (by positivity)
    have hMulEqCard : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [starInProof_9]; push_cast; ring
    rw [hMulEqCard]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) hOneBound_51)
  have hCle : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ hCmax (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', hLamBound_4, hMaxInProof_4⟩ := toWInProof {κ | κ.NatAbsMinCondition l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (hCle.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => minLeRightNatAbs hκ (by omega) (by omega)) (hHDrestrict (W * d + 1) I logHeightInProof_19)
  have hToRealEqENNReal : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hMulZeroDistinct : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hMulZeroDistinct]
    refine le_min ?_ ?_
    · exact hLamBound_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hHmonoIdentity_4) hValuePos_38.le)
    · rw [mul_one_div, le_div_iff₀ hToRealEqENNReal, one_mul]
      exact_mod_cast pointInProof_17
  intro F _ _ hd J c t ϑ v hquotInProof logHeightInProof_20 hc hValuePos_4 hvImpl hDl hW hNormLeMul a b hclosedInProof
  have reflInProof_14 : IsUnit (derivationInProof_2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDl
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (logHeightInProof_19 F c t ϑ v logHeightInProof_20 reflInProof_14 hW hNormLeMul).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hOrdNonneg⟩ :=
    hGG γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at hOrdNonneg
  have hd1Impl : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min hValuePos_38 (by positivity)
  have hmAImpl : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hToRealEqENNReal]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hIsLocalRingEqIdeal : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hJImpl : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have expInProof_149 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hvImpl f
    simp only [AbcStatement.ht, hd] at h
    have hd0Impl : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hd0Impl] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hd0Impl.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => expInProof_149 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hq0Impl : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hq1Impl : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hToRealEqENNReal]; push_cast; linarith
  have coefficientNormInProof : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq0Impl
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) hq1Impl
  have hT2Impl : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hWEqPolynomial : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left hquotInProof hWEqPolynomial
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right hmAImpl (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 hWEqPolynomial
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) hq1Impl
    linarith
  have hDMemJ : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hclosedInProof (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' hDMemJ
  have frameInProof_2 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hMaxInProof_4 F hd J c t ϑ v u a' b' (hquotInProof.trans ?_) logHeightInProof_20 (fun g => (hc g).trans ?_) hValuePos_4 hvImpl ?_
    hDl hW hNormLeMul (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at hOrdNonneg
    have hMulEqLeMulOfOneLeLeft_17 : J ≤ d * J := le_mul_of_one_le_left (by linarith) hd1Impl
    linarith

end Arithmetic.V.EffectiveForm.ModelProximityRelations
