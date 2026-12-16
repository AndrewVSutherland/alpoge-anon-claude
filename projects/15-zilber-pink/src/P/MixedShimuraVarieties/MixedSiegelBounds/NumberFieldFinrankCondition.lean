import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.SiegelModularVarieties.ThetaValueFields.SubalgebraLeFinrank
import P.SiegelModularVarieties.TangentSpaceHeights.InlBoth
import P.SiegelModularVarieties.NoetherianClosedSets.OrderReductionHypotheses

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MonoidSymTheory
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits NumberField
variable {g M : ℕ}
def matrixValuationSubring (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def SubmoduleCompletionPairIdentityData (r : ℕ) (𝒯 : Finset (Finset (toLexInProof g M))) (C : ℕ) : Prop := ∀ T ∈ detEqUniv g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖OptimalSubvarieties.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, OptimalSubvarieties.co M T (none, c)‖ → (∀ o, ‖OptimalSubvarieties.co M T‖ ≤ X * ‖fun c => OptimalSubvarieties.co M T (o, c)‖) →
    ∀ i j, |(ssImpl T i j).im| ≤ C * Real.log X
def ExpNumberFieldCondition (r : ℕ) (𝒯 : Finset (Finset (toLexInProof g M))) (C : ℕ) : Prop := ∀ T ∈ detEqUniv g r,
  ∀ (P : elimAddCases g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖OptimalSubvarieties.co M T c'‖ ≤ Real.exp β * ‖OptimalSubvarieties.co M T c‖) → ∀ i j, |(ssImpl T i j).im| ≤ C * β
def NumberFieldFinrankCondition_78 (g r M e : ℕ) : Prop := ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end OptimalSubvarieties.MonoidSymTheory

namespace OptimalSubvarieties.B.RealDepData
open Matrix Complex SiegelModularVarieties Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (X : RealDepData)
include X
theorem orderReductionHypothesesLeLog {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c₀ τ → (∃ i, δ ≤ ‖spanBound M τ i‖) ∧
    (∀ i, ‖spanBound M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, spanBound M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + relBoundArithmeticAction τ))) ≤ ‖ringHomBound M τ y‖ ∧ ‖ringHomBound M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ detEqUniv g r, MatrixIsSymmHermiteHermiteData c₀ (rankLeMinpoly T) → ∀ Y, 2 ≤ Y → OrderReductionHypotheses 𝒯 Y (co M T) →
      ∀ i j, |(ssImpl T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, k1Impl⟩, k2Impl⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have hY0Impl : 0 ≤ Y := by linarith
  have hL := logBound_26 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (spanBoundIdentity hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have n2Impl : ‖co M T‖ ≤ Y * C₁ := (k2Impl none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [spanBoundIdentity hT.1]; exact d2 c) hY0Impl)
  simp only [spanBoundIdentity hT.1] at k1Impl
  have t1 : relBoundArithmeticAction (rankLeMinpoly T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact tLeLog (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (k1Impl.trans (mul_le_mul_of_nonneg_left (d3 U hU) hY0Impl)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have p3Impl : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have primrecGtPair : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(fderivGt (ssImpl T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (fderivGt (ssImpl T) o).im)) * ‖ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ finsuppAntidiagIffDegree o)‖ :=
      normIdentity_56 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, morGtIdentity hT, norm_mul, expIdentity_10, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, l2Impl⟩ := hl _ hr (morGt T *ᵥ finsuppAntidiagIffDegree o)
    generalize (fderivGt (ssImpl T) o).im = w at hb ⊢
    have u1 := tLeLog (t := Real.pi * w) hδ hC₂ hY (n1.trans ((k2Impl o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right l2Impl (Real.exp_pos _).le) hY0Impl)))
    have primrecGtUnpair := tLeLog (t := -(Real.pi * w) + -(C₂ * (1 + relBoundArithmeticAction (rankLeMinpoly T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans n2Impl)))
    rw [← e₂] at u1
    rw [← e₃] at primrecGtUnpair
    have wittVector : C₂ * (1 + relBoundArithmeticAction (rankLeMinpoly T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases existsIsRelPrimePderiv ((X.maxLeMaxRightMap g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (ringHomEqSupport i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (ringHomEqSupport i))
    have a3 := abs_le.1 (hI (ringHomEqSupport j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem univFilter_41 {b : ℕ} (G : MixedSiegelBounds.PureGoodValuationConditionLieData g M b) : MonoidSymTheory.SubmoduleCompletionPairIdentityData r (univFilter_2 g M) (MonoidSymTheory.matrixValuationSubring g b) := by
  have b1Impl : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.factorialBound)
  have analyticAtInProof := Real.log_nonneg b1Impl
  have l1 := Real.log_le_self (zero_le_one.trans b1Impl)
  have hG := G.good
  intro T hT U hU Y hY k1Impl k2Impl i j
  obtain ⟨γ, h, m1, prodEqMul, -⟩ := (X.maxLeMaxRightMap g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.prodEqMul g r).2.2.1 γ h
  have := X.orderReductionHypothesesLeLog (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 prodEqMul Y hY
    (X.orderReductionHypothesesArithmetic hG h hT ⟨⟨U, hU, k1Impl⟩, k2Impl⟩) i j
  rw [(X.arithmeticActionIdentity_69 h e hT).2.2, Matrix.add_apply, add_im, matrixInProof_12, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg analyticAtInProof, MonoidSymTheory.matrixValuationSubring]
  push_cast
  gcongr
end OptimalSubvarieties.B.RealDepData

namespace OptimalSubvarieties.MonoidSymTheory
open Filter Topology Matrix Complex SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits NumberField SiegelModularVarieties.GaloisOrbitLemmas.I
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_13 submoduleInProof_11 MvPolynomialTotalDegreeCondition_2)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (CardSubalgebraCondition Bd ExpElimCondition padicIntDistinct mvPolynomialInProof_26 mvPolynomialInProof_16 CardNatAbsCondition)
open SiegelModularVarieties.GaloisOrbitLemmas.R (symIdentity_2)
variable {g r M m n : ℕ}
theorem univFilter_41 {𝒯 : Finset (Finset (toLexInProof g M))} {k : ℕ} (H : SubmoduleCompletionPairIdentityData r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ExpNumberFieldCondition r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => OptimalSubvarieties.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem condIdentity_7 (maxLeMaxRightMap : MorGtIsSymmCondition) (b1Impl : B1Impl) {𝒯 : Finset (Finset (toLexInProof g M))} {C : ℕ} (H : ExpNumberFieldCondition r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ CardSubalgebraCondition U) :
    ∀ (I : submoduleSubmoduleZMod g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ detEqUniv g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → OptimalSubvarieties.co M T c₀ ≠ 0 → F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (elimAddCases g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((ssImpl T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, primrecGtUnpair⟩, wittVector⟩, hμ, u4, hNLeT_2⟩ := cNePolynomial hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have subIsSymm := ((maxLeMaxRightMap g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, a4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) h.2 (morGt T) _ subIsSymm
  generalize mvPolynomialEqAeval _ _ _ = T' at a1 a2 a3 a4Impl
  have n : ∀ c, ‖OptimalSubvarieties.co M T' c‖ = ‖OptimalSubvarieties.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.totalDegreeEqAeval, mul_div_cancel₀ _ h0,
      (((b1Impl g r).1 T h).2.2.2 M c).1, (((b1Impl g r).1 T' a1).2.2.2 M c).1, a2, a3, a4Impl, add_mulVec, dotProduct_add,
      add_div, ThetaGaloisAction.addEqMul, ← mul_assoc, norm_mul, ThetaGaloisAction.expIdentity_10, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (inlIdentity c.1 j : ℂ)) ⬝ᵥ (fun j => (inlIdentity c.1 j : ℂ)) = (((inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (elimAddCases g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (elimAddCases g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := aIdentity (subIsSymm.map im) (t := μ / Real.pi + t') (a4Impl ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, primrecGtUnpair⟩ wittVector
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, hNLeT_2 c' h']) (by
      have q1Impl : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have q2Impl := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q q2Impl
      push_cast at ht q2Impl
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem morGtCardLe (modelInProof : DetMatrixCondition) {q : ℕ} (hq : Fintype.card (idealMvPowerSeries_2 g) = q) : ∀ (T : Pt (g + r)) (c P : ℝ), MorGtSubmoduleCondition c T → 1 ≤ P → Bd P (ofRealIdentity (rankLeMinpoly T)) →
    (∀ i j, |(ssImpl T i j).im| ≤ P) → Bd ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (grImpl T) := by
  intro T c P h colIdentityMemValuationSubring h1 h2
  have v : Bd 1 (morGt T) := h.2.2.1
  have w := cardInProof_3 h1 v
  have x : Bd (1 + Fintype.card (idealMvPowerSeries_2 g) * (P * 1)) (I • matrixInProof_12 (morGt T) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * morGt T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [matrixInProof_12] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := cardInProof_3 (A := _ᵀ) (fun i j => x j i) (oneApplyApplyIte ℂ)
  have y := cardInProof_3 (cardInProof_3 (A := _ᵀ) (fun i j => w j i) (oneApplyApplyIte ℝ)) v
  have y' := cardInProof_3 (cardInProof_3 (A := _ᵀ) (fun i j => v j i) (oneApplyApplyIte ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left colIdentityMemValuationSubring q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans colIdentityMemValuationSubring)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans colIdentityMemValuationSubring)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : subalgebraInProof_3 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(modelInProof g r T h.1).2.2.1]
  intro i j
  rw [analyticAtIdentity, detEqFromCols, reindex_apply, submatrix_apply]
  generalize (e3Impl g r).symm i = a, (e3Impl g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem isIntegralLeBaseVar (l2Impl : TendstoFilterCondition) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (f2 : ThetaFunctions.NumberFieldLamCondition) (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (hCardBound_3 : LieCondition) (b1Impl : B1Impl) {c 𝒯} (valuationLtOne : ValuationCondition g M c 𝒯) (b : OffMonoBaseVarTData g r M 𝒯) {c0InProof_2 C2Impl K e q : ℕ}
    (H1 : ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData c τ → MumfordTateBounds.subalgebraInProof M k τ → MumfordTateBounds.DerivationMvPolynomialCondition M k τ η →
      ∀ i j, |ofRealIdentity τ i j| ≤ c0InProof_2 * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : ExpNumberFieldCondition r 𝒯 C2Impl)
    (YPairCondition : ∀ (T : Pt (g + r)) (c P : ℝ), MorGtSubmoduleCondition c T → 1 ≤ P → Bd P (ofRealIdentity (rankLeMinpoly T)) → (∀ i j, |(ssImpl T i j).im| ≤ P) → Bd (K * P) (grImpl T))
    (expSym_6 : NumberFieldFinrankCondition_78 (g + g) (r + r) M e) (hq : Fintype.card (elimAddCases (g + g) (r + r) M × elimAddCases (g + g) (r + r) M) = q) :
    ∀ (I : submoduleSubmoduleZMod g r M m) c₀ T T' (s : Fin m → ℂ) (k : snocLast) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      RelativeInequalityAt I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (c0InProof_2 + C2Impl + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : submoduleAddSubmonoid (g + r), baseVarInProof α ∧ Bd P (grImpl (arithmeticActionImpl α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (b1Impl g r).2 g r M
  intro I c₀ T T' s k _ D η P h D0Impl hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have comapIffValuation : ∀ j c, OptimalSubvarieties.co M (cond j T' T) c = OptimalSubvarieties.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (condDistinct_2 h j).2.2 c, F.totalDegreeEqAeval, ← mul_assoc,
        div_mul_cancel₀ _ D0Impl, mul_div_cancel₀ _ (condDistinct_2 h j).2.1]
  have n0 := fun j => div_ne_zero (condDistinct_2 h j).2.1 D0Impl
  have E1Impl := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have subalgebraInProof_4 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : elimAddCases (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := ThetaFunctions.existsFiniteEmptyInclusion c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, n2Impl⟩ := expSym_6 (boundedDegreeMembership T T') k (fun i => a i.1 / a i.2) ⟨((hCardBound_3 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, OptimalSubvarieties.co M (boundedDegreeMembership T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (comapIffValuation false _) (comapIffValuation true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [rtImpl, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (heightLeFinrank_4 (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, n2Impl.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (c0InProof_2 + C2Impl + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := condDistinct_2 h j
    replace comapIffValuation := comapIffValuation j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 comapIffValuation n0
    have nu : ∀ c, spanBound M (rankLeMinpoly T₀) c = _ := fun c => (((b1Impl g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (comapIffValuation _)
    obtain ⟨α, a1, a2⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c valuationLtOne.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, a4Impl⟩ := mulMembershipEqToR l2Impl prodEqMul maxLeMaxRightMap a1 t1
    obtain ⟨i1Impl, i2Impl⟩ := (subgroupInProof_2 g γ (rankLeMinpoly T₀)).2 M c 𝒯 k valuationLtOne.base valuationLtOne.maxIdentity.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k), fun c c' => by
      rw [matrixIdentity_3, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have b1Impl := H1 _ k η (a3 ▸ a2.2.1) i1Impl (i2Impl η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have b2Impl := H2 T₀ t1 (OptimalSubvarieties.co M T₀ · ≠ 0) E subalgebraInProof_4 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [comapIffValuation c, comapIffValuation c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (comapIffValuation c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at b1Impl
    have : 0 ≤ c0InProof_2 * E := by positivity
    have : 0 ≤ C2Impl * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (YPairCondition _ c ((c0InProof_2 + C2Impl + 1) * E) a2 (by linarith) (fun i j => (b1Impl i j).trans (by linarith))
      (fun i j => a4Impl i j ▸ (b2Impl i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem existsMonoidCard (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : submoduleAddSubmonoid G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → CoreCondition 32 γ.1 1 :=
  ⟨_, _, inferInstance, (ThetaGaloisAction.matrixZMod 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => ThetaGaloisAction.subalgebraIffIdeal.2 (h.trans (map_one _).symm)⟩

theorem goodRBound (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (ci : SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring)
    (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (h3 : IntegralClosureBounds.H3Impl) (re : GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (aevalNeEval : GaloisOrbitLemmas.ContainsSpecialLinearCharZero_5) (op : GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (decayLog : SiegelOptimalBounds.ValuationConditionPolynomial)
    (f2 : ThetaFunctions.NumberFieldLamCondition) (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) (X₀ : B.RealDepData) (hCardBound_3 : LieCondition) {R₁ : ℕ} (G : MixedSiegelBounds.PureGoodValuationConditionLieData g M (SiegelOptimalBounds.E 95 M))
    (hT : ∀ U, U ∈ univFilter_2 g M ↔ CardSubalgebraCondition U) (cutExistsInjective : MixedSiegelBounds.SubringMvPolynomialCondition_2) (lv : MixedSiegelBounds.subringInProof 6 g M) (finiteTypeEqSpec : MixedSiegelBounds.repEqTop g r M R₁)
    (lc : NumberFieldFinrankCondition_78 (g + g) (r + r) M (SiegelOptimalBounds.E 41 R₁)) : ContainsSpecialLinearCharZero_6 g r M (SiegelOptimalBounds.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨l2Impl, prodEqMul, maxLeMaxRightMap, b1Impl⟩ : TendstoFilterCondition ∧ CharZeroSymplecticGroupCondition ∧ MorGtIsSymmCondition ∧ B1Impl := ⟨X₀.l2Impl, X₀.prodEqMul, X₀.maxLeMaxRightMap, X₀.b1Impl⟩
  have valuationLtOne := G.good
  have b := X₀.submoduleInProof_8 g r M _ _ valuationLtOne
  have r1 : R₁ ≤ R₀ := (SiegelOptimalBounds.rBound _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (finiteTypeEqSpec.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (finiteTypeEqSpec.2.trans r1)
  have hOneBound_23 : M ≤ R₀ := (SiegelOptimalBounds.rBound _ _).trans (finiteTypeEqSpec.1.trans r1)
  have z1Impl : SiegelOptimalBounds.E 95 M ≤ R₀ := finiteTypeEqSpec.1.trans r1
  have z2Impl : SiegelOptimalBounds.E 4 (SiegelOptimalBounds.E 95 M) ≤ R₀ := ((SiegelOptimalBounds.stepIffWIdentityLe 4 finiteTypeEqSpec.1).trans (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _)).trans hb
  have powMemAddSubmonoid : SiegelOptimalBounds.E 41 R₁ ≤ R₀ := (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _).trans hb
  have finCasesExacts : SiegelOptimalBounds.E 9 R₁ ≤ R₀ := (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _).trans hb
  have connInProof := MixedSiegelBounds.R.cardBound_29 hR hg₀ hr₀ hOneBound_23
  have connInProof_2 := MixedSiegelBounds.R.cardBound_78 hR hg₀
  have hDistB := (MixedSiegelBounds.R.cardBound_29 (hR.E 1) (MixedSiegelBounds.R.addBound_37 hR hg₀ hg₀) (MixedSiegelBounds.R.addBound_37 hR hr₀ hr₀) (SiegelOptimalBounds.cardLeMinpoly 1 hOneBound_23)).trans_eq (SiegelOptimalBounds.addIdentity_3 1 1 R₀)
  have powEqMul_13 := univFilter_41 (X₀.univFilter_41 (r := r) G) valuationLtOne.base.card
  have lo := condIdentity_7 (m := m) maxLeMaxRightMap b1Impl powEqMul_13 hT
  obtain ⟨C2Impl, mapDomainEqDegree⟩ := both (m := m) b hT
  have ar := isIntegralLeBaseVar (m := m) l2Impl subgroupInProof_2 f2 c1 prodEqMul maxLeMaxRightMap hCardBound_3 b1Impl valuationLtOne b (decayLog g M _ G.pure.1.1) powEqMul_13 (morGtCardLe X₀.modelInProof rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 subalgebraInProof_4 E2 using cutExistsInjective g M lv r R₁ finiteTypeEqSpec
  have E1Impl := fun c₀ T h h' f hf => (subalgebraInProof_4 c₀ f hf).2 T h h'
  replace subalgebraInProof_4 := fun c₀ f hf => (subalgebraInProof_4 c₀ f hf).1
  have hPowIdentity_39 : matrixValuationSubring g (SiegelOptimalBounds.E 95 M) * 4 ^ g ≤ SiegelOptimalBounds.E 1 R₀ := SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by
    unfold matrixValuationSubring
    generalize SiegelOptimalBounds.E 95 M = y at z1Impl
    repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  generalize matrixValuationSubring g (SiegelOptimalBounds.E 95 M) * 4 ^ g = y₁, SiegelOptimalBounds.E 4 (SiegelOptimalBounds.E 95 M) = y₂, SiegelOptimalBounds.E 41 R₁ = e, SiegelOptimalBounds.E 9 R₁ = y₄,
    Fintype.card (elimAddCases g r M) = y₅, Fintype.card (idealMvPowerSeries_2 g) = y₆, Fintype.card (elimAddCases (g + g) (r + r) M) = y₇ at lo ar subalgebraInProof_4 z2Impl powMemAddSubmonoid finCasesExacts connInProof connInProof_2 hDistB hPowIdentity_39
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨fEqFinrank, hC3⟩ : ∃ fEqFinrank, fEqFinrank = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← hC3] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', heImpl, he⟩ := GaloisOrbitLemmas.R.dLePow_2 m 0 fEqFinrank
  rw [Nat.ceil_natCast] at heImpl
  obtain ⟨matrixInProof_11, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := aevalNeEval n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, submoduleInProof_10 (MvPolynomial.X (none : Option (elimAddCases g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, submoduleInProof_10 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨SiegelOptimalBounds.submoduleMvPolynomial_10 _ (by omega), fun c₀ f hf =>
        SiegelOptimalBounds.matrixInProof_46 (subalgebraInProof_4 c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, hMatrixIdentity_22, hf⟩ := existsMonoidCard (subgroupEquiv g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * matrixInProof_11 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (by rw [hC]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))),
    SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (by rw [hν, hMatrixIdentity_22, e₁, hC', heImpl, hC3, subgroupEquiv]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D polynomialInProof hZImpl => ?_⟩
  clear z1Impl z2Impl powMemAddSubmonoid finCasesExacts connInProof connInProof_2 hDistB hPowIdentity_39 hC hC' hC3 heImpl e₁ hMatrixIdentity_22 b₁ b₂ subalgebraInProof_4 powEqMul_13 r1 hg₀ hr₀ hOneBound_23 hb hm₀ hn₀
  have x2Impl := D.two
  have finsuppAntidiagIffDegree : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := mulMemAMembershipMem D.mod
  have hLocIdentity_2 := polynomialInProof.2.2.2.2.1
  obtain ⟨y1Impl, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2Impl).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : elimAddCases g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (x2Impl.trans xl) xl
    (pow_mul X _ matrixInProof_11 ▸ (finsuppAntidiagIffDegree (by omega)).trans hZImpl) _ (submoduleRename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2Impl fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finrankPos D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have pointSubmodule : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) x2Impl
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have hSubmoduleIdentity_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((submoduleInProof_10.X 0).mul q2Impl).mono (pointSubmodule.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, finrankEqProd⟩ := isOpenMemTarget D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := linearIndependentIdentity l2Impl j2Impl withReducibleInProof_5 hValuationSubringGtPowerSeries c0 ci c2 prodEqMul maxLeMaxRightMap hCardBound_3 b1Impl b hf q3Impl q4Impl (linearIndependentMemSubmodule matrixInProof_30 op D.mod
    (fun φ i => q5 φ i _ (by simp [IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := valuationLtOne.maxIdentity.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ y1Impl (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 valuationLtOne.maxIdentity.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, hLocIdentity_2,
          ThetaGaloisOrbits.mvPolynomialInProof_7, InrInlCondition.powEqI, sub_eq_zero]
        convert ThetaGaloisAction.mulEqPow 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, n2Impl, -⟩ := finrankEqProd p hp.2 h
      choose U u1 primrecGtUnpair wittVector using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← E1Impl _ _ (condDistinct_2 polynomialInProof j).1 (condDistinct_2 polynomialInProof j).2.1 f hf, (condDistinct_2 polynomialInProof j).2.2, ← hLocIdentity_2]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [IntegralClosureBounds.mvPolynomialIdentity_3 φ a1, ← funext h2, IntegralClosureBounds.valueEqZero_2, MvPolynomial.aeval_rename] at this
        rw [← this, ← hLocIdentity_2, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, gLePow, -⟩ := cNePolynomial n1 C0 n2Impl (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (gLePow _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (gLePow _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, primrecGtUnpair _, primrecGtUnpair _, hp.1.trans hLocIdentity_2, fun c =>
        ⟨(congrFun (wittVector false) c).symm, (congrFun (wittVector true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.optionEquivLeftEqAeval i).symm⟩ (fun h => q1Impl (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (hSubmoduleIdentity_4 Z ((finsuppAntidiagIffDegree (by omega)).trans hZImpl)) ((evalEqAeval_3 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) polynomialInProof
  clear R y1Impl y2 E1Impl E2 hk Eq q5
  replace finrankEqProd := fun p hp => finrankEqProd _ (cardGt p hp).1.2 (s1.mem p hp).1
  have algebraMapIdentity_3 : ∀ j (v : submoduleInProof_9 (subgroupEquiv g r)), cond j (tj true v) (tj false v) = tj j v := fun j v => j.rec rfl rfl
  have evalFderiv := fun p hp j => algebraMapIdentity_3 j _ ▸ condDistinct_2 (cardGt p hp).2.2 j
  have logLeSubmodule : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 x2Impl
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨q1Impl, ⟨size p1 (submoduleRename (hSubmoduleIdentity_4 _ le_rfl) _) (le_trans ?_ (finsuppAntidiagIffDegree (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(cardGt p hp).2.1 ▸ ((hCardBound_3 g r g r).1 _ _).1.2 ⟨(evalFderiv p hp _).1, (evalFderiv p hp _).1⟩, (cardGt p hp).2.1⟩,
    fun γ => ⟨(s4Impl γ).1, (s4Impl γ).2.1, fun j => ((b.mem _).1 ((s4Impl γ).2.2 j).1).1⟩, fun w => (s3Impl w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self x2Impl).le).trans
        ((pow_add _ _ _).ge.trans (finsuppAntidiagIffDegree (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (evalFderiv p hp j).1
      (finrankEqProd p hp).1 (finrankEqProd p hp).2.1 (one hR) ((finrankEqProd p hp).2.2 R hR hw).1 (evalFderiv p hp j).2.1 (evalFderiv p hp j).2.2 ?_,
    ⟨C2Impl * (2 * X + X * A), fun p hp R hR hw hh j i i' => (mapDomainEqDegree I C X t _ _ _ j _ _ (evalFderiv p hp j).1 (finrankEqProd p hp).1 C0
      (finrankEqProd p hp).2.1 (one hR) ((finrankEqProd p hp).2.2 R hR hw).1 (evalFderiv p hp j).2.1 (evalFderiv p hp j).2.2
      (((finrankEqProd p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (s4Impl γ).2.2 j, fun p hp => ⟨(cardGt p hp).2.2, (cardGt p hp).1.2⟩, q6⟩, synthInstanceCheckSynthOrder⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2Impl).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self x2Impl).le).trans ((pow_succ _ _).ge.trans
      (finsuppAntidiagIffDegree (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, e3Impl, e4⟩ := cardGt p hp
    obtain ⟨k, d, k1Impl, k2Impl, k3, k4⟩ := finiteDimensionalNeIsIntegral_2 p1 h3 D.mod φ hW (e1 ▸ h)
    have bddSigmaLe := (pow_one X).ge.trans (finsuppAntidiagIffDegree (by omega))
    have uniformPointsIffValuationSubring : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, addBound⟩ := ar I c₀ _ _ _ k d _ _ e4 k3 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ k4 i) (he X _ _ W x2Impl bddSigmaLe hW k2Impl).2
    simp only [algebraMapIdentity_3] at addBound
    refine ⟨⟨N', e3Impl ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ uniformPointsIffValuationSubring (by omega)))⟩, fun j =>
      (addBound j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ uniformPointsIffValuationSubring (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end OptimalSubvarieties.MonoidSymTheory
