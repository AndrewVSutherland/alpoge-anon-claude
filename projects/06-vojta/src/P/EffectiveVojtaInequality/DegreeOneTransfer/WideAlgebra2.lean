import P.EffectiveVojtaInequality.DegreeOneCharPStep.NumberFieldMvPolynomialCondition
import P.EffectiveVojtaInequality.DegreeOneTransfer.WideAlgebra

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open NumberField Module Arithmetic.V
open Arithmetic.V.EffectiveForm (ValuationCondition Lift)
open Arithmetic.V.DegreeOneTransfer (MvPolynomialIsHomogeneousCondition_5)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.FiniteOfDegreeEqTotalDegreeTheory (DegreeCarrier cardBound_61)
open Arithmetic.Variants.LogDerivativeLemmas.MatrixDetNumberFieldCondition.RangeConditionArithmeticCondition (addMemLeMaxLeft leMaxLeftLeMaxRight derivIdealSheafIteratePowLeLeMax powBoundInProof_517 factorialInProof_142 cLePow_5)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.RelsMulNonnegIffOfPosRightTheory (numberFieldDen)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem wideAlgebra : EffectiveFormLiftCondition_7 := by
  intro bGt cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : ValuationCondition G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := DegreeCarrier σ κ with hμ
  obtain ⟨c₀, hMinLeRightIdentity_2, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have hValueNonneg_89 : 0 < k' := by
    have := hG.addBound_4 (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', hWideArithmeticCarrier, hLamBound_4⟩ := wide (ArithmeticCarrier_2 α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn hValueNonneg_89
  set N := card (ArithmeticCarrier_2 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have logLeNatAbs : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have prodEqZero : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have hOnePointEqIndicatorIdentity : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have hCardIdentity_47 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have hCardIdentity_7 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have l2Impl : 2 ≤ G^[2] g := cLePow_5 hG 2
  have expLeNorm : 3 ≤ G^[3] g := cLePow_5 hG 3
  have logLeMul : 4 ≤ G^[4] g := cLePow_5 hG 4
  have lm : m ≤ G^[2] g := (cardBound_61 σ κ).trans (derivIdealSheafIteratePowLeLeMax hG (addMemLeMaxLeft (l := 1) hG hOnePointEqIndicatorIdentity l1) hCardIdentity_7)
  have lcs : cs ≤ G^[3] g := powBoundInProof_517 hG lm
  have hPowIdentity_329 : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    addMemLeMaxLeft hG (addMemLeMaxLeft (l := 5) hG (addMemLeMaxLeft (l := 4) hG (addMemLeMaxLeft (l := 3) hG (addMemLeMaxLeft (l := 2) hG
      (addMemLeMaxLeft (l := 1) hG logLeNatAbs ln) prodEqZero) la) la') hOnePointEqIndicatorIdentity) lE
  have hPowEqPowBound_23 : c₀ ≤ G^[7] g := hMinLeRightIdentity_2.trans (powBoundInProof_517 hG hPowIdentity_329)
  have hPowIdentity_698 : c₀ * k ≤ G^[8] g := leMaxLeftLeMaxRight hG hPowEqPowBound_23 prodEqZero
  have liftInProof : W ≤ G^[5] g := addMemLeMaxLeft hG (addMemLeMaxLeft (l := 4) hG (leMaxLeftLeMaxRight (l := 1) hG hOnePointEqIndicatorIdentity prodEqZero) lcs) l2Impl
  have hLiftIdentity_2 : Γ ≤ G^[11] g :=
    leMaxLeftLeMaxRight hG (leMaxLeftLeMaxRight (l := 3) hG l2Impl logLeNatAbs) (addMemLeMaxLeft (l := 10) hG (addMemLeMaxLeft (l := 9) hG hPowIdentity_698
      (leMaxLeftLeMaxRight (l := 7) hG la' (addMemLeMaxLeft (l := 6) hG liftInProof l1))) l1)
  have hPowEqPowBound_18 : G g ≤ G^[1] g := powBoundInProof_517 hG logLeNatAbs
  have elimCard_6 : k + 1 ≤ G^[1] g := addMemLeMaxLeft hG prodEqZero l1
  have hPowEqElimCard : G g * (k + 1) ≤ G^[2] g := leMaxLeftLeMaxRight hG hPowEqPowBound_18 elimCard_6
  have varLocalHeight : h ≤ G^[5] g := addMemLeMaxLeft hG (addMemLeMaxLeft (l := 2) hG (leMaxLeftLeMaxRight (l := 1) hG logLeNatAbs logLeNatAbs) logLeNatAbs) logLeMul
  have hPowEqLift : W + cs ≤ G^[6] g := addMemLeMaxLeft hG liftInProof lcs
  have hXIdentity_3 : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    addMemLeMaxLeft hG (addMemLeMaxLeft (l := 16) hG (addMemLeMaxLeft (l := 15) hG (addMemLeMaxLeft (l := 14) hG (addMemLeMaxLeft (l := 13) hG
      (addMemLeMaxLeft (l := 12) hG (addMemLeMaxLeft (l := 11) hG (addMemLeMaxLeft (l := 10) hG (addMemLeMaxLeft (l := 9) hG hPowIdentity_698 logLeMul)
        (leMaxLeftLeMaxRight (l := 3) hG lE hPowEqElimCard)) (leMaxLeftLeMaxRight (l := 6) hG l2Impl liftInProof)) lcs) prodEqZero) hPowEqElimCard)
      (leMaxLeftLeMaxRight (l := 7) hG lm hPowEqLift)) (factorialInProof_142 (l := 3) hG lm)) varLocalHeight
  have hAppIdentity_4 : k' ≤ G^[18] g :=
    addMemLeMaxLeft hG (powBoundInProof_517 (l := 13) hG (addMemLeMaxLeft (l := 12) hG hPowIdentity_329 hLiftIdentity_2)) hXIdentity_3
  have hAddBound_27 : card (ArithmeticCarrier_2 α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [ArithmeticCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have hPowBound_83 : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have hCardEqBy_110 : card (ArithmeticCarrier_2 α β μ) ≤ G^[7] g := by
    rw [hAddBound_27]
    exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 1) hG lα hCardIdentity_47) (addMemLeMaxLeft (l := 6) hG expLeNorm (addMemLeMaxLeft (l := 5) hG lm
      (leMaxLeftLeMaxRight (l := 4) hG lm (leMaxLeftLeMaxRight (l := 3) hG lm l2Impl))))
  have hCardEqBy_187 : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [hPowBound_83]
    exact addMemLeMaxLeft hG hCardIdentity_47 (addMemLeMaxLeft (l := 4) hG l1 (leMaxLeftLeMaxRight (l := 3) hG lm lm))
  have lamIdentity : N ≤ G^[19] g :=
    addMemLeMaxLeft hG (addMemLeMaxLeft (l := 10) hG (addMemLeMaxLeft (l := 9) hG (addMemLeMaxLeft (l := 8) hG hCardEqBy_110 hCardEqBy_187) ln) expLeNorm) hAppIdentity_4
  have hStepIdentity_6 : G N ≤ G^[20] g := powBoundInProof_517 hG lamIdentity
  have hPowEqPowBound_53 : G h ≤ G^[6] g := powBoundInProof_517 hG varLocalHeight
  have hL1Impl : 2 * g * (cs + 1) ≤ G' g := hL.le (leMaxLeftLeMaxRight (l := 5) hG (leMaxLeftLeMaxRight (l := 3) hG l2Impl logLeNatAbs) (addMemLeMaxLeft (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (leMaxLeftLeMaxRight (l := 21) hG hPowEqPowBound_53 hStepIdentity_6) (by norm_num)
  have hTransIdentity : 1 ≤ G h := (hG.addBound_4 h).trans' (by omega)
  have hCastNonnegIdentity_20 : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have hValuePos_38 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos hCastNonnegIdentity_20 (not_lt.1 hle)
    linarith
  have hPoly_2 : (1 : ℝ) ≤ G h := by exact_mod_cast hTransIdentity
  have hAddIdentity_82 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have kInProof : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos hValuePos_38 (by linarith))
  have algebraMapInProof_148 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have cardInProof_139 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      hAddIdentity_82.le
    rwa [one_div_mul_cancel hAddIdentity_82.ne'] at this
  have relsInProof : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have hLe_82 : ρ ≤ ρ' := by nlinarith
  have hOneBound_40 : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := hL1Impl
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have containsSpecialLinearLog : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have hMulZeroDistinct : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ hMulZeroDistinct, mul_min_of_nonneg _ _ hMulZeroDistinct]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ hAddIdentity_82, one_mul]
      exact_mod_cast hL1Impl
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left hWideArithmeticCarrier (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  have hJ0Impl : 0 ≤ J := by
    have h1 := ((bGt F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.logInProof)) kInProof.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, hcoImpl, logHeightLeFinrank⟩ := numberFieldDen bGt cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl hLamBound_4 (by exact_mod_cast hOneBound_40)
    containsSpecialLinearLog kInProof algebraMapInProof_148 cardInProof_139 relsInProof hLe_82 hr₀ F J γ' c z τ M hP hγ' hbig hkill
  exact ⟨H, hH, hhom, fun i => (hcoImpl i).trans (mul_le_mul_of_nonneg_right hr₀r hJ0Impl), logHeightLeFinrank⟩

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
