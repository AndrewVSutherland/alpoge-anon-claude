import P.PointedCurveHeights.CurvesDiscsAndForms.CellConditionSystemCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

open NumberField Module Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.GenusImpl
open Cone

theorem mulLeMulOfNonnegLeftCastNonneg (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : PointHeightAt g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : PointHeightAt g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (sumsImpl.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem sizeBound_2 {Q : System} {s s' : ℕ} (h : Q.CardNatAbsCondition s) (hs : s ≤ s') : Q.CardNatAbsCondition s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded s P → Bounded s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem addLeFactorial {H : ℕ → ℕ} (hH : ValuationCondition H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.powBoundInProof_7 s)
  have a : 4 * g ≤ H^[3] s := hH.mulLeMax four (hg.trans (hH.bLePow 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.add_memInProof a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.powLeExp (hH.derivIdealSheafIterate_pow_le b (by omega)), hH.factorialLeExp (hH.derivIdealSheafIterate_pow_le (x := 4 * g + 2) (by omega) c)⟩

theorem jumpInProof_15 (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (existsMvPolynomialAeval_3 : PrimeCharPCondition_20) (bGt : CellCondition System.ModelCondition)
    (formsImpl : CellCondition System.SubgroupCoreConditionCondition) (cellInProof_5 : CellSmallCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (height : SystemCondition G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : PointHeightAt g s (1 / (s + 1)) (jump (jump G) s) := by
  have hH := hG.jumpImpl
  have le : s ≤ jump G s := (hH.valuationStrictBound_2 s).le
  have h := cellInProof_5 g (jump G s) (1 / ((jump G s : ℕ) + 1)) (G (jump G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := existsMvPolynomialAeval_3 G (jump G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (sizeBound_2 size (hH.1 hg)) (bGt g S Q co cell pos hQ) (formsImpl g S Q co cell pos hQ)⟩
  refine mulLeMulOfNonnegLeftCastNonneg sumsImpl h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := addLeFactorial hH hg
  have one : jump G s ≤ (jump G)^[1] s := le_rfl
  have a : G (jump G s) ≤ (jump G)^[2] s := (hG.xLeJump _).trans (hH.powBoundInProof_4 one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (jump G)^[8] s :=
    hH.add_memInProof (hH.up c₁ (by norm_num)) (hH.add_memInProof c₂ c₂)
  have c := hH.add_memInProof (hH.up a (by norm_num : 2 ≤ 9)) (hH.mulLeMax (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.powLeJump (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem posExistsNatOneDivLt_2 (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (H s)) : ArithmeticCondition_68 := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, mulLeMulOfNonnegLeftCastNonneg sumsImpl (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end Arithmetic.MilnorWood.GenusImpl
