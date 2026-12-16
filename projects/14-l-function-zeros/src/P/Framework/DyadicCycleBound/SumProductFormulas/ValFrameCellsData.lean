module

public import P.Framework.DyadicCycleBound.SumProductFormulas.GoodEqInr
public import P.Framework.DyadicCycleBound.SumProductFormulas.FrameLeCoreCondition
public import P.Framework.DyadicCycleBound.SumProductFormulas.InrGt
public import P.Framework.DyadicCycleBound.SumProductFormulas.SubalgebraGt
public import P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
import P.Framework.DyadicCycleBound.SumProductFormulas.ValuationFilterCondition
import P.Framework.DyadicCycleBound.SumProductFormulas.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure ValFrameCellsData (𝓛 : MatrixSubmoduleSrcData) (V : Val) (frameInProof : Frame) (p : AddBoxData)
    (y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.epImpl
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : frameInProof.H 0 = h
  H1 : frameInProof.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : frameInProof.H (r - 1) = h
  Hw : ∀ j, frameInProof.H j < 2 ^ w
  ok : V.SubringLamCondition frameInProof.D 0 r
  b1Impl : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b
  b2Impl : 2 * frameInProof.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  powerSeries : 10 ^ 8 ≤ 𝓛.T
  traceEnd : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (actionInProof_13 + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x
  x2Impl : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.subalgebraValuationSubring
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.subalgebraValuationSubring) +
    10 ^ 4 * 2 ^ 𝓛.l * ((actionInProof_13 + 𝓛.l + 𝓛.H + 2) * card 𝓛.matrixSubmodule + (𝓛.l + 2) * card 𝓛.matrixSubmodule_4) ≤ modularFormEta
  w1Impl : (10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + frameInProof.D < 2 ^ w
  inlGt : 10 ^ 7 * (10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.valuationSubringInProof + 𝓛.T) ≤ y
  hPowLeMatrix : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrixInProof_10
  c1 : h / frameInProof.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.matrixSubmodule_4 * 2 ^ (𝓛.l + 1) + card 𝓛.matrixSubmodule * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  hCardBound_3 : card 𝓛.TwoNegCondition * (card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1) + toSubmoduleInProof_3) * 2 ^ 𝓛.T + m₃ ≤ m₁
  hAddLeC : (𝓛.H + 3) * (g + m₁) ≤ c
  hFrameBound_2 : (m + p.cm) * 2 ^ 𝓛.T + h / frameInProof.D + 1 ≤ m₃
  hFrameLeH : (𝓛.H + 4) * (g + m₃) + frameInProof.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.matrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ frameInProof.s
  mvPolynomialInProof_4 : 4 * r * (2 * (frameInProof.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.matrixSubmodule_4 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.matrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ frameInProof.Δ

section
open PrimeCharPCondition_11
variable {𝓛 : MatrixSubmoduleSrcData} {V : Val} {frameInProof : Frame} {p : AddBoxData}
  {y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta : ℕ}
  (n : ValFrameCellsData 𝓛 V frameInProof p y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta)
include n

private lemma ValFrameCellsData.valEqSubmodule (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 actionInProof_13)
    {submoduleInProof_39 : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3}
    (hB : ∀ j, ArgCondition (p.s + card 𝓛.subalgebraValuationSubring) p.α (submoduleInProof_39 j)) :
    ∃ U : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, @subalgebraInProof_7 Val.aevalEqZero_2 _ _ y U ∧ ∀ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∃ δ : matrixInProof_398 𝓛, ∀ xl ofRealMulVec,
      comapBoundZeroLeOneLe frameInProof.H 1 (rangeIdentity_5 h * U (valuationSubringInProof_27 δ xl ofRealMulVec)) = adjoinEqTop (xl = ofRealMulVec) / 2 +
        comapBoundZeroLeOneLe frameInProof.H r (rangeIdentity_5 h * PrImpl.natDegreeIdentity (uniformMordellCountSharpEqRoot δ) (fun j z a b => submoduleInProof_39 j (algebraicIndependentAlgebraic z a b)) xl ofRealMulVec) := by
  obtain ⟨Ψ, hΨ, hMeanEqIdentity⟩ := valEqFinsupp (H := frameInProof.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w1Impl (by have := n.b2Impl; omega)
    (valSubalgebraGt n.ok n.b1Impl n.b2Impl ((inrGt_6 (c := actionInProof_13) hψ hn n.cells n.powerSeries n.traceEnd n.x1 n.x2Impl submoduleInProof_39 hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, toFunFinsupp⟩ := integralBound_3 (h₀ := h₀) (y := y) hΨ n.hPowLeMatrix
    (by
      have := n.inlGt; have := n.powerSeries
      rw [show 10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun PrImpl => ?_⟩
  obtain ⟨δ, hδ⟩ := toFunFinsupp PrImpl
  refine ⟨δ, fun xl ofRealMulVec => ?_⟩
  have hs : rangeIdentity_5 h = normEqCastGt (Finsupp.single 0 (frameInProof.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, finsuppEqPow_4 (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [hMeanEqIdentity, valuationSubringIdentity_9, valuationSubringIdentity_9, if_pos rfl, if_neg one_ne_zero, submoduleIdentity_57, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = ofRealMulVec <;> simp [hx] <;> field_simp <;> ring

private lemma ValFrameCellsData.split {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} (hψ : 𝓛.InjectiveInlCondition) {U : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3}
    {PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x}
    (H : ∀ L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, (∀ z, CoeffSupportCondition 0 1 (L z)) → ∑ z, idealEqLog frameInProof.D (L z) ≤ 2 ^ c₁ →
      CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (∑ z, L z * U z))
        (comapBoundZeroLeOneLe frameInProof.H (1 + k₀) (∑ z, L z * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.cardBound_3 κ).val E (𝓛.submoduleInProof_127 z))))
    (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) :
    CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (rangeIdentity_5 h * U (valuationSubringInProof_27 δ xl ofRealMulVec))) (comapBoundZeroLeOneLe frameInProof.H (1 + k₀)
      (rangeIdentity_5 h * PrImpl.natDegreeIdentity (uniformMordellCountSharpEqRoot δ) (fun _ z a b => 𝓛.oneLeValuation (submoduleInProof_98 E) z * adjoinEqTop (a = b)) xl ofRealMulVec)) := by
  have hL := H (fun z => adjoinEqTop (z = valuationSubringInProof_27 δ xl ofRealMulVec) * rangeIdentity_5 h)
    (fun z => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (rangeIdentity_29 h))
    (by
      rw [Finset.sum_eq_single (valuationSubringInProof_27 δ xl ofRealMulVec) (fun z _ hz => by simp [valueEqZero_9 hz]) (by simp)]
      simpa using powBoundInProof_145 (rangeIdentityLePow frameInProof.valuePos_26 h) n.c1)
  simp only [mul_assoc, sumIdentity_4] at hL
  rw [goodEqInr PrImpl hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.submoduleInProof_127 (valuationSubringInProof_27 δ xl ofRealMulVec) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else ofRealMulVec := valuationSubringIdentity_9 δ xl ofRealMulVec s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open PrimeCharPCondition_11 in
theorem midCells {𝓛 : MatrixSubmoduleSrcData} {V : Val} {frameInProof : Frame} {p : AddBoxData}
    {y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta : ℕ}
    (n : ValFrameCellsData 𝓛 V frameInProof p y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta) {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3}
    (hψ : 𝓛.InjectiveInlCondition)
    (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 actionInProof_13) (hE : ∀ z, idealEqLog frameInProof.D (E z) ≤ 2 ^ toSubmoduleInProof_3 ∧ CoeffSupportCondition 0 (1 + k₀) (E z))
    (dualNumber_2 : ∀ f : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, @subalgebraInProof_7 Val.aevalEqZero_2 _ _ y f →
      ∃ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∀ L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, (∀ z, CoeffSupportCondition 0 1 (L z)) →
        ∑ z, idealEqLog frameInProof.D (L z) ≤ 2 ^ c₁ →
        CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (∑ z, L z * f z))
          (comapBoundZeroLeOneLe frameInProof.H (1 + k₀) (∑ z, L z * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.cardBound_3 κ).val E (𝓛.submoduleInProof_127 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      MidSubmonoidEndCondition frameInProof 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold MidSubmonoidEndCondition at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.hFrameBound_2; have := n.hCardBound_3; have := n.hFrameLeH; have := Nat.zero_le (h / frameInProof.D); have := n.hr
  have hordle := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.epImpl)
    (Nat.le_add_right _ _) (by have := hj j p.epImpl; omega)).mvPolynomialIdentity_6 𝓛.subalgebraValuationSubring n.faces
  choose submoduleInProof_39 hOneLePow hNatDegreeLeN_3 hbasisInr using hordle
  obtain ⟨U, hU, hUe⟩ := n.valEqSubmodule hψ hn hOneLePow
  obtain ⟨PrImpl, primeInProof_32⟩ := dualNumber_2 U hU
  obtain ⟨δ, hδ⟩ := hUe PrImpl
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have ltTransPolynomialIdentityLt : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.subalgebraInProof_8 ≤ 2 ^ g :=
    cardIdentity_55 ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.subringMvPolynomial ≤ 2 ^ g :=
    cardIdentity_56 ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F),
      idealEqLog frameInProof.D (mid j z * adjoinEqTop (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    mulLePow_22 (powBoundInProof_145 (hM j z).1 hk) (SignTypeExactsCondition.adjoinEqTop _)
  obtain ⟨A, hAr, hAb, hasCompactSupportInProof_5⟩ := rankLeCoreCondition (r := r)
    (fun xl ofRealMulVec => by have := n.split hψ primeInProof_32 δ xl ofRealMulVec; rwa [hδ, n.hr] at this)
    (frameGt_3 PrImpl (uniformMordellCountSharpEqRoot δ) h (r := r) (fun j => frameGtMul (hR j)) (by omega) (by omega)
      (fun j z a b => (submoduleInProof_273 (fun z => (hE z).2) z).mul (SignTypeExactsCondition.adjoinEqTop _).epImpl)
      (fun j z a b => (hM j z).2.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl)
      (fun j z a b => mulLePow_22 (powBoundInProof_145 (submoduleLeCard_2 (fun z => (hE z).1) z) (by omega))
        (SignTypeExactsCondition.adjoinEqTop _)) (nm _ (by omega)) (by omega) hg hS n.hAddLeC)
    (coreConditionFrame PrImpl (uniformMordellCountSharpEqRoot δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (SignTypeExactsCondition.adjoinEqTop _).epImpl)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (frameGt_3 PrImpl (uniformMordellCountSharpEqRoot δ) h (fun j => hbasisInr j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (SignTypeExactsCondition.adjoinEqTop _).epImpl)
      (fun j z a b => (hNatDegreeLeN_3 j _).2)
      (nm m₃ (by omega))
      (fun j z a b => powBoundInProof_145 (hNatDegreeLeN_3 j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine accAcc cardIdentity_56 A (hAr.trans ?_) hAb hasCompactSupportInProof_5 n.acc n.mvPolynomialInProof_4
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [cardIdentity_55]; push_cast; ring
end
end ArithmeticProofFramework.DyadicCycleBound
