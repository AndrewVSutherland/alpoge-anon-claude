module
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {s : BasisBranchData} {b : ℕ}

theorem InfiniteGoodLinesPivotData.finrankLeNcard (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (Λ : Set (InfiniteGoodLinesPivotData s)) : Nat.card Λ ≤ jump G b := by
  have hs₀ : s.SizePolyCentreClassesData (G^[0] b) := hs
  have hD : Nat.card (Fin (branchInProof s.σ.g 4)) ≤ G^[6] b :=
    hG.cardLePow_4 (powBoundInProof_100 hG (i := 2) (hG.lamInProof_2 2 hs.model.genusImpl) (hG.subalgebraBound (i := 0) (by norm_num)))
  have hL : Nat.card s.ArithmeticCarrierCarrier ≤ G^[4] b := hs₀.cardLePow_15 hG
  have hE : Nat.card (BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2) ≤ G^[12] b := hs₀.powBoundInProof_443 hG
  have hN : Nat.card (Fin (s.logInProof_14 + 1)) ≤ G^[21] b := hG.cardLePow_4 (hG.succLeCastSucc (hs₀.logLePow_30 hG))
  have isWeightedHomogeneous_33 : Nat.card (Fin (branchInProof s.σ.g 4) → s.ArithmeticCarrierCarrier) ≤ G^[7] b :=
    hG.powBoundInProof_262 hD (hG.up hL (by norm_num))
  have hPowIdentity_781 : Nat.card (Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2) ≤ G^[13] b :=
    hG.powBoundInProof_262 (hG.up hD (by norm_num)) hE
  have hCard_3 : Nat.card (Fin (branchInProof s.σ.g 4) → Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2) ≤
      G^[14] b :=
    hG.powBoundInProof_262 (hG.up hD (by norm_num)) hPowIdentity_781
  have dualInProof_78 : Nat.card (Fin (branchInProof s.σ.g 4) → Fin (s.logInProof_14 + 1)) ≤ G^[22] b :=
    hG.powBoundInProof_262 (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.cardLePow_38
  have hFieldsIdentity := hG.cardBound_20 (hB (j := 26)) <| hG.cardBound_20 (hB (j := 25)) <|
    hG.cardBound_20 (hG.up (hG.cardLePow_43 hL) (j := 25) (by norm_num)) <|
    hG.cardBound_20 (hG.up isWeightedHomogeneous_33 (j := 24) (by norm_num)) <| hG.cardBound_20 (hG.up hPowIdentity_781 (j := 23) (by norm_num)) <|
    hG.cardBound_20 (hG.up hCard_3 (j := 22) (by norm_num)) dualInProof_78
  have hinj : Function.Injective
      (fun t : InfiniteGoodLinesPivotData s => (t.infinite, t.good, t.lines, t.line, t.eeInProof, t.contDiffEqFderiv, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact InfiniteGoodLinesPivotData.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.xLeEffectiveForm (n := 28) (by norm_num) (hG.cardLePow_19 (· ∈ Λ) (hG.cardLePow_27 hinj hFieldsIdentity))

theorem InfiniteGoodLinesPivotData.pivotJump (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (Λ : Set (InfiniteGoodLinesPivotData s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (branchInProof s.σ.g 4)) : (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot).SizePolyCentreClassesData (jump G b) := by
  have hs₀ : s.SizePolyCentreClassesData (G^[0] b) := hs
  exact ⟨hG.xLeEffectiveForm (n := 0) (by norm_num) hA, fun f l =>
    hG.xLeEffectiveForm (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.logLePow_30 hG))⟩

variable {R : ℕ}

theorem ArithmeticCarrierCarrier_2.cardLeJump (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (τ : ArithmeticCarrierCarrier_2 s R) : Nat.card τ.2.1 ≤ jump G b :=
  hG.xLeEffectiveForm (n := 1) (by norm_num)
    (hG.cardLePow_19 (· ∈ τ.2.1) (hG.cardBound_20 (i := 0) hs.model.valuationConditionIff hs.model.valuationConditionIff))

theorem ArithmeticCarrierCarrier_2.imageLeCard (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hR : R ≤ b) (τ : ArithmeticCarrierCarrier_2 s R) :
    Nat.card τ.2.2 ≤ jump G b := by
  have hs₀ : s.SizePolyCentreClassesData (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.cardLePow_4 hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.cardLePow_4 (hG.succLeCastSucc (i := 0) hR)
  have lamInProof_84 : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.powBoundInProof_262 (hG.up hr (by norm_num)) hR₁
  have hPowIdentity_942 : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.powBoundInProof_262 (hG.up hr (by norm_num)) lamInProof_84
  have hCardIdentity_161 : Nat.card (ArithmeticCarrier_11 s.β.r R) ≤ G^[6] b :=
    hG.cardBound_20 (hG.cardLePow_38 (i := 4)) <|
      hG.cardBound_20 (hG.cardLePow_43 (hs₀.cardLePow_35 hG)) (hG.cardBound_20 hPowIdentity_942 hPowIdentity_942)
  exact hG.xLeEffectiveForm (n := 6) (by norm_num) (hG.cardLePow_19 (· ∈ τ.2.2) hCardIdentity_161)

theorem ArithmeticCarrierCarrier_2.pivotJump (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hR : R ≤ b) (τ : ArithmeticCarrierCarrier_2 s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.ContinuousOnClosedBallCondition root) : (τ.cNePolynomial A root hτ).SizePolyCentreClassesData (jump G b) := by
  have hs₀ : s.SizePolyCentreClassesData (G^[0] b) := hs
  have onePointData : ∀ x : Fin (R + 1), (x : ℕ) ≤ jump G b := fun x =>
    hG.xLeEffectiveForm (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.xLeEffectiveForm (n := 0) (by norm_num) hA, hG.xLeEffectiveForm (n := 5) (by norm_num) (hs₀.powBoundInProof_485 hG),
    fun f k l => onePointData (f.1.2.2.1 k l), fun f k l => onePointData (f.1.2.2.2 k l)⟩

end Arithmetic.CurveReduction
