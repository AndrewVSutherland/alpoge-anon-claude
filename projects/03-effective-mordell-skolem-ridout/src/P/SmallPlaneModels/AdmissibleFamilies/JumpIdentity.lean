module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.JumpIdentity2
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsNumberFieldSubmodule
public import P.SmallPlaneModels.AdmissibleFamilies.PolyRatio
public import P.SmallPlaneModels.AdmissibleFamilies.MemSmall

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {s : BasisBranchData} {d b : ℕ} {Ω : Type}

theorem SizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData.jumpIdentity (hG : ValuationCondition G) (hT : LogConditionLeafData) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : SizeLeSizeAdmissibleAdmissibleData s d Ω} (hV : V.SizePolyCentreClassesData b) :
    ∃ W : LamLogCardBoundAdmissibleData hT s d Ω, W.toSizeLeSizeAdmissibleAdmissibleData = V ∧ W.SizePolyCentreClassesData (jump^[6] G b) := by
  have hbbImpl : b ≤ jump^[5] G b := hG.xLeEffectiveForm_5 5 le_rfl
  have key : ∀ (k : ValuationSubringNeZeroUnitGermData s.σ.g) (o : Ω), ∃ (f : Fin (branchInProof s.σ.g k.1) → (V.X o).K)
      (lam : Fin (branchInProof s.σ.g k.1) → ℝ),
      SubmoduleInfinitePlaceLamNormLeData ((V.X o).bijectiveKer k.1) (((V.C o).matrixCard hT).iffLinearIndependentSubmodule ((V.X o).bijectiveKer k.1) k.1)
        (((V.C o).matrixCard hT).norm s.logInProof_14 k.1)
        ((jump^[5] G (jump^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ jump^[5] G (jump^[5] G b)) f lam ∧
      ∀ a, (V.X o).MemBijectiveKerSmallAevalAevalData (V.J o) (V.e o) (V.normLePow s.σ.chartSize) k.1 (jump^[5] G (jump^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (jump^[5] G (jump^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.jumpInProof_6 hG hs hd o).existsNumberFieldSubmodule hG (hs.mono hbbImpl) hT (hd.trans hbbImpl) (V.admissibleInProof o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : jump^[5] G (jump^[5] G b) ≤ jump^[6] G b := by
    have h1 := hG.xLeEffectiveForm_4 (i := 1) (k := 5) (l := 5) (b := b)
      (x := jump^[5] G ((jump^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.xLeEffectiveForm_3 (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize jump^[5] G (jump^[5] G b) = L at hf hL
  refine ⟨{ toSizeLeSizeAdmissibleAdmissibleData := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            logInProof := L
            cardBound := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => memSmall fun o => ((hf i.1 o).2 i.2).1
            lamStrictBound := fun o i => ((hf i.1 o).2 i.2).2.1
            logLeT := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.xLeEffectiveForm_5 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end Arithmetic.CurveReduction
