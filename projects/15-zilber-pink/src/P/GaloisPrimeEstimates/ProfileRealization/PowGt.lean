module
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem PairMemDomUpperData.powGt_5 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G)
    {β : L ≃ₐ[ℚ] L} {q₁ : ℕ} [NeZero q₁] (elimSym_2 : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q₁)) {Z : MixedSampleSpace → expIdentity w.D q₁}
    (hZImpl : IsUniformLocal Z) {V₂ : MixedSampleSpace → 𝓞 L} (hV₂ : Loc V₂) {f g : Nat.Primes → ℝ → ℝ≥0}
    (unitInProof_5 : MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof (f P)))
    (hst : MeasurableConditionCardCondition ω S 1 (fun P => Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1)),
      w.SubmoduleCondition_2 P 1 (rankLeMinpoly S) (Sum.elim E E') (Sum.elim (fun _ => w.submoduleInProof_5 β Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (pairVariables (fun o (_ : Unit) => w.submoduleInProof_5 β Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.FamilyCondition ω S 1 (fun P => Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
      (Sum.elim (fun _ => w.submoduleInProof_5 β Z) (fun _ => V₂)) B e) :
    w.SrcCompatAevalIffTgtData ω S 1 (fun P (_ : Unit) => digitsInProof (f P)) β (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hCardEqCardLeUniv_2 : IsUniformLocal fun o (_ : Unit) => Z o := submoduleIndep hZImpl (Equiv.funUnique Unit (expIdentity w.D q₁)).symm
  have addBoundCls : w.lamInProof ω S 1 (fun P (_ : Unit) => digitsInProof (f P)) (fun _ => w.submoduleInProof_5 β Z) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.lamMatrix w hS hreg.2.1 unitInProof_5 elimSym_2 (X := fun _ => Z) hCardEqCardLeUniv_2
  have hLocIdentity_11 : Loc (w.submoduleInProof_5 β Z) := hZImpl.1.rootSharpMordellConjecture fun ω ω' e => by simp [PairMemDomUpperData.submoduleInProof_5, e]
  have htjImpl : w.lamInProof ω S 1 (fun P => Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
      (Sum.elim (fun _ => w.submoduleInProof_5 β Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact hLocIdentity_11
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by
    nlinarith [hreg.1.2.1, hreg.1.1, pow_pos (by linarith [hreg.1.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg htjImpl addBoundCls hind (by linarith) (by linarith)
  exact PairMemDomUpperData.hXConj unitInProof_5 hreg.2.1 (X := fun _ => Z) hCardEqCardLeUniv_2 h1

end ZeroFreeHalfPlane.Field.QuantitativeImpl
