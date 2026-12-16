module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint
public import P.ResidueConePoints.ProjectiveLinePoints.ImageUniv2
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
import P.GaloisReductionEstimates.PrimeDigitCones.DivLeDivIffLe
import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace inrIdentity_77

theorem addBound_184 {A B C : MixedSampleSpace → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : eventProbability B ≤ a)
    (hC : eventProbability C ≤ c) : eventProbability A ≤ a + c :=
  (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe h).trans ((ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory.addBound_33 B C).trans (add_le_add hB hC))

theorem matrixEqNatAbs_2 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, matrixInProof_31 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩
  · exact ⟨-c, by simp [matrixInProof_31], by simp⟩
  · exact ⟨0, by simp [matrixInProof_31], by omega⟩
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩

theorem numberFieldEqNatAbs_4 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def matrixCast (w : PairMemDomUpperData L) {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.RangeStepCondition (D.z v)) (hk : 1 ≤ k) :
    w.SupportMonomialDataMatrixExtData k where
  toData := D
  existsIsUnitFactorial v := matrixInProof_31 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [matrixInProof_31, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := matrixEqNatAbs_2 (L := L) (cN v) i l
    rw [hx, numberFieldEqNatAbs_4]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem coreIdentity_5 (w : PairMemDomUpperData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    radius (fibZMod (P : ℕ) C Z r) = radius (frobeniusLimit (P : ℕ) (C.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)))
      (fun s => (w.core P).evalEqZero_2 (Z (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))) (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) r)) := by
  rw [← ((w.core P).isometryDistEqEq_2 (fibZMod (P : ℕ) C Z r) 0).2]
  unfold fibZMod Core.evalEqZero_2
  rw [appRangeCondition]

open Classical in
theorem inrIdentity_10 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {lab : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ imageUniv A₀ j lab) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ lab) := by
  unfold imageUniv at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem labNotMem {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (lab : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), lab) ∉ imageUniv A₀ j lab := fun h => by
  rcases inrIdentity_10 h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem inrNotMemLab {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (hMvPolynomialLeMax : .inr j ∉ A₀) (lab : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) ∉ imageUniv A₀ j lab := fun h => by
  rcases inrIdentity_10 h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact hMvPolynomialLeMax (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end inrIdentity_77

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
