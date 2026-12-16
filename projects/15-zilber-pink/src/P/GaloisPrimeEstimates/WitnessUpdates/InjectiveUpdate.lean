module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.MatrixIdentityPowLeftInjEq
public import P.GaloisPrimeEstimates.WitnessUpdates.PosGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.LoUpdateEqSelfTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
  ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem locEqUpdate_2 (v : Bd.C) : ∃ g : mixedRenamingGroup, ∀ γ, moveVar g (X γ) = Function.update X x (Bd.D.submoduleZMod_4 v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := Bd.hD
  obtain ⟨g, hg1, hg2⟩ := PiSplitAtPowLeftInjTheory.locIdentity_8 w X I.valuationIdentity_2 I.hxy (Bd.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, NeZeroAlgebraicNumbersCurData.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem submoduleZMod_18 (v : Bd.C) : IsUniformLocal (Bd.D.submoduleZMod_4 v) := by
  obtain ⟨g, hg⟩ := locEqUpdate_2 Bd v
  have h := IsUniformLocal.locInProof (PiSplitAtPowLeftInjTheory.artinLSeriesLocalResolutionData_4 w X I.valuationIdentity_2 x) g
  rwa [hg, Function.update_self] at h

theorem locSubmoduleZMod (v : Bd.C) : Loc (w.submoduleInProof_5 1 (Bd.D.submoduleZMod_4 v)) := (submoduleZMod_18 Bd v).1.comp (lieLeNorm (w.linearIndependentMemSubmodule 1))

theorem singleIdentity_51 (v : Bd.C) : ∃ g : mixedRenamingGroup, Bd.singleInProof v = g • Λ.mvPolynomialEqAeval X ∧ Bd.unitsEqMul_2 v = g • Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X := by
  obtain ⟨g, hg⟩ := locEqUpdate_2 Bd v
  exact ⟨g, (NcardUnivNcardImageLeTheory.existsSmulInvSmulCastNeZero Λ X _ (PiSplitAtPowLeftInjTheory.artinLSeriesLocalResolutionData_4 w X I.valuationIdentity_2) g hg).symm,
    (NcardUnivNcardImageLeTheory.existsSmulInvSmulCastNeZero Bd.famAlgebraicNumbers_2 X _ (PiSplitAtPowLeftInjTheory.artinLSeriesLocalResolutionData_4 w X I.valuationIdentity_2) g hg).symm⟩

theorem submoduleZModIdentity_25 : Bd.D.submoduleZMod_4 Bd.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := Bd.hD
  funext o
  simp [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, Bd.D.hValueEqZero, hXD, expIdentity_3, ZeroFreeHalfPlane.Field.expIdentityEqZero]

theorem singleIdentity_47 : Bd.singleInProof Bd.D.c₀ = Λ.mvPolynomialEqAeval X := by
  unfold ValuationSubringAlgebraicNumbersNe_2.singleInProof
  rw [submoduleZModIdentity_25, Function.update_eq_self]

theorem unfoldUpdateEqSelfEq : Bd.unitsEqMul_2 Bd.D.c₀ = Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X := by
  unfold ValuationSubringAlgebraicNumbersNe_2.unitsEqMul_2
  rw [submoduleZModIdentity_25, Function.update_eq_self]

theorem injectiveUpdate (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.LoUpdateEqSelfTheory
