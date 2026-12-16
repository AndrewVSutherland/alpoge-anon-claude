module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.ResidueVariableParts.ExpIdentityTopBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.NcardUnivNcardImageLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem locIdentity_8 (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : mixedRenamingGroup, moveVar g (X x) = w.submoduleSubfieldZMod 1 (X x) (fun o => (u : 𝓞 L) * w.submoduleInProof_5 1 (X y) o) ∧
      moveVar g⁻¹ (X x) = w.submoduleSubfieldZMod 1 (X x) (fun o => (-u : 𝓞 L) * w.submoduleInProof_5 1 (X y) o) ∧
      ∀ γ, γ ≠ x → moveVar g (X γ) = X γ ∧ moveVar g⁻¹ (X γ) = X γ := by
  let Z : MixedSampleSpace → (∀ γ : {γ // γ ≠ x}, expIdentity w.D (AlgebraicNumbersImpl γ)) := fun o γ => X γ o
  have hsplit : IsUniformLocal (pairVariables (X x) Z) := submoduleIndep hX (Equiv.piSplitAt x fun γ => expIdentity w.D (AlgebraicNumbersImpl γ))
  obtain ⟨hXIdentity_6, -, hind⟩ := indepIff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, expIdentity w.D (AlgebraicNumbersImpl γ)) → expIdentity w.D (AlgebraicNumbersImpl x) ≃ expIdentity w.D (AlgebraicNumbersImpl x) := fun z =>
    Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl x) ((u : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := locIdentity_5 hXIdentity_6 hind e
  have hinv : ∀ o, (g⁻¹ : mixedRenamingGroup).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl x) ((u : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [moveVar, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [moveVar, Function.comp, Z] using this
    show X x ((g⁻¹ : mixedRenamingGroup).1.symm o) = X x o + expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl x) ((-u : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← expIdentityIdentity_2, ← expIdentityIdentity_2, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : mixedRenamingGroup).1.symm o) = X γ o
    rw [hinv]
    simpa [moveVar, Function.comp, Z] using this.symm

theorem existsSmulInvSmulCastNeZero {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
    (X X' : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : ∀ γ, IsUniformLocal (X γ)) (g : mixedRenamingGroup) (hg : ∀ γ, moveVar g (X γ) = X' γ) :
    g • Λ.mvPolynomialEqAeval X = Λ.mvPolynomialEqAeval X' := by
  show g • boxSum Finset.univ (fun γ => Λ.part γ (X γ)) = boxSum Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [spanIdentity_2]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem elimEqLoc (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ : Type} [Fintype κ] {naturalInProof_86 : κ → ℕ} [∀ α, NeZero (naturalInProof_86 α)]
    (elimInProof_4 : ∀ α, MixedSampleSpace → expIdentity w.D (naturalInProof_86 α)) (hXs : ∀ α, IsUniformLocal (elimInProof_4 α)) (t : κ → ℝ≥0) (g : mixedRenamingGroup) :
    g • normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (elimInProof_4 α)) t = normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (moveVar g (elimInProof_4 α))) t := by
  unfold normLeBoundedContinuousFunction
  rw [spanIdentity_2]
  congr 1
  funext α
  have hloc : Loc (submoduleInProof_48 p (elimInProof_4 α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) z)) (hI h)⟩
  rw [smul_comm, locIdentity g hloc]
  rfl

theorem addLeCard_4 (w : PairMemDomUpperData L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : MixedSampleSpace → expIdentity w.D q}
    {Y : MixedSampleSpace → expIdentity w.D q'} (hXY : IsUniformLocal (pairVariables X Y)) (u : ℤ) :
    eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 X (fun o => (u : 𝓞 L) * w.submoduleInProof_5 1 Y o)) o ≠ w.submoduleInProof_5 1 X o + (u : 𝓞 L) * w.submoduleInProof_5 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : IsUniformLocal X := (indepIff.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (Y o)) :=
    (indepIff.1 hXY).2.2.mono (submoduleInjectiveSubmodule X) (fun a b h => by simp only [h])
  have hB : ∀ o, univSup_2 (w.linearIndependentMemSubmodule 1) ((u : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, reprIdentity, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (addLeCard_2 (w.linearIndependentMemSubmodule 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem rangeLeCard_3 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) (f : MixedSampleSpace → AlgebraicClosureZMod p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ quantitativeInProof p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → AlgebraicClosureZMod p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (AlgebraicClosureZMod p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = quantitativeInProof p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.NcardUnivNcardImageLeTheory
