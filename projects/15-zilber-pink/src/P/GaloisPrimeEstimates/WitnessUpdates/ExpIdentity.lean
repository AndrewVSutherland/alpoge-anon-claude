module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem castIdentity_23 {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (MixedSampleSpace → expIdentity D a) = (MixedSampleSpace → expIdentity D b))
    (f : MixedSampleSpace → expIdentity D a) (o : MixedSampleSpace) : cast h f o = cast (congrArg (expIdentity D) hab) (f o) := by
  subst hab; rfl

def expIdentity_137 {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, expIdentity D (quantitativeInProof_12 S N N' α)) ≃ ((a : {α // α ∈ S}) → expIdentity D (N' a)) × ((a : {α // α ∉ S}) → expIdentity D (N a)) where
  toFun f := (fun a => cast (by simp [quantitativeInProof_12, a.2]) (f a), fun a => cast (by simp [quantitativeInProof_12, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [quantitativeInProof_12, h]) (p.1 ⟨α, h⟩) else cast (by simp [quantitativeInProof_12, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem expIdentityIdentity_10 (w : PairMemDomUpperData L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) :
    (fun o α => submoduleExpIdentity_14 w S Y Y' α o) =
      fun o => (expIdentity_137 S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [submoduleExpIdentity_14, h, dif_pos, expIdentity_137, Equiv.coe_fn_symm_mk]
    exact castIdentity_23 (by simp [quantitativeInProof_12, h]) _ _ _
  · simp only [submoduleExpIdentity_14, h, dif_neg, not_false_eq_true, expIdentity_137, Equiv.coe_fn_symm_mk]
    exact castIdentity_23 (by simp [quantitativeInProof_12, h]) _ _ _

theorem submoduleIndepExpIdentityGt_3 (w : PairMemDomUpperData L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : MixedSampleSpace → Θ)
    (h : IsUniformLocal (pairVariables (pairVariables (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    IsUniformLocal (pairVariables (fun o α => submoduleExpIdentity_14 w S Y Y' α o) V) := by
  have h' := ExportDependsOnTheory.submoduleIndep h ((expIdentity_137 S N N').symm.prodCongr (Equiv.refl Θ))
  rw [expIdentityIdentity_10 w S Y Y']
  exact h'

theorem submoduleIndepExpIdentityGt (w : PairMemDomUpperData L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α))
    (h : IsUniformLocal (pairVariables (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    IsUniformLocal (fun o α => submoduleExpIdentity_14 w S Y Y' α o) := by
  have h' := ExportDependsOnTheory.submoduleIndep h (expIdentity_137 S N N').symm
  rw [expIdentityIdentity_10 w S Y Y']
  exact h'

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
