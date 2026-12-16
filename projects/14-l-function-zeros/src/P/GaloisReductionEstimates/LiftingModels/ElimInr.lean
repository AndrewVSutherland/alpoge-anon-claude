module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqSumEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace CastApplyProdAssocSymmApplyTheory

theorem eqOfHeq {m n : ℕ} (hmn : m = n) {F : MixedSampleSpace → expIdentity D m} {G : MixedSampleSpace → expIdentity D n} (h : HEq F G) (o : MixedSampleSpace) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem eqOfHeqEq_2 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : expIdentity D m}
    {y : expIdentity D n} (h : HEq x y) : lieLeNorm b x = lieLeNorm b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end CastApplyProdAssocSymmApplyTheory

def submoduleExpIdentity_23 {N : κ → ℕ} (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ) {M : ℕ} (X : MixedSampleSpace → expIdentity D M) :
    ∀ α, MixedSampleSpace → expIdentity D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (Ls α)

def elimInr_4 {N : κ → ℕ} (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ) : MixedSampleSpace → ∀ α : {α // α ≠ α₀}, expIdentity D (N α) :=
  fun o α => Ls α o

theorem neZeroUpdate (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem difNegCastHeq {N : κ → ℕ} (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ) {M : ℕ} (X : MixedSampleSpace → expIdentity D M) {α : κ}
    (h : α ≠ α₀) : HEq (submoduleExpIdentity_23 Ls α₀ X α) (Ls α) := by
  simp only [submoduleExpIdentity_23, dif_neg h]
  exact cast_heq _ _

theorem difPosCastHeq {N : κ → ℕ} (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ) {M : ℕ} (X : MixedSampleSpace → expIdentity D M) :
    HEq (submoduleExpIdentity_23 Ls α₀ X α₀) X := by
  simp only [submoduleExpIdentity_23, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem updateSelfGt {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α))
    (α₀ : κ) {M : ℕ} (X : MixedSampleSpace → expIdentity D M) :
    (fun o => lieLeNorm b (submoduleExpIdentity_23 Ls α₀ X α₀ o)) = fun o => lieLeNorm b (X o) := by
  funext o
  exact CastApplyProdAssocSymmApplyTheory.eqOfHeqEq_2 b (Function.update_self α₀ M N)
    (CastApplyProdAssocSymmApplyTheory.eqOfHeq (Function.update_self α₀ M N) (difPosCastHeq Ls α₀ X) o)

theorem zModGt_3 {N : κ → ℕ} [∀ α, NeZero (N α)] {Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)} (α₀ : κ)
    (h : IsUniformLocal fun o α => Ls α o) : IsUniformLocal (pairVariables (Ls α₀) (elimInr_4 Ls α₀)) :=
  ExportDependsOnTheory.submoduleIndep h (Equiv.piSplitAt α₀ fun α => expIdentity D (N α))

theorem haveIInProof_7 {N : κ → ℕ} [∀ α, NeZero (N α)] (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : MixedSampleSpace → expIdentity D M} {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables (pairVariables X Z) (elimInr_4 Ls α₀))) :
    haveI := neZeroUpdate N α₀ M
    IsUniformLocal fun o => ((fun α => submoduleExpIdentity_23 Ls α₀ X α o), Z o) := by
  haveI := neZeroUpdate N α₀ M
  have hM : expIdentity D M = expIdentity D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, expIdentity D (N α) = expIdentity D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (expIdentity D M × Γ) × (∀ α : {α // α ≠ α₀}, expIdentity D (N α)) ≃
      (∀ α, expIdentity D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => expIdentity D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := ExportDependsOnTheory.submoduleIndep h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (CastApplyProdAssocSymmApplyTheory.eqOfHeq (Function.update_self α M N) (difPosCastHeq Ls α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (CastApplyProdAssocSymmApplyTheory.eqOfHeq (Function.update_of_ne hα M N) (difNegCastHeq Ls α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem haveIInProof_8 {N : κ → ℕ} [∀ α, NeZero (N α)] (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : MixedSampleSpace → expIdentity D M} (h : IsUniformLocal (pairVariables X (elimInr_4 Ls α₀))) :
    haveI := neZeroUpdate N α₀ M
    IsUniformLocal fun o α => submoduleExpIdentity_23 Ls α₀ X α o := by
  haveI := neZeroUpdate N α₀ M
  have hZImpl : IsUniformLocal (pairVariables (pairVariables X fun _ => ()) (elimInr_4 Ls α₀)) := by
    have := ExportDependsOnTheory.submoduleIndep h
      ((Equiv.prodCongr (Equiv.prodPUnit (expIdentity D M)).symm (Equiv.refl _)))
    exact this
  have := ExportDependsOnTheory.submoduleIndep (haveIInProof_7 Ls α₀ (Z := fun _ => ()) hZImpl)
    (Equiv.prodPUnit (∀ α, expIdentity D (Function.update N α₀ M α)))
  exact this

theorem updateGt_2 {N : κ → ℕ} [∀ α, NeZero (N α)] (Ls : ∀ α, MixedSampleSpace → expIdentity D (N α)) (α₀ : κ)
    {X : MixedSampleSpace → expIdentity D (N α₀)} (h : IsUniformLocal (pairVariables X (elimInr_4 Ls α₀))) :
    IsUniformLocal fun o α => Function.update Ls α₀ X α o := by
  have h' := ExportDependsOnTheory.submoduleIndep h (Equiv.piSplitAt α₀ fun α => expIdentity D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, elimInr_4, Function.update_of_ne hα]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqSumEmptyTheory
