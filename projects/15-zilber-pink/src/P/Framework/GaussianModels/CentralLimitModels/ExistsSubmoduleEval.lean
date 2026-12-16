module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace submoduleInProof_72
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqInf {J : Type} (s : Finset J) (w : J → submoduleInProof_72 R A ι) :
    ∃ w' : submoduleInProof_72 R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [submoduleInProof_72.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, hvImpl⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [submoduleInProof_72.eval, hvImpl]⟩

theorem subEqSubmoduleSystem_2 (w : submoduleInProof_72 R A ι) (κ : Type) [Fintype κ] : ∃ w' : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = SubmoduleSystem.Sub.pi fun _ : κ => w.eval U := by
  obtain ⟨v, hvImpl⟩ :=
    subEqInf Finset.univ fun j : κ => submoduleInProof_72.comap (selImpl R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [hvImpl, SubmoduleSystem.Sub.subEqUniv]; rfl⟩

theorem subEqEval (w : submoduleInProof_72 R A ι) (w' : submoduleInProof_72 R A κ) : ∃ v : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).rectProd (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := subEqSubmoduleSystem_2.{u} w κ
  obtain ⟨v₂, h₂⟩ := subEqSubmoduleSystem_2.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [submoduleInProof_72.eval, SubmoduleSystem.Sub.rectProd]
      rw [h₁, h₂]⟩
end submoduleInProof_72

variable {N : Type} [CoordinateAlphabet N] {K : Type} [Field K] {Q : PartitionPath N → Prop}

theorem existsSubmoduleEval {M : FiniteMassSubmoduleSystem.{u} K} {F : PartitionPath N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F A) ι S) : ∃ w : submoduleInProof_72 K ({x // Q x} × ℝ) ι, w.eval (subInProof_62 Q F) = S ∧
      ∀ (M' : FiniteMassSubmoduleSystem.{u} K) (F' : PartitionPath N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.IsFiltrationOn A → (F' x).step a ∈ 𝒰) → SubmoduleSystem.GeneratedBy 𝒰 ι (w.eval (subInProof_62 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end ArithmeticProofFramework
