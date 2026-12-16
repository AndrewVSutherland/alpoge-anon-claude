module

public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix

@[expose] public section

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem addBound_273 {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → MixedSampleSpace → D → ZMod q} {T : MixedSampleSpace → Θ}
    (hU : IsUniformLocal (pairVariables (fun o x => X x o) T)) :
    ∃ (F₀ : ι → MixedSampleSpace → D → ZMod m) (Q : ι → MixedSampleSpace → D → Fin (q / m)),
      IsUniformLocal (pairVariables (pairVariables (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, eventProbability (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, hNormLeT⟩ := indepIff.1 hU
  have hX' : IsUniformLocal fun o (α : ι × D) => X α.1 o α.2 :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.curry ι D (ZMod q)).symm
  have hIndepIdentity_9 : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    hNormLeT.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (ExportDependsOnTheory.submoduleInjectiveSubmodule T)
  obtain ⟨E, polynomialNode, hGt_9, hind, hb⟩ := ZeroFreeHalfPlane.expIdentityLePow (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 hIndepIdentity_9 (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hAevalEqDerivation : IsUniformLocal (pairVariables (fun o x j => E (x, j) o) fun o x j => polynomialNode (x, j) o) :=
    ExportDependsOnTheory.submoduleIndep hGt_9 e
  have hIndepEqBy_7 : Indep (pairVariables (fun o x j => E (x, j) o) fun o x j => polynomialNode (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (ExportDependsOnTheory.submoduleInjectiveSubmodule T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => polynomialNode α o) = fun α => polynomialNode α o' := congrArg (fun p => p.2.2) h
    simp only [pairVariables, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => polynomialNode (x, j) o, indepIff.2 ⟨hAevalEqDerivation, hT, hIndepEqBy_7⟩, fun x j => ?_⟩
  exact hb (x, j)

end ArtinLSeries.GaloisConjugateShifts
