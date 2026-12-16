import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

namespace RenameIdRepNonzeroTheory

theorem isPoint_2 {F : Type} [Field F] (V : ProjVariety F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.IsPointInProof x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem renameEqG {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end RenameIdRepNonzeroTheory

open RenameIdRepNonzeroTheory in
theorem subsetFiniteEmpty_4 : HyperbolicFiniteCondition := by
  intro hAlgebraMapIdentity_8 hC hHG k _ _ _ N G hCoeffEqBy hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, htrImpl, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [renameEqG] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hGNotMemIdeal : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := hCoeffEqBy g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have intermediateFieldInProof_132 : NoEntireCurve {y : Space (V.M + 1) | V.IsPointInProof y} := by
    intro f hf hfVImpl
    refine hG f hf fun z => ⟨(hfVImpl z).1, fun g hg => ?_⟩
    have h := (hfVImpl z).2 _ (hGNotMemIdeal g hg)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨ringKrullDimInProof, m, ω, hω, hreg⟩ := hHG F V n hn htrImpl intermediateFieldInProof_132
  have hGT : IsGeneralType F V.functionFieldInProof n := ⟨ringKrullDimInProof, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, hIsHomogeneousIdentity, hRepNonzero_2, hRepNonzero_3⟩ := hAlgebraMapIdentity_8 F V n hn hGT F
  refine hRepNonzero_2 ((key G' e hIsHomogeneousIdentity).1 fun x hx => hRepNonzero_3 x.rep ?_)
  exact isPoint_2 V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end Arithmetic.Hyperbolic
