module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem actInProof_18 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ finiteIndexInProof : FamImpl w Γ} {y y' : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = finiteIndexInProof.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act finiteIndexInProof y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X modInProof

private theorem injectiveGtZMod_6 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zMod_2 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zMod_2] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem bijectiveGtZMod_5 (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (zMod_2 p.1 d.1, zMod_2 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (injectiveGtZMod_6 d.1 h.1) (injectiveGtZMod_6 d.2 h.2)

private theorem zModGt_77 (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zMod_2 p.1 d.1, zMod_2 p.2 d.2))
      (distDistBound 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => zMod_37 i a.2) (aevalIff : FamImpl w _))
      (distDistBound 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_37 i d.2) (aevalIff : FamImpl w _)) 0 :=
  actAevalIff bijectiveGtZMod_5 1 _ _ (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_6 e)
    (fun _ _ => rfl)

private theorem zModGt_111 (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zMod_2 p.1 d.1, zMod_2 p.2 d.2))
      (distDistBound ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (aevalIff : FamImpl w _))
      (distDistBound ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (aevalIff : FamImpl w _)) 0 :=
  actAevalIff bijectiveGtZMod_5 ρ₀ _ _ (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_6 e)
    (fun _ _ => rfl)

private theorem zModIdentity_242 (L : List ℕ) :
    ∃ (ξ : FamImpl w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : FamImpl w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zMod_2 p.1 d.1, zMod_2 p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨aevalIff, aevalIff, fun _ => rfl, fun _ => rfl, bijectiveGtZMod_5, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (distDistBound 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => zMod_37 i a.2) aevalIff) ξ,
      add (distDistBound 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_37 i d.2) aevalIff) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, xIdentity, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, xIdentity, one_smul]
      rfl
    · have h := eNNRealBound (zModGt_77 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem zModGt_65 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zMod_2 p.1 d.1, zMod_2 p.2 d.2))
      (famZMod_10 (q' := Q') v ρ₀ (aevalIff : FamImpl w (∀ α, ZMod (Q α))))
      (famZMod_10 (q' := q') v ρ₀ (aevalIff : FamImpl w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := zModIdentity_242 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := eNNRealBound hle (zModGt_111 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine actInProof_18 h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, xIdentity, xIdentity]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, xIdentity, xIdentity]
    rfl

end ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3
