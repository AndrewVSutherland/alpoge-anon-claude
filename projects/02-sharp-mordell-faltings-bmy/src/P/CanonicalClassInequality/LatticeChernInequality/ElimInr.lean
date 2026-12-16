import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.Count

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace elimInr_19

theorem addBound_34 {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (p : Submodule K W → W → Prop) (hp : ∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) :
    ∀ k, k ≤ finrank K W → ∃ f : Fin k → W, LinearIndependent K f ∧
      ∀ i, p (.span K (f '' {j | j < i})) (f i) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨f, hf, hfp⟩ := ih (Nat.le_of_succ_le hk)
    have hNeInProof : Submodule.span K (Set.range f) ≠ ⊤ := by
      intro h
      have h2 := finrank_span_eq_card hf
      rw [h, finrank_top, Fintype.card_fin] at h2
      omega
    obtain ⟨w, hw, hAevalEqPow⟩ := hp _ hNeInProof
    refine ⟨Fin.snoc f w, linearIndependent_finSnoc.2 ⟨hf, hw⟩, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hs : (Fin.snoc f w : Fin (k + 1) → W) '' {j | j < Fin.last k} = Set.range f := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt hj)
          exact ⟨j', by simp⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp⟩
      rw [hs]
      simpa using hAevalEqPow
    · have hs : (Fin.snoc f w : Fin (k + 1) → W) '' {j | j < i.castSucc} = f '' {j | j < i} := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hjl : j ≠ Fin.last k := ne_of_lt (lt_trans hj (Fin.castSucc_lt_last i))
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hjl
          exact ⟨j', Fin.castSucc_lt_castSucc_iff.1 hj, by simp⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simp⟩
      rw [hs]
      simpa using hfp i

end elimInr_19

theorem elimInr_19 : MatrixBaseCondition := by
  intro K W _ _ _ _ p hp ρ hρ
  obtain ⟨f, hf, hfp⟩ := elimInr_19.addBound_34 p hp ρ hρ.ge
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' f hf (by simpa using hρ.symm), fun i => ?_⟩
  simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hfp i

end Arithmetic.Parshin.LatticeChernInequality
