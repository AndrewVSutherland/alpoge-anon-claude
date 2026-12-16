module

public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.Length

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L}

theorem closedNIdentityMem : (L2Point.o : (h.detEqFromCols p).T.toLatticeSystem.X) ∈ integralIdentity_15 (h.detEqFromCols p) := by
  refine ⟨(h.detEqFromCols p).surjectiveIffValuation.integralIdentityEqZero, (L2Point.o : (h.detEqFromCols p).T.toLatticeSystem.X).pt.2, 0, ?_⟩
  have e : (L2Point.o : (h.detEqFromCols p).T.toLatticeSystem.X).pt.1 = (h.detEqFromCols p).T.o := by
    show (h.detEqFromCols p).T.toLatticeSystem.o.pow Unit = (h.detEqFromCols p).T.o
    exact ClosedSubmoduleSystem.nIdentity _
  have hm : (h.detEqFromCols p).T.o ∈ (h.detEqFromCols p).T.L Unit := e ▸ (L2Point.o : (h.detEqFromCols p).T.toLatticeSystem.X).pt.2
  have hz := ClosedSubmoduleSystem.sIdentity ((h.detEqFromCols p).T.L_le_C _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem MvPolynomialSmallAevalIsLeftData.mulIdentity_555 {IntegralIdentityLogCondition : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (hAdm : ∀ z ∈ IntegralIdentityLogCondition, CardFilterCondition z ∧ StepConditionCondition z ∧ radius z ≤ r' ∧ ∃ I : Finset MixedAlphabetIndex, AtTopHQCondition I ∧ RenamingDisjointCondition I z)
    {k : ℕ} {Λ : (h.detEqFromCols p).T.toLatticeSystem.X}
    (hΛ : Λ ∈ (PairCondition.subInProof_54 (h.detEqFromCols p)).relationGt IntegralIdentityLogCondition L2Point.o k) :
    ∃ s : MvPolynomialSmallAevalIsLeftData h p, s.mvPolynomialEqAeval = Λ ∧ s.logDetEqMax.length ≤ k ∧ s.lengthInProof ≤ k * r' ∧ ∀ z ∈ s.logDetEqMax, z ∈ IntegralIdentityLogCondition := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = L2Point.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [MvPolynomialSmallAevalIsLeftData.lengthInProof], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, hfarImpl⟩ := hAdm z hz
      refine ⟨⟨s.logDetEqMax ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.comapSubmodule_5 w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.signIdentity w hw
        · rw [List.mem_singleton.1 hw]
          exact hfarImpl
      · show (s.logDetEqMax ++ [z]).foldl (mvPolynomialEqLam (h.detEqFromCols p)) L2Point.o = mvPolynomialEqLam (h.detEqFromCols p) (s.logDetEqMax.foldl (mvPolynomialEqLam (h.detEqFromCols p)) L2Point.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.logDetEqMax ++ [z]).map radius).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h3Impl : (s.logDetEqMax.map radius).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end ArtinLSeries.PlaceApproximation
