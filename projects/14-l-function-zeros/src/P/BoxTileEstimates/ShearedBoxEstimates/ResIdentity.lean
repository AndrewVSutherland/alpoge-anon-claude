module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem resIdentity_33 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : MixedSampleSpace → Box N)
    (hZImpl : IsUniformLocal Z) :
    w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) =
      w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z) := by
  classical
  have hnuImpl : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.LimitsPullbackCondition (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have hIsUnitEqMapNonunit : ∀ j : rInProof_4, ¬ e.LimitsPullbackCondition (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have hElimInrEqBy : ∀ x : Pl ⊕ rInProof_4, ¬ e.LimitsPullbackCondition (elimInr_18 e x) := by
    rintro (π | j)
    · exact hnuImpl π 1 (by decide)
    · exact hIsUnitEqMapNonunit j
  have hY : IsUniformLocal ((e.mvPolynomialDvdAeval v) ∘ Z) := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp hZImpl (e.submoduleCondition_3 v)
  have hT := ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := fun α o => (e.mvPolynomialDvdAeval v) (Z o) α)).1 hY).2
  have hT0Impl := ZeroFreeHalfPlane.indepGt_8 hT
    (A := fun α o => if e.LimitsPullbackCondition α then (0 : ZMod (N α)) else (e.mvPolynomialDvdAeval v) (Z o) α)
    (B := fun α o => if e.LimitsPullbackCondition α then (e.mvPolynomialDvdAeval v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.LimitsPullbackCondition α
      · simp only [hα, if_true]
        exact ZeroFreeHalfPlane.indepGt 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (ZeroFreeHalfPlane.indepGt 0 (hT.1 α)).symm)
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep (submoduleZMod_34 e Z) (submoduleZMod_36 e v Z) := by
    refine hT0Impl.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (elimInr_18 e x)
      simp only [hElimInrEqBy x, if_false] at hx
      show Z o (elimInr_18 e x) = Z o' (elimInr_18 e x)
      rw [← e.boxSurjectiveEq v (Z o) _ (hElimInrEqBy x), ← e.boxSurjectiveEq v (Z o') _ (hElimInrEqBy x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.LimitsPullbackCondition (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have pairInProof_27 : ArithmeticProofFramework.ResidueGeometry.IsDeterminedBy (ArithmeticProofFramework.ResidueGeometry.pairVariables (submoduleZMod_34 e Z) (submoduleZMod_36 e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show submoduleZMod_34 e Z o = submoduleZMod_34 e Z o' by unfold submoduleZMod_34; rw [h])
      (show submoduleZMod_36 e v Z o = submoduleZMod_36 e v Z o' by unfold submoduleZMod_36; rw [h])
  have hByIdentity_189 : ArithmeticProofFramework.ResidueGeometry.IsDeterminedBy Z (ArithmeticProofFramework.ResidueGeometry.pairVariables (submoduleZMod_34 e Z) (submoduleZMod_36 e v Z)) := by
    intro o o' h
    have h1 : submoduleZMod_34 e Z o = submoduleZMod_34 e Z o' := congrArg Prod.fst h
    have h2 : submoduleZMod_36 e v Z o = submoduleZMod_36 e v Z o' := congrArg Prod.snd h
    apply (e.mvPolynomialDvdAeval v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.boxSurjectiveEq v (Z o) _ (hnuImpl π i hi), e.boxSurjectiveEq v (Z o') _ (hnuImpl π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.boxSurjectiveEq v (Z o) _ (hIsUnitEqMapNonunit j), e.boxSurjectiveEq v (Z o') _ (hIsUnitEqMapNonunit j)]
      exact congrFun h1 (Sum.inr j)
  rw [ArithmeticProofFramework.ResidueGeometry.resIdentity_4 P overIndep_2.1, ArithmeticProofFramework.ResidueGeometry.resIdentity_4 P overIndep_2.2.1, ArithmeticProofFramework.ResidueGeometry.resIdentity_4 P hZImpl.1,
    ← (ArithmeticProofFramework.ResidueGeometry.entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.res P) overIndep_2).1]
  exact ArithmeticProofFramework.ResidueGeometry.leAntisymmSetoidBoundEq pairInProof_27 hByIdentity_189

end ArtinLSeries.BoxTileEstimates
