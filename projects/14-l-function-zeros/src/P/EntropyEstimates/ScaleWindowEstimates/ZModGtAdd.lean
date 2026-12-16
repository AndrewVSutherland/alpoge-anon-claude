module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.NegMulLogZeroValCastLETheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem unfoldSimpRwGt {Γ β : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) (f : Γ → β) :
    H (fun o => f (X o)) = ArithmeticProofFramework.ContinuousDifferentiableCondition.H f := by
  classical
  unfold ArithmeticProofFramework.ResidueGeometry.H ArithmeticProofFramework.ContinuousDifferentiableCondition.H
  have hp : ∀ c, (ArithmeticProofFramework.ResidueGeometry.eventProbability fun o => f (X o) = c) = ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly fun g => f g = c :=
    fun c => ExportDependsOnTheory.filterIdentityUnivGt hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun g : Γ => f g = c) = 0 := by
    unfold ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def zModMatrix_7 {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ CoeffEvalCondition (matrixInProof_253 E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [matrixInProof_253]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem finCasesMatrixEq_3 {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : revAevalIdentity (mulEqZero v) Z = toSubmoduleAlg v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [revAevalIdentity, toSubmoduleAlg, matrixInProof_317, mulEqZero, Matrix.mulVec, dotProduct]

theorem zModGt_52 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : MixedSampleSpace → CoeffEvalCondition (matrixInProof_253 E) N) (hX : IsUniformLocal X) :
    H X = ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, unfoldSimpRwGt hX,
    ← ArithmeticProofFramework.ContinuousDifferentiableCondition.unfoldCardCongrEq (zModMatrix_7 (N := N) E) id]
  exact ArithmeticProofFramework.ContinuousDifferentiableCondition.leAntisymmUnfoldEq (fun ω ω' => by simp)

theorem zModGtAdd_4 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : MixedSampleSpace → CoeffEvalCondition (matrixInProof_253 E) N) (hX : IsUniformLocal X) (v : Fin 3) (i : Fin m) :
    H (fun o => artinLSeriesFilter_3 (mulEqZero v) (i : ℕ) (matrixInProof_47 (matrixInProof_253 E) N (X o))) =
      ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      artinLSeriesFilter_3 (mulEqZero v) (i : ℕ) (matrixInProof_47 (matrixInProof_253 E) N (zModMatrix_7 E ω)) p = toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [artinLSeriesFilter_3, ← finCasesMatrixEq_3]
    rfl
  rw [unfoldSimpRwGt hX (fun g => artinLSeriesFilter_3 (mulEqZero v) (i : ℕ) (matrixInProof_47 (matrixInProof_253 E) N g)),
    ← ArithmeticProofFramework.ContinuousDifferentiableCondition.unfoldCardCongrEq (zModMatrix_7 (N := N) E)]
  apply ArithmeticProofFramework.ContinuousDifferentiableCondition.leAntisymmUnfoldEq
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end ArtinLSeries.Filter.NegMulLogZeroValCastLETheory
