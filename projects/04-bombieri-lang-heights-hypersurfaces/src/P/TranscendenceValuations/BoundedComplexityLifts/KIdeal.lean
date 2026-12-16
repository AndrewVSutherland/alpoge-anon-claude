import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.GroundNumberFieldCondition
import P.TranscendenceValuations.BoundedComplexityLifts.AckBound
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace BoundedComplexity

variable {σ κ K K' K'' : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Field K'] [Algebra AlgebraicClosureCarrier K'] [Field K''] [Algebra AlgebraicClosureCarrier K''] {g g' : ℕ}
theorem matrixInProof_9.mono {P : MvPolynomial σ AlgebraicClosureCarrier} (h : matrixInProof_9 g P) (e : g ≤ g') : matrixInProof_9 g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem IdealSpanCondition_3.subringLinearMap {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, matrixInProof_9 g P) : IdealSpanCondition_3 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem IdealSpanCondition_3.mono {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} (h : IdealSpanCondition_3 g I) (e : g ≤ g') : IdealSpanCondition_3 g' I := .subringLinearMap h fun _ p => p.2.mono e
theorem IdealSpanCondition_3.le {I J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} (h : IdealSpanCondition_3 g I) (e : ∀ P ∈ I, matrixInProof_9 g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem IdealSpanCondition_6.subringLinearMap {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : IdealSpanCondition_6 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem IdealSpanCondition_6.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : IdealSpanCondition_6 g I) (e : g ≤ g') : IdealSpanCondition_6 g' I := .subringLinearMap h fun _ p => p.2.trans e
theorem IdealSpanCondition_3.matrixMono {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} (h : IdealSpanCondition_3 g I) : IdealSpanCondition_6 g I := .subringLinearMap h fun _ p => p.2.1
theorem matrixInProof_16.mono {y : κ → K} {a : K} (h : matrixInProof_16 y g a) (e : g ≤ g') : matrixInProof_16 y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem MatrixSymCondition.mono [Fintype σ] {a : σ → K} (h : MatrixSymCondition g a) (e : g ≤ g') : MatrixSymCondition g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem subringInProof_41.mono {w : σ → K} {a : K} (h : subringInProof_41 g w a) (e : g ≤ g') : subringInProof_41 g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem subringInProof_5.normLeSingle {z : σ → K} {z' : σ → K'} (h : subringInProof_5 g' z z') (e : g ≤ g') : subringInProof_5 g z z' := fun P p => h P (p.mono e)
theorem subringInProof_5.symm {z : σ → K} {z' : σ → K'} (h : subringInProof_5 g z z') : subringInProof_5 g z' z := fun P p => (h P p).symm
theorem subringInProof_5.trans {z : σ → K} {z' : σ → K'} {kInProof_2 : σ → K''} (h : subringInProof_5 g z z') (h' : subringInProof_5 g z' kInProof_2) : subringInProof_5 g z kInProof_2 := fun P p => (h P p).trans (h' P p)
theorem subringInProof_5.map (f : K →ₐ[AlgebraicClosureCarrier] K') (z : σ → K) : subringInProof_5 g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem logDet.mono {S : Set (σ → K)} (h : logDet g S) (e : g ≤ g') : logDet g' S := fun z z' p => h z z' (p.normLeSingle e)
theorem subgroupInProof_4.normLeSingle {p} {z : σ → K} (h : subgroupInProof_4 g' p z) (e : g ≤ g') : subgroupInProof_4 g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem subgroupInProof_4.smImpl {p} {z : σ → K} {z' : σ → K'} (h : subgroupInProof_4 g p z) (h' : subgroupInProof_4 g p z') : subringInProof_5 g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem subgroupInProof_4.self (z : σ → K) : subgroupInProof_4 g (colLeSpan AlgebraicClosureCarrier z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem IdealSpanCondition_3.differentiableOnGtEval {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} (h : IdealSpanCondition_3 g I) : logDet g {z : σ → K | I ≤ colLeSpan AlgebraicClosureCarrier z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem submoduleInProof_32.normLeSingle {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : submoduleInProof_32 g' O z O' z') (e : g ≤ g') : submoduleInProof_32 g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem matrixInProof_176 {q : ℤ} (h : q.natAbs < g) : matrixInProof_2 g (q : AlgebraicClosureCarrier) := ((GrpLeadingCoeffNeZeroTheory.ackBound _).2.2.2.2.1 q le_rfl).mono h
theorem matrixInProof_239 (h : 1 ≤ g) : matrixInProof_2 g (0 : AlgebraicClosureCarrier) := by simpa using matrixInProof_176 (q := 0) h
theorem matrixInProof_268 (h : 2 ≤ g) : matrixInProof_2 g (1 : AlgebraicClosureCarrier) := by simpa using matrixInProof_176 (q := 1) h
theorem submoduleMonomial {c : AlgebraicClosureCarrier} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : matrixInProof_2 g c) (b : m.degree ≤ g) : matrixInProof_9 g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, matrixInProof_239 h]⟩
theorem matrixMvPolynomial_4 {c : AlgebraicClosureCarrier} (h : 1 ≤ g) (a : matrixInProof_2 g c) : matrixInProof_9 g (C c : MvPolynomial σ AlgebraicClosureCarrier) := submoduleMonomial h a (by simp)
theorem matrixMvPolynomial_10 (h : 1 ≤ g) : matrixInProof_9 g (0 : MvPolynomial σ AlgebraicClosureCarrier) := by simpa using matrixMvPolynomial_4 (σ := σ) h (matrixInProof_239 h)
theorem evalRingHomIdentity_2 (h : 2 ≤ g) : matrixInProof_9 g (1 : MvPolynomial σ AlgebraicClosureCarrier) := matrixMvPolynomial_4 (by omega) (matrixInProof_268 h)
theorem matrixMvPolynomial_2 (h : 2 ≤ g) (i : σ) : matrixInProof_9 g (X i : MvPolynomial σ AlgebraicClosureCarrier) := submoduleMonomial (by omega) (matrixInProof_268 h) (by simp; omega)
theorem matrixInProof_9.supportEqAlgebraMap {P : MvPolynomial σ AlgebraicClosureCarrier} (h : matrixInProof_9 g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : matrixInProof_9 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact matrixInProof_239 o⟩
theorem subringAeval {w : σ → K} {P} (h : matrixInProof_9 g P) (o : 2 ≤ g) : subringInProof_41 g w (aeval w P) := ⟨P, 1, h, evalRingHomIdentity_2 o, by simp, by simp⟩
theorem subringInProof_160 (w : σ → K) (o : 2 ≤ g) (i) : subringInProof_41 g w (w i) := by simpa using subringAeval (w := w) (matrixMvPolynomial_2 o i) o
end BoundedComplexity
