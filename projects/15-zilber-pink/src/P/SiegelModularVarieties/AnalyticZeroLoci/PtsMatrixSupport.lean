import P.SiegelModularVarieties.AnalyticZeroLoci.AevalEqSpan
import P.SiegelModularVarieties.AnalyticZeroLoci.SubIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.OptMemAlgebraicClosureIffTheory
open MvPolynomial PureShimura.Z PureShimuraBounds.AckLeAckLtAckRightTheory
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 Indep)

theorem ptsMatrixSupport (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) : AlgebraicNumbersIsAlgebraicCondition := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := MaxSizeSynthInstanceTheory.iterateSuccApplyXBound κ x f R g fun n => (derivIdealSheafIteratePowLeAddAddLe n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (auImpl AlgebraicNumbersImpl ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have totalDegreeGt : ∀ j, x j ∈ AlgebraicNumbersImpl := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen AlgebraicNumbersImpl (ht.comp e e.injective) fun i => ⟨x i, totalDegreeGt i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => existsIsUnitFactorial (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (totalDegreeGt j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (totalDegreeGt j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (totalDegreeGt j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : SiegelOptimalBounds.iteratedTower 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (derivIdealSheafIteratePowLeAddAddLe _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ AlgebraicNumbersImpl).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), submoduleInProof_220 (matrixRename (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, eisensteinSeriesUpperHalfPlane G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (matrixRename u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

end PureShimuraBounds.Z.OptMemAlgebraicClosureIffTheory
