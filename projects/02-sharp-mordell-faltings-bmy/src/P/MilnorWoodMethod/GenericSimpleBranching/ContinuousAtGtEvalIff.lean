import P.MilnorWoodMethod.GenericSimpleBranching.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {g k d : ℕ}

theorem continuousAtMembership (pf : SubalgebraIsAdmissibleCondition) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {O : Set ℂ}
    (hO : IsOpen O) (hNeInProof : O.Nonempty) {G : Finset ℕ} {C : ℂ → MvPolynomialPolynomialConstBallData ℂ g} (hC : ∀ s ∈ O, (C s).IsAdmissibleImpl ∧ (C s).cardLeDistBound = G)
    (hc : ∀ j w, ContinuousOn (fun s => (C s).c j w) O) {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ}
    (hα : ∀ j, ContinuousOn (fun s => α s j) O) (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → ComputableIrreducibleCondition k d, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      ShiftCondition_2 (C s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  obtain ⟨v, h₁, h₂, -, h₄⟩ := pf.existsElimInrSubring (O := O ×ˢ univ) (hNeInProof.prod univ_nonempty) S
    (fun F hF F' h => ContinuousOn.congr hF h.symm) (G := G) (C := fun p => C p.1)
    (a := fun p => (1 - p.2) • α p.1 + p.2 • a) (a' := fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p hp => hC p.1 hp.1) (fun j w => hfst (hc j w))
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, h₄ (s, l) ⟨hs, trivial⟩⟩⟩
  have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
  exact (continuousAt_pi.2 fun i => ContinuousOn.continuousAt (h₁ i) hn).prodMk
    (continuousAt_pi.2 fun i => ContinuousOn.continuousAt (h₂ i) hn)

theorem separableInProof (cl : CardInjectiveSupportMonomialPrimes) (pf : SubalgebraIsAdmissibleCondition) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {a' : ℂ → Fin (k + 1) → ℂ} {v : ℂ → ComputableIrreducibleCondition k d}
    (hvImpl : ∀ l, ShiftCondition_2 C ((1 - l) • α + l • a) (a' l) (v l)) (h0 : (orderEqLeadingCoeff (v 0).2).Separable) :
    {l | ¬ (orderEqLeadingCoeff (v l).2).Separable}.Finite := by
  obtain ⟨Q, hQ⟩ := separableIffMvPolynomial cl pf hC hk hg hd
  let q : ℂ[X] := MvPolynomial.aeval (fun j => Polynomial.C (α j) + X * Polynomial.C (a j - α j)) Q
  have hq : ∀ l, q.eval l = MvPolynomial.eval ((1 - l) • α + l • a) Q := fun l => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    refine (MvPolynomial.comp_aeval_apply _ _ _).trans ?_
    congr 2
    ext j
    simp
    ring
  have hq0Impl : q ≠ 0 := fun h => (hQ _ _ _ (hvImpl 0)).1 h0 (by rw [← hq, h, eval_zero])
  refine (finite_setOfPred_isRoot hq0Impl).subset fun l hl => ?_
  by_contra h
  exact hl ((hQ _ _ _ (hvImpl l)).2 (by rwa [← hq]))

theorem continuousAtGtEvalIff {X : Type} [TopologicalSpace X] {κ : X → ℂ} {v : X → ComputableIrreducibleCondition k d} {x : X}
    (hκ : ContinuousAt κ x) (hvImpl : ContinuousAt v x) : ContinuousAt (fun x => ComputableIrreducibleCondition.evalIff (κ x) (v x)) x := by
  refine (continuousAt_pi.2 fun p => (hκ.pow _).mul ?_).prodMk (continuousAt_pi.2 fun i => (hκ.pow _).mul ?_)
  · exact continuousAt_pi.1 hvImpl.fst p
  · exact continuousAt_pi.1 hvImpl.snd i

end Arithmetic.MilnorWood.PointedCurveAlgebra
