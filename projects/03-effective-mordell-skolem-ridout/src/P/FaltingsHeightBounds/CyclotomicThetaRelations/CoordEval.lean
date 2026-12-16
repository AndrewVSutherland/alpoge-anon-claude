module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition10

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Filter Topology

private theorem normLeRange_7 {q : Polynomial ℂ} (hq : q.Monic) {z : ℂ}
    (hz : q.IsRoot z) : ‖z‖ ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hq.ne_zero hz
  have h2 : (q.cauchyBound : ℝ) ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
    have hs : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤
        ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖q.coeff i‖₊)
        (fun _ _ => zero_le) hi
    have hs' : (((Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) : NNReal) : ℝ) ≤
        ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
      have := NNReal.coe_le_coe.mpr hs
      simpa using this
    simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one, NNReal.coe_add,
      NNReal.coe_one]
    linarith
  have h3 : ‖z‖ < q.cauchyBound := by exact_mod_cast h1
  linarith

private theorem normLeRange_9 {d : ℕ} {E : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hE : E.Monic) {s : Fin d → ℂ} {y : ℂ} (h : mvPolynomialInProof_21 E s y = 0) :
    ‖y‖ ≤ 1 + ∑ k ∈ Finset.range E.natDegree, ‖eval s (E.coeff k)‖ := by
  have hq : (E.map (eval s)).Monic := hE.map _
  have oneLeExpExp : (E.map (eval s)).IsRoot y := h
  have := normLeRange_7 hq oneLeExpExp
  simpa only [hE.natDegree_map, Polynomial.coeff_map] using this

private theorem isClosedZeroLocus {ι : Type} (P : Ideal (MvPolynomial ι ℂ)) :
    IsClosed (zeroLocus ℂ P) := by
  have : zeroLocus ℂ P = ⋂ f ∈ P, {x : ι → ℂ | eval x f = 0} := by
    ext x
    simp
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const

private theorem evalGt_54 {ι : Type} {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Continuous (fun y : ι → ℂ => fun j => eval y (coord j)) :=
  continuous_pi fun j => MvPolynomial.continuous_eval (coord j)

private theorem evalGt_48 {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ} {coord : Fin d → MvPolynomial ι ℂ}
    (hfin : MvPolynomialAevalCondition_30 P coord) (c : Fin d → ℂ) (r : ℝ) :
    IsCompact (zeroLocus ℂ P ∩
      (fun y : ι → ℂ => fun j => eval y (coord j)) ⁻¹' Metric.closedBall c r) := by
  choose E rEPred_3 hE using hfin.2
  have hbdImpl : ∀ i, ∃ C : ℝ, ∀ s ∈ Metric.closedBall c r,
      ‖1 + ∑ k ∈ Finset.range (E i).natDegree, ‖eval s ((E i).coeff k)‖‖ ≤ C := fun i =>
    (isCompact_closedBall c r).exists_bound_of_continuousOn
      (continuous_const.add (continuous_finsetSum _ fun k _ =>
        (MvPolynomial.continuous_eval _).norm)).continuousOn
  choose C hC using hbdImpl
  refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
    ((isClosedZeroLocus P).inter (Metric.isClosed_closedBall.preimage
      (evalGt_54 coord))) ?_
  rintro x ⟨hx, hxs⟩ i -
  rw [mem_closedBall_zero_iff]
  exact (normLeRange_9 (rEPred_3 i) (hE i x hx)).trans
    ((Real.le_norm_self _).trans (hC i _ hxs))

private theorem coordInProof_11 {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}
    {coord : Fin d → MvPolynomial ι ℂ} (hfin : MvPolynomialAevalCondition_30 P coord) (s : Fin d → ℂ) :
    (zeroLocusEval P coord s).Finite := by
  choose E rEPred_3 hE using hfin.2
  refine (Set.Finite.pi (t := fun i => (((E i).map (eval s)).roots.toFinset : Set ℂ))
    fun i => Finset.finite_toSet _).subset ?_
  rintro x ⟨hx, hxs⟩ i -
  have hs : (fun j => eval x (coord j)) = s := funext hxs
  have h := hE i x hx
  rw [hs] at h
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots ((rEPred_3 i).map _).ne_zero).mpr h

theorem coordEval : IdealMvPolynomialCondition_67 := by
  intro ι _ P d coord p hfin _ hinj
  set T : (ι → ℂ) → Fin d → ℂ := fun y j => eval y (coord j) with hT
  set Z := zeroLocus ℂ P
  set F := zeroLocusEval P coord (T p)
  have hO : ∀ x, ∃ O : Set (ι → ℂ), x ∈ F → O ∈ 𝓝 x ∧ Set.InjOn T (Z ∩ O) := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨O, hO, hi⟩ := hinj x hx
      exact ⟨O, fun _ => ⟨hO, hi⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose O hO using hO
  set U := ⋃ x ∈ F, interior (O x)
  have hU : IsOpen U := isOpen_biUnion fun _ _ => isOpen_interior
  set K := Z ∩ T ⁻¹' Metric.closedBall (T p) 1
  have hK : IsCompact K := evalGt_48 hfin (T p) 1
  have isPreconnectedInProof_12 : Continuous T := evalGt_54 coord
  have hnot : T p ∉ T '' (K \ U) := by
    rintro ⟨x, ⟨⟨hxZImpl, -⟩, hxU⟩, hx⟩
    apply hxU
    have hxF : x ∈ F := ⟨hxZImpl, fun j => congrFun hx j⟩
    exact Set.mem_biUnion hxF (mem_interior_iff_mem_nhds.mpr (hO x hxF).1)
  have hnhds : (T '' (K \ U))ᶜ ∩ Metric.closedBall (T p) 1 ∈ 𝓝 (T p) :=
    Filter.inter_mem (((hK.diff hU).image isPreconnectedInProof_12).isClosed.isOpen_compl.mem_nhds hnot)
      (Metric.closedBall_mem_nhds _ one_pos)
  filter_upwards [hnhds] with s ⟨hs, hsbImpl⟩
  have hcov : ∀ y, ∃ x, y ∈ zeroLocusEval P coord s → x ∈ F ∧ y ∈ O x := by
    intro y
    by_cases hy : y ∈ zeroLocusEval P coord s
    · have submoduleMatrix_214 : T y = s := funext hy.2
      have hIsIntegralIdentity : y ∈ K := ⟨hy.1, by simpa [submoduleMatrix_214] using hsbImpl⟩
      have hyU : y ∈ U := by
        by_contra hyU
        exact hs ⟨y, ⟨hIsIntegralIdentity, hyU⟩, submoduleMatrix_214⟩
      obtain ⟨x, hxF, hxy⟩ := Set.mem_iUnion₂.mp hyU
      exact ⟨x, fun _ => ⟨hxF, interior_subset hxy⟩⟩
    · exact ⟨p, fun h => absurd h hy⟩
  choose g hg using hcov
  refine Set.ncard_le_ncard_of_injOn g (fun y hy => (hg y hy).1) ?_ (coordInProof_11 hfin _)
  intro y₁ hy₁ y₂ hy₂ he
  have h₁ := hg y₁ hy₁
  have h₂ := hg y₂ hy₂
  rw [he] at h₁
  refine ((hO (g y₂) h₂.1).2) ⟨hy₁.1, h₁.2⟩ ⟨hy₂.1, h₂.2⟩ ?_
  exact (funext hy₁.2).trans (funext hy₂.2).symm

end Arithmetic.AbelianHeights
