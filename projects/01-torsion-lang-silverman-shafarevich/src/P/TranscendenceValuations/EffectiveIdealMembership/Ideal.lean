import P.TranscendenceValuations.ConstructibleSets.UnpairAtTop
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.MemIInfOfMemNoetherianTheory
open MvPolynomial Filter DynamicalSetting ErgodicHeights.A
variable {ι : Type} [Fintype ι] {U Z : Set (ι → ℂ)}

def idealInProof_6 (Z : Set (ι → ℂ)) : Ideal (valuationSubringInProof ι) := ⨅ x ∈ Z, RingHom.ker (eval x)
omit [Fintype ι] in
theorem idealIffEval_2 {A : valuationSubringInProof ι} : A ∈ idealInProof_6 Z ↔ ∀ x ∈ Z, eval x A = 0 := by simp only [idealInProof_6, Ideal.mem_iInf, RingHom.mem_ker]

omit [Fintype ι] in
theorem closedInProof_32 {b : ℕ} (h : CsImpl b U Z) : Closed U Z := by
  obtain ⟨A, -, e⟩ := h
  exact ⟨Set.range A, e.trans (Set.ext fun x => and_congr_right fun _ => (Set.forall_mem_range (p := fun B => eval x B = 0)).symm)⟩

theorem atTopInProof_22 (h : Closed U Z) : ∀ᶠ b in atTop, CsImpl b U Z := by
  obtain ⟨T, e⟩ := h
  obtain ⟨S, hS⟩ : (Ideal.span T).FG := IsNoetherian.noetherian _
  filter_upwards [eventually_ge_atTop S.card, eventually_ge_atTop (S.sup totalDegree)] with b h1 h2
  refine ⟨fun i => if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩).1 else 0, fun i => ?_, e.trans (Set.ext fun x => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h A hA => ?_⟩)⟩
  · dsimp only
    split_ifs with h
    · exact (Finset.le_sup (f := totalDegree) (S.equivFin.symm ⟨i, h⟩).2).trans h2
    · simp
  · dsimp only
    split_ifs with h'
    · exact (Ideal.span_le (I := RingHom.ker (eval x))).2 h (hS.le (Ideal.subset_span (S.equivFin.symm ⟨i, h'⟩).2))
    · exact map_zero _
  · refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun B hB => ?_) (hS.ge (Ideal.subset_span hA))
    have := h ⟨S.equivFin ⟨B, hB⟩, (S.equivFin ⟨B, hB⟩).2.trans_le h1⟩
    simpa using this

theorem atTopInProof_36 (constantZeroDom : IdealValuationSubringCondition_4) (op : ∀ x ∈ U, ∃ g : valuationSubringInProof ι, eval x g ≠ 0 ∧ ∀ y, eval y g ≠ 0 → y ∈ U) (h : Irred U Z) : ∀ᶠ b in atTop, CsImpl b U Z ∧ MvPolynomialEvalCondition_6 b Z := by
  refine (atTopInProof_22 h.1).and ?_
  obtain ⟨⟨T, e⟩, ⟨x, hx⟩, pr⟩ := h
  obtain ⟨g, g0Impl, hg⟩ := op x (e.le hx).1
  refine constantZeroDom ι (idealInProof_6 Z) Z ⟨fun t => ?_, fun {A B} m => (pr A B (idealIffEval_2.1 m)).imp idealIffEval_2.2 idealIffEval_2.2⟩ (fun y hy A m => idealIffEval_2.1 m y hy)
    (mem_iInf_of_mem g (mem_iInf_of_mem (fun m => g0Impl (idealIffEval_2.1 m x hx)) fun y hy =>
      e.ge ⟨hg y hy.2, fun A hA => hy.1 (idealIffEval_2.2 fun z hz => (e.le hz).2 A hA)⟩))
  exact g0Impl (idealIffEval_2.1 (t.ge (Submodule.mem_top (x := g))) x hx)

theorem existsArithmeticAbelianHeights (constantZeroIdeal : ValuationSubringEvalCondition) (constantZeroDom : IdealValuationSubringCondition_4) : NumberFieldSubalgebraCondition_5 := by
  refine fun N M => ⟨fun Y => ⟨fun b h => ⟨⟨closedInProof_32 h.1, constantZeroIdeal _ b Y h.2.1⟩, h.2.2⟩, fun h => (atTopInProof_36 constantZeroDom (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun Γ => ⟨fun b h => ⟨⟨closedInProof_32 h.1, constantZeroIdeal _ b Γ h.2.1⟩, h.2.2⟩, fun h => (atTopInProof_36 constantZeroDom (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun R h => atTopInProof_22 h⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨X i, (eval_X i).trans_ne hi, fun y hy => Function.ne_iff.2 ⟨i, (eval_X i).symm.trans_ne hy⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
    refine ⟨X (.inl i) * X (.inr j), ?_, fun y hy => ?_⟩
    · rw [map_mul, eval_X, eval_X]
      exact mul_ne_zero hi hj
    · rw [map_mul, eval_X, eval_X] at hy
      exact ⟨Function.ne_iff.2 ⟨i, left_ne_zero_of_mul hy⟩, Function.ne_iff.2 ⟨j, right_ne_zero_of_mul hy⟩⟩
end EffectiveDefinability.MemIInfOfMemNoetherianTheory
