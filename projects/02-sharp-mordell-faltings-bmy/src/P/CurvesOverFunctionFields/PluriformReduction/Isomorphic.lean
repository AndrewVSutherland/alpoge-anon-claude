import P.CurvesOverFunctionFields.LieDerivativeTraces.DerivationFrame

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : FieldPointAbsoluteValueStrictData L t}
  {c c' : Ω} {l l' : L}

theorem algebraMapInProof_17 (l : L) : CondSuccCondition b.1 (algebraMap L Ω l) l := by simp [CondSuccCondition]

theorem arithmeticInProof_90 (m : ℤ) : CondSuccCondition b.1 (m : Ω) (m : L) := by simp [CondSuccCondition]

theorem CondSuccCondition.le (h : CondSuccCondition b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.algebraMapLeOne_2 l)

theorem CondSuccCondition.add (h : CondSuccCondition b.1 c l) (h' : CondSuccCondition b.1 c' l') : CondSuccCondition b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [CondSuccCondition, map_add, add_sub_add_comm]

theorem CondSuccCondition.intermediateFieldGt (h : CondSuccCondition b.1 c l) (h' : CondSuccCondition b.1 c' l') : CondSuccCondition b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [CondSuccCondition, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem CondSuccCondition.mul (h : CondSuccCondition b.1 c l) (h' : CondSuccCondition b.1 c' l') : CondSuccCondition b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [CondSuccCondition, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.algebraMapLeOne_2 _) (by simp) h

theorem CondSuccCondition.isomorphicImpl (h : CondSuccCondition b.1 c l) (h' : CondSuccCondition b.1 c l') : l = l' := by
  by_contra e
  have := h.intermediateFieldGt h'
  rw [CondSuccCondition, sub_self, zero_sub, Valuation.map_neg, b.algebraMapEqOne (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem CondSuccCondition.cEqOne (h : CondSuccCondition b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.isomorphicImpl (by simpa [CondSuccCondition] using e)))

theorem sumMembership_18 {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, CondSuccCondition b.1 (f x) (g x)) :
    CondSuccCondition b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [CondSuccCondition, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {X : Frame Ω F} (hM : IdealMvPolynomialCutMoveData X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem polynomialIdentityEqResidue {f : F} (h : CondSuccCondition b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.toValuationAlgebraMapInjRedData.mulIdentity_27]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.polynomialIdentityIdentity i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.toValuationAlgebraMapInjRedData.redEqAlgebraMap (b.algebraMapLeOne_2 l) h]

theorem mulIdentity_170 (c : Ω) (q : F) : M.mvPolynomialEqEval_2 X n i (c • q) = b.1 c * M.mvPolynomialEqEval_2 X n i q := by
  rw [EtaleCoordinates.mvPolynomialEqEval_2, smul_div_assoc, hM.toValuationAlgebraMapInjRedData.mulIdentity_27, EtaleCoordinates.mvPolynomialEqEval_2]

theorem etaleCoordinatesSmulDivAssocLe (h : CondSuccCondition b.1 c l) (hq : M.mvPolynomialEqEval_2 X n i q ≤ 1) :
    M.mvPolynomialEqEval_2 X n i (c • q) ≤ 1 ∧ M.ratFuncEqTop X n (c • q) i = l • M.ratFuncEqTop X n q i := by
  simpa only [EtaleCoordinates.mvPolynomialEqEval_2, EtaleCoordinates.ratFuncEqTop, smul_div_assoc] using polynomialIdentityEqResidue hM h hq

theorem addIdentity_345 (hq : M.mvPolynomialEqEval_2 X n i q ≤ 1) (hq' : M.mvPolynomialEqEval_2 X n i q' ≤ 1) :
    M.mvPolynomialEqEval_2 X n i (q + q') ≤ 1 ∧ M.ratFuncEqTop X n (q + q') i = M.ratFuncEqTop X n q i + M.ratFuncEqTop X n q' i := by
  simp only [EtaleCoordinates.mvPolynomialEqEval_2, EtaleCoordinates.ratFuncEqTop, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.polynomialIdentityIdentity_2 i _ _ hq hq'⟩

theorem subIdentity_79 (hq : M.mvPolynomialEqEval_2 X n i q ≤ 1) (hq' : M.mvPolynomialEqEval_2 X n i q' ≤ 1) :
    M.mvPolynomialEqEval_2 X n i (q - q') ≤ 1 ∧ M.ratFuncEqTop X n (q - q') i = M.ratFuncEqTop X n q i - M.ratFuncEqTop X n q' i := by
  simp only [EtaleCoordinates.mvPolynomialEqEval_2, EtaleCoordinates.ratFuncEqTop, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.toValuationAlgebraMapInjRedData.redIdentity hq hq'⟩

theorem sumIdentity_92 {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.mvPolynomialEqEval_2 X n i (f x) ≤ 1 ∧ M.ratFuncEqTop X n (f x) i = g x) :
    M.mvPolynomialEqEval_2 X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.ratFuncEqTop X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [EtaleCoordinates.mvPolynomialEqEval_2, EtaleCoordinates.ratFuncEqTop, Finset.sum_div] at *
  have := hM.toValuationAlgebraMapInjRedData.polynomialIdentityEqIsLocalRing s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem sumBound_8 {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : UnivSupCondition b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem univBound [IrreducibleSubmoduleCondition Ω F] (arrGt : SubgroupCoreConditionCondition) (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : sSupInProof X n b.1 q ≤ s ↔ ∀ i, M.mvPolynomialEqEval_2 X n i q ≤ s := by
  simp [(arrGt L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
