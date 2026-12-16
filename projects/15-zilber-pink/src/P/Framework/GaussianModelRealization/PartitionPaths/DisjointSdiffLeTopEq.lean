module
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimActCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.NegMulLogHright

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem valuePosLt (f : A → α) (a : A) : 0 < ContinuousDifferentiableCondition.degreeOfEqMinpoly fun u => f u = f a := by
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem mulIdentity_783 (p : A → Prop) (q : B → Prop) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun z : A × B => p z.1 ∧ q z.2) = ContinuousDifferentiableCondition.degreeOfEqMinpoly p * ContinuousDifferentiableCondition.degreeOfEqMinpoly q := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem addIdentity_364 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    ContinuousDifferentiableCondition.H (fun z : A × B => (f z.1, g z.2)) = ContinuousDifferentiableCondition.H f + ContinuousDifferentiableCondition.H g := by
  classical
  have smulVecMul : ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun _ : A => True) = 1 := by unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly; simp
  have isOpenInProof_35 : ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun _ : B => True) = 1 := by unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly; simp
  have h1 : ∀ a, ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun z : A × B => f z.1 = a) = ContinuousDifferentiableCondition.degreeOfEqMinpoly (f · = a) := fun a => by
    simpa [isOpenInProof_35] using mulIdentity_783 (f · = a) fun _ : B => True
  have h2 : ∀ b, ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun z : A × B => g z.2 = b) = ContinuousDifferentiableCondition.degreeOfEqMinpoly (g · = b) := fun b => by
    simpa [smulVecMul] using mulIdentity_783 (fun _ : A => True) (g · = b)
  rw [ContinuousDifferentiableCondition.addIdentity_173 fun a b => by rw [mulIdentity_783 (f · = a) (g · = b), h1, h2]]
  unfold ContinuousDifferentiableCondition.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem cardCastPosEq {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : ContinuousDifferentiableCondition.H f ≤ ContinuousDifferentiableCondition.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun v => g v = g u) ≤ -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (valuePosLt f u) (by
      unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v hvImpl => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvImpl ⊢
      exact h v u hvImpl))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [ContinuousDifferentiableCondition.logIdentity_25, ContinuousDifferentiableCondition.logIdentity_25, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (valuePosLt g a) (valuePosLt f a) (neg_inj.1 hp)
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v hvImpl => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvImpl ⊢
    exact h v a hvImpl) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' : SamplePartition N}

private theorem subringIffEval {Z : SamplePartition N} {J : Finset N} (hZImpl : Z.IsSupportedOn J) {x x' y y' : SampleSpace N}
    (hx : coordinatePartition J x x') (hy : coordinatePartition J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (hZImpl hx)) (Z.trans' q (hZImpl hy)),
    fun q => Z.trans' (hZImpl hx) (Z.trans' q (Z.symm' (hZImpl hy)))⟩

theorem valuationBoundGt (I : Finset N) (ω : SampleSpace N) : coordinatePartition I (extendByZero I fun n => ω n) ω :=
  funext fun n => by simp [extendByZero]

theorem sizeGtQuotient (I : Finset N) (Y : SamplePartition N) :
    partitionEntropy I Y =
      ContinuousDifferentiableCondition.H fun a : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => Quotient.mk Y (extendByZero I a) := by
  classical
  rw [ContinuousDifferentiableCondition.logIdentity_25, partitionEntropy, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem quotientSoundLe (I : Finset N) (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := by
  rw [sizeGtQuotient, sizeGtQuotient]
  exact ContinuousDifferentiableCondition.leAntisymmLe fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem topEqZero_2 (I : Finset N) : partitionEntropy I (⊤ : SamplePartition N) = 0 := by
  simp [partitionEntropy]

theorem yIdentity_13 (hY : Y.IsSupportedOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') : Y = Y' := by
  rw [sizeGtQuotient, sizeGtQuotient] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (valuationBoundGt I x)
  have hy := hY (valuationBoundGt I y)
  have k := cardCastPosEq (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem unionEqAdd_2 (hd : Disjoint I I') (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I') :
    partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (CoordinateAlphabet.size n)) hd
  rw [sizeGtQuotient, sizeGtQuotient, sizeGtQuotient, ← addIdentity_364,
    ← ContinuousDifferentiableCondition.unfoldCardCongrEq e fun c => Quotient.mk (Y ⊓ Y') (extendByZero (I ∪ I') c)]
  refine ContinuousDifferentiableCondition.leAntisymmUnfoldEq fun z z' => ?_
  have l : ∀ z, coordinatePartition I (extendByZero I z.1) (extendByZero (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extendByZero, Equiv.piFinsetUnion_left]
  have r : ∀ z, coordinatePartition I' (extendByZero I' z.2) (extendByZero (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extendByZero, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (subringIffEval hY (l z) (l z')) (subringIffEval hY' (r z) (r z'))

theorem disjointSdiffLeTopEq (h : I ⊆ I') (hY : Y.IsSupportedOn I) : partitionEntropy I' Y = partitionEntropy I Y := by
  have := unionEqAdd_2 Finset.disjoint_sdiff hY (le_top : coordinatePartition (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, topEqZero_2, add_zero] at this

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
