import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.term

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEquivSubCondition
open PureShimura PureShimura.BinaryPolynomialImpl PureShimura.BinaryPolynomialImpl.W Matrix PureShimura.L PureShimuraBounds.K
open PureShimura.Lie (colIdentity)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [LstSubgroupCondition ℂ α] [Fintype ι] [mulIdentity s n 0] {x : α → MatrixMvPolynomialCondition n ℂ}
theorem logDetGt_3 {S S' : intermediateFieldInProof_21.W → α → Prop} (h : logDet intermediateFieldInProof_21 s S i) (h' : logDet intermediateFieldInProof_21 s S' i) : logDet intermediateFieldInProof_21 s (fun w a => S w a ∧ S' w a) i :=
  (logDet.depGt (h := h) (h' := h')).up
variable [h : valuationSubringInProof ℂ s x i]
instance instValuationSubringLinear {r : α → Fin n → Matrix ι ι ℂ} [valuationSubringInProof ℂ s r j] : valuationSubringInProof ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : mulIdentity s (contDiffAtEqFderiv ℂ α) i := ⟨h.c⟩
  (inferInstance : valuationSubringInProof ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance instValuationSubring_5 {L : LieLattice n} [c : CsImpl ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : valuationSubringInProof ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : mulIdentity s (contDiffAtEqFderiv ℂ α) i := ⟨h.c⟩
  have := valuationSubringInProof.const (α := α) (h := c)
  (instValuationSubringLinear (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance instLogDetIntermediateField_3 {A : α → FlipCondition n ℂ} [valuationSubringInProof ℂ s A j] : logDet intermediateFieldInProof_21 s (fun _ a => x a ∈ kroneckerMapEqTrace (A a)) (max i j + 4) :=
  have : mulIdentity s (contDiffAtEqFderiv ℂ α) i := ⟨h.c⟩
  (inferInstance : logDet intermediateFieldInProof_21 s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem mvPolynomialInProof_980 (s : Sc) [FInProof intermediateFieldInProof_21 s] {n c₀ : ℕ} {L : LieLattice n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : IntermediateFieldValuationSubring (s.mvPolynomialInProof_3 99) (matrixPowerSeries c₀ L ι) := by
  have : mulIdentity s n 0 := ⟨h1⟩
  have : mulIdentity s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → mulIdentity s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : CsImpl ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (CsImpl.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices logDet intermediateFieldInProof_21 s (fun O a => matrixPowerSeries c₀ L ι O.1 a) 99 from this.h
  simp only [matrixPowerSeries]
  iterate 8 refine logDet.ex (h := ?_)
  simp only [submoduleResidueField, submoduleSubgroup_2, Lie.Sub, colIdentity, CommuteIsHomogeneousCondition, submonoidInProof_5, subalgebraInProof, DiagonalMvPolynomialCondition, MatrixMatrixCondition_12, matrixInProof_2, subgroupInProof_4, Ls, Submodule.mem_sup, traceIdentity]
  repeat' refine logDetGt_3 ?_ ?_
  all_goals exact logDet.up inferInstance (by decide)

theorem differentiableOnGtEval (coeffEqSign : SubringAddSubmonoidCondition_2) {F : ℕ → ℕ} (g : submoduleCompletion F) : IntermediateFieldCountableCondition (casesZero F) := fun _ _ _ _ _ _ _ b => have := coeffEqSign.monoMvPolynomial g b; mvPolynomialInProof_980 (monoMvPolynomial g b)
theorem mvPolynomialMatrix_10 (coeffEqSign : SubringAddSubmonoidCondition_2) : IntermediateFieldCountableCondition (A 99) := fun _ _ _ _ _ _ _ b => have := coeffEqSign.sAImpl b; mvPolynomialInProof_980 (sAImpl b)
theorem monoIterateAddApply (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) (v2 : Vright) (coeffEqSign : SubringAddSubmonoidCondition_2) : FrameConditionCondition (A 100) :=
  (matrixLeRfl matrixInProof_6 v2 (submoduleSubfield_3 99) (mvPolynomialMatrix_10 coeffEqSign)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem cEqCard (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) (v2 : Vright) (coeffEqSign : SubringAddSubmonoidCondition_2) {F : ℕ → ℕ} (g : submoduleCompletion F) : FrameConditionCondition (casesZero (casesZero F)) :=
  fderivLeNonnegative matrixInProof_6 v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (differentiableOnGtEval coeffEqSign g)

end PureShimuraBounds.SubgroupEquivSubCondition
