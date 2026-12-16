module
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLog
public import P.LogMeasureWeights.LatticeResidueCounting.AddMulEmodSelfLeft
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

section CoprimeCardCondition
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem univIdentity_20 {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    frobeniusLimit p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = hZImpl p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold hZImpl
  rw [Int.cast_zero]

end CoprimeCardCondition

variable {Y N' H' k : ℕ} {G : Subgroup mixedRenamingGroup} [Fintype G]

theorem toNNRealHH (w : PairMemDomUpperData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHImpl : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (hgood : (sqrtLog_5 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hHImpl hk ht hθ hθ₁ x).ValuationCondition P) :
    (sqrtLog_5 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hHImpl hk ht hθ hθ₁ x).logSqrt P (w.A.res P)
        (w.lNeCard P n ![om, om] Ê) =
      (w.core P).evalEqZero_2 (((k : ℝ) * t).toNNReal⁻¹ •
        (submoduleUniv (P : ℕ) (onePointSubfield_3 (P : ℕ) Y H' G)
          (toNNRealInProof_8 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (zMod_20 Y N') G) (injectiveInProof_52 Y H' hk x)).ringHomBound
          ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) := by
  set D := sqrtLog_5 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hHImpl hk ht hθ hθ₁ x with hD
  set x' := injectiveInProof_52 Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => CoprimeCardCondition.existsIdealMvPolynomial Y H' (x' j).1 with hc
  have hgzImpl : ∀ j, D.existsIsUnitFactorial j = !![1, -(c j); 0, 1] := fun j => rfl
  have elimNode : ∀ j, D.existsIdealMvPolynomial P j = (((c j : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
    intro j
    simp [LamMatrixDetEqToNNRealData.existsIdealMvPolynomial, hgzImpl]
  have hAevalIdentity_7 : ∀ j, onePointSubfield_3 (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ))) := by
    intro j
    simp [onePointSubfield_3, onePointEmbedding, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hgood.1
    exact (elimNode a).trans ((congrArg _ hab).trans (elimNode b).symm)
  have hu : w.lNeCard P n ![om, om] Ê = (w.core P).evalEqZero_2 (spanRange (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).evalEqZero_2 (spanRange (w.sys P h7) n om (Ê 1)) := by
    simp only [PairMemDomUpperData.lNeCard, LevelLift.spanIdentity_6, PairMemDomUpperData.coneImpl, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have hToNNRealEqNNReal : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have hResIdentity_6 : ∀ j, (w.A.res P).F (D.finiteIndexInProof_2 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : mixedRenamingGroup) • negCoordinateFiltration (w.A.res P) (zMod_20 Y N')) := by
    intro j
    show (w.A.res P).F (((PartitionPath.negativeStep ⊤ (zMod_20 Y N')).dilate ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : mixedRenamingGroup).1) = _
    obtain ⟨I, hI⟩ := submoduleCondition (zMod_20 Y N')
    have hps : ((PartitionPath.negativeStep ⊤ (zMod_20 Y N')).dilate ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).IsFinitelySupportedFiltration := ⟨I, hI.evalIff hToNNRealEqNNReal⟩
    rw [← GaussianGeometry.moveIdentity _ _ hps, GaussianGeometry.scale _ _ _ hθ.ne' ⟨I, hI⟩, GaussianGeometry.subgroupEquivNatAbsEq,
      GaussianGeometry.arithmeticActionLeftMulMatrix]
    rfl
  have hlab : (fun j => t.toNNReal • ((w.lNeCard P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.filterLocal j)) ⊞₂
      (w.A.res P).F (D.finiteIndexInProof_2 j))) = fun j => (w.core P).evalEqZero_2
        (toNNRealInProof_8 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (zMod_20 Y N') G (x' j)) := by
    funext j
    rw [hResIdentity_6 j, hu]
    simp only [toNNRealInProof_8, spanRange_8, Core.isometryDistEqEq, Core.coneIdentityMatrixEq, Core.submoduleLocEq, submoduleIdentity_10,
      Core.rangeStepEq (w.core P) (locInProof_16 _ _ _)]
    rfl
  unfold LamMatrixDetEqToNNRealData.logSqrt submoduleUniv
  rw [submoduleIdentity_2, Core.isometryDistEqEq]
  congr 1
  refine (univIdentity_20 (P : ℕ) (D.existsIdealMvPolynomial P) c elimNode (fun j => t.toNNReal • ((w.lNeCard P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.filterLocal j)) ⊞₂ (w.A.res P).F (D.finiteIndexInProof_2 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).evalEqZero_2 (univIdentity_20 (P : ℕ) (fun j => onePointSubfield_3 (P : ℕ) Y H' G (x' j)) c hAevalIdentity_7
    fun j => toNNRealInProof_8 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (zMod_20 Y N') G (x' j))).symm
  rw [appIncGt (w.core P) c hinj]
  exact congrArg (fun z => hZImpl (P : ℕ) c z 0) hlab

end ZeroFreeHalfPlane
