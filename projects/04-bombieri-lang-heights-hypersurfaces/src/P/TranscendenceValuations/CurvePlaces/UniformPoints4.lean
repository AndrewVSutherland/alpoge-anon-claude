import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
import P.TranscendenceValuations.CurvePlaces.Bound2
set_option autoImplicit false

noncomputable section
namespace UniformPoints.SupMonoSupportMapSubsetTheory.Y
open MvPolynomial Set UniformPoints.W UniformPoints.Y UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W
open BoundedComplexity (matrixInProof_9 U)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem succSpecialisesElim (s : ℕ) : Bd 20 6 s (logHeightLeFinrank_2 s) :=
  have m : Bd 20 2 s ((s + 1) ^ s) := .pow (.succImpl .subInProof_2) .subInProof_2
  show Bd 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .succImpl (.add (.add (.mul m m) (.mul .subInProof_2 .subInProof_2)) .subInProof_2)
theorem specialisesElim (z x : ℕ) : (U 30 ∘ fun n => U 9 (ackIterateSuccApply 19 (100 ^ 4) (n + z))) x ≤ ackIterateSuccApply 19 (101 ^ 4) (x + z) := by
  have a : Bd 19 (100 ^ 4) (x + z) (ackIterateSuccApply 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (Bd.eNNRealIdentity (addBound_29 30 _) (Bd.eNNRealIdentity (addBound_29 9 _) a)).mono
theorem uniformPoints_81 (mvPolynomialMemP : UniformPoints.Y.CardAlgebraicIndependentCondition) (uniformPoints_59 : UniformPoints.Y.SubmoduleSubgroupCondition) (mvPolynomialEqX : UniformPoints.Y.SubmoduleUniformBoundsCondition) (factorialBound : BoundedComplexity.NumberFieldFinrankCondition_2) (coeffEqSign : BoundedComplexity.SubringEqvCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) : UniformPoints.Y.MvPolynomialTotalDegreeCondition_34 := by
  intro natDegreeBound wp
  obtain ⟨C₁, b₁, uniformPoints_59⟩ := uniformPoints_59 natDegreeBound
  obtain ⟨C₂, b₂, mvPolynomialEqX⟩ := mvPolynomialEqX natDegreeBound wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, dualNumberModel, hg⟩ := UniformPoints.ChevalleyMvPolynomialMvPolynomialTheory.mvPolynomialLeFinrank T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (dualNumberModel i)⟩
  choose a am ha using fun i => coeffEqSum_2 (d _ (dualNumberModel i)).1
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra AlgebraicClosureCarrier k := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureCarrier) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := factorialBound AlgebraicClosureCarrier k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have p3Impl := Nat.le_mul_self ((s + 1) ^ s)
  have primrecGtPair := Nat.mul_le_mul_right s l
  have psImpl (i : Fin n) : matrixInProof_9 (logHeightLeFinrank_2 s) (map (Int.castRingHom AlgebraicClosureCarrier) (aevalIdentity N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((aevalIdentityLeAdd i).trans (by unfold logHeightLeFinrank_2; omega)), fun m => by
      rw [coeff_map]
      exact BoundedComplexity.matrixInProof_176 ((aevalIdentityLePow i m).trans_lt (by unfold logHeightLeFinrank_2; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ logHeightLeFinrank_2 s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold logHeightLeFinrank_2
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra AlgebraicClosureCarrier E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom AlgebraicClosureCarrier) (aevalIdentity N s i)) = aeval x (g i) := by
    rw [ha i, aevalIdentityInl_6]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (dualNumberModel _)).2 α
  have ringHomEqMatrix (E : Type) [Field E] [Algebra k E] [Algebra AlgebraicClosureCarrier E] : starIdentity_3 (range fun i : Fin n => map (Int.castRingHom AlgebraicClosureCarrier) (aevalIdentity N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, smImpl, gp⟩ := mvPolynomialMemP K _ (fun n => U 9 (ackIterateSuccApply 19 (100 ^ 4) (n + logHeightLeFinrank_2 s))) (fun _ _ h => BoundedComplexity.monotoneLe le_rfl (ackMonoRightIterateLeOfLeLe le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans xBound_9).trans (BoundedComplexity.xBound_3 _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have idealMvPolynomial_4 : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom AlgebraicClosureCarrier) (aevalIdentity N s i), matrixInProof_9 (m + logHeightLeFinrank_2 s) A := forall_mem_range.2 fun i => (psImpl i).mono (Nat.le_add_left _ _)
  replace smImpl := smImpl.mono (Nat.le_add_right m (logHeightLeFinrank_2 s))
  obtain ⟨r, hr, P, pPImpl, ⟨x, inlInProof, xz⟩, valuationBound_4⟩ := mvPolynomialEqX (m + logHeightLeFinrank_2 s) K _ N _ η (by omega) idealMvPolynomial_4 smImpl (uniformPoints_59 (m + logHeightLeFinrank_2 s) K _ N _ _ (by omega) idealMvPolynomial_4 η smImpl
    (gp.normLeSingle (((b₁ _).trans (ackMonoRightIterateLeOfLeLe (by omega) (by norm_num) le_rfl)).trans (BoundedComplexity.xBound_3 _ _)))
    ⟨e, (congrArg (UniformBounds.GeneralPosition.Dominates e) (ringHomEqMatrix K)).mpr (toAffinePoint sub evalEqSum dom)⟩)
  have c₂ : Bd 19 (100 ^ 3) (m + logHeightLeFinrank_2 s) (C₂ (m + logHeightLeFinrank_2 s)) := b₂ _
  have c₁ : Bd 19 (100 ^ 3) (m + logHeightLeFinrank_2 s) N := .subInProof_2
  have c₀ : Bd 19 (100 ^ 3 + 1) (m + logHeightLeFinrank_2 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .subInProof_2
  have c₃ : Bd 19 (100 ^ 4) (m + logHeightLeFinrank_2 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (Bd.succImpl (b := 1) (c₀.add (Bd.mul (hr.trans c₂) c₁))).mono
  have c₄ : Bd 19 (100 ^ 4) (m + logHeightLeFinrank_2 s) (C₂ (m + logHeightLeFinrank_2 s)) := c₂.mono
  have diagonalInProof_6 : Bd 20 6 s (101 ^ 4) := .pow .ackBound .ackBound
  have c₆ : Bd 20 10 s (100 ^ 3) := .pow .ackBound .ackBound
  have hComputableGt_3 : Bd 20 (100 ^ 1) s (ackIterateSuccApply 19 (100 ^ 3) (m + logHeightLeFinrank_2 s)) := (bound (succSpecialisesElim s) diagonalInProof_6 c₆ (specialisesElim _) (by omega) hm).mono
  exact (congrArg (ValFrameCondition _ _) (ringHomEqMatrix k)).mp (sMemEval coeffEqSign ht mem (fun A v => (idealMvPolynomial_4 A v).mono xBound_9) gp c₃ (pPImpl.mono c₄) (pPImpl.1.trans (c₂.trans hComputableGt_3)) inlInProof xz valuationBound_4)
end UniformPoints.SupMonoSupportMapSubsetTheory.Y
