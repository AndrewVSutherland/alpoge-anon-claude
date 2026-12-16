module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.NodePolynomials.SubmoduleSystemBound
public import P.BinaryFormInterpolation.NodePolynomials.MatrixEqSel

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

namespace InfEqRightPadicValIntTheory

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem aevalNeZero_3 (F : NodeInjInjectiveNodeData A k) (v : Fin k) : F.metricStrictBound v ≠ 0 := by
  unfold NodeInjInjectiveNodeData.metricStrictBound NodeInjInjectiveNodeData.univErase
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem injectiveMatrix_34 (F : NodeInjInjectiveNodeData A k) : Function.Injective F.matrixInProof_40.mulVec := by
  intro x y hxy
  funext lieLeNorm
  obtain ⟨Q, hQ⟩ := matrixEqSel_2 F lieLeNorm.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.metricStrictBound lieLeNorm.2 ^ (2 * (2 * F.intermediateFieldFrame)) ≠ 0 := pow_ne_zero _ (aevalNeZero_3 F lieLeNorm.2)
  have h2 := congrFun (smul_right_injective _ hc h) lieLeNorm.1
  simpa [Matrix.mulVec, dotProduct, selImpl] using h2

theorem negLeNegIffLogLeLogLe {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : FiniteMassSubmoduleSystem.rank U ≤ FiniteMassSubmoduleSystem.rank U' := by
  unfold FiniteMassSubmoduleSystem.rank
  refine ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) ?_
  have h1 := MeasuredSubmoduleSystem.relBound_7 _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.rel_inf] at h1

end InfEqRightPadicValIntTheory

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem matrixBound_262 (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.intermediateFieldFrame))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi T) ≤ A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi T') +
      ENNReal.ofReal (F.padicValIntInProof_3 ℓ v * (FiniteMassSubmoduleSystem.rank (T v) - FiniteMassSubmoduleSystem.rank (T' v))) := by
  obtain ⟨Q, hQ⟩ := InfEqRightPadicValIntTheory.matrixEqSel_2 F v
  have hd := InfEqRightPadicValIntTheory.aevalNeZero_3 F v
  have h := InfEqRightPadicValIntTheory.submoduleSystemBound_12 ℓ F.matrixInProof_40 Q (pow_ne_zero (2 * (2 * F.intermediateFieldFrame)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.metricStrictBound v ^ (2 * (2 * F.intermediateFieldFrame))) : ℝ) = F.padicValIntInProof_3 ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.metricStrictBound v ^ (2 * (2 * F.intermediateFieldFrame))) = 2 * (2 * F.intermediateFieldFrame) * padicValInt ℓ (F.metricStrictBound v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold NodeInjInjectiveNodeData.padicValIntInProof_3
    push_cast
    ring
  rwa [he] at h

theorem matrixBound_223 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    A.localImageDefectENNReal ℓ F.matrixInProof_40 (F.subInProof_83 b B) ≤
      A.localImageDefectENNReal ℓ F.matrixInProof_40 F.S + ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.intermediateFieldFrame)) := fun s w =>
    if w ∈ s then F.subInProof_46 b B w ⊓ mulEqPrime (F.E.z w) F.intermediateFieldFrame else F.subInProof_46 b B w
  have he0 : ∀ v, 0 ≤ F.padicValIntInProof_3 ℓ v := fun v => by
    unfold NodeInjInjectiveNodeData.padicValIntInProof_3
    positivity
  have hd0Impl : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (InfEqRightPadicValIntTheory.negLeNegIffLogLeLogLe inf_le_left)
  have hstepImpl : ∀ s : Finset (Fin k), A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U ∅)) ≤
      A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U s)) + ENNReal.ofReal (∑ v ∈ s, F.padicValIntInProof_3 ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : FiniteMassSubmoduleSystem.rank (U s a) - FiniteMassSubmoduleSystem.rank (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.matrixBound_262 ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U ∅))
          ≤ A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U s)) + ENNReal.ofReal (∑ v ∈ s, F.padicValIntInProof_3 ℓ v * F.delta b B v) := ih
        _ ≤ A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U (insert a s))) + ENNReal.ofReal (F.padicValIntInProof_3 ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.padicValIntInProof_3 ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.padicValIntInProof_3 ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (hd0Impl a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (hd0Impl v)), Finset.sum_insert ha]
  have h0 : SubmoduleSystem.Sub.pi (U ∅) = F.subInProof_83 b B := by
    unfold NodeInjInjectiveNodeData.subInProof_83
    congr 1
  have hS : SubmoduleSystem.Sub.pi (U Finset.univ) ≤ F.S := SubmoduleSystem.Sub.subBound_5 fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U ∅))
      ≤ A.localImageDefectENNReal ℓ F.matrixInProof_40 (SubmoduleSystem.Sub.pi (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v) := hstepImpl Finset.univ
    _ ≤ A.localImageDefectENNReal ℓ F.matrixInProof_40 F.S + ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v) :=
        add_le_add (submoduleSystemSubLe_8 ℓ (InfEqRightPadicValIntTheory.injectiveMatrix_34 F) hS) le_rfl

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
