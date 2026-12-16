module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.NodeTaylorMatrices.CastLEIff
public import P.BinaryFormInterpolation.NodeTaylorMatrices.PullEqComapSubmodule
public import P.BinaryFormInterpolation.NodeTaylorMatrices.ValueEqZero
public import P.LocalDegreesAtPrimes.PadicLogBounds.LogBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp
public import P.BinaryFormInterpolation.NodeTaylorMatrices.SupportMonomialData
public import P.BinaryFormInterpolation.NodeTaylorMatrices.ClogDeg
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

open ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory

variable {k : ℕ}

def revPermInProof (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (finProdFinEquivInProof_5 R).trans Fin.revPerm

theorem revPermEqMul {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((revPermInProof R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (finProdFinEquivInProof_5 R p : ℕ) := by
  simp [revPermInProof, Fin.val_rev]
  omega

theorem arithmeticActionIdentity_182 {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : arithmeticAction W (reindexMatrix ℚ e) x j = x (e.symm j) := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single (e.symm j)]
  · simp [reindexMatrix]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [reindexMatrix, this]
  · simp

theorem arithmeticActionEqLast {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    arithmeticAction W (monomialRow ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single (Fin.last d)]
  · simp [monomialRow]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [monomialRow]
    left
    omega
  · simp

theorem arithmeticActionEqZero_5 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (finProdFinEquivInProof_5 R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : arithmeticAction W (intMatrixCast ℚ (matrixInProof_162 node R)) x m = 0 := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (finProdFinEquivInProof_5 R p : ℕ) m with h | h
  · simp [intMatrixCast, matrixEqZero_88 node h]
  · simp [hx p (by omega)]

theorem arithmeticActionIdentity_144 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (finProdFinEquivInProof_5 R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    arithmeticAction W (intMatrixCast ℚ (matrixInProof_162 node R)) x ⟨d, hd⟩ = x ((finProdFinEquivInProof_5 R).symm ⟨d, hd⟩) := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single ((finProdFinEquivInProof_5 R).symm ⟨d, hd⟩)]
  · have h1 := matrixEqOne_70 node ((finProdFinEquivInProof_5 R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [intMatrixCast, h1]
  · intro p _ hp
    have hNeInProof : (finProdFinEquivInProof_5 R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · simp [intMatrixCast, matrixEqZero_88 node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem revPermEqMatrix {A : ArithmeticGaussianGeometry} (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ) (hg : ∀ v, E.existsIsUnitFactorial v = zMod_9 (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    ZeroFreeHalfPlane.subInProof_27 n (ArithmeticGaussianGeometry.reindexSubspace (revPermInProof R) (pull node R (subInProof_64 E.z R))) =
      (E.sections (2 * R * k - 1 - n + 1)).map (monomialRow ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have hDLeN : d < 2 * R * k := by omega
  have hP := pullEqComapSubmodule E node hg hR
  have hsymm : (revPermInProof R).symm ⟨n, hn⟩ = (finProdFinEquivInProof_5 R).symm ⟨d, hDLeN⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [revPermEqMul, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [ZeroFreeHalfPlane.iffUnfoldEvalDistinct hn, SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨g, hDerivativeIdentity_2, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hDerivativeIdentity_2
    have hxv : ∀ p, d < (finProdFinEquivInProof_5 R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (revPermInProof R p) (by rw [revPermEqMul]; omega)
      rwa [arithmeticActionIdentity_182, Equiv.symm_apply_apply] at h
    rw [hP, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction] at hx
    refine ⟨fun m => arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_162 node R)) x (Fin.castLE hDLeN m),
      (castLEIff E node hg hR hDLeN _ (arithmeticActionEqZero_5 node x hxv)).1 hx, ?_⟩
    funext u
    rw [arithmeticActionEqLast, ← hc, arithmeticActionIdentity_182, hsymm, ← arithmeticActionIdentity_144 node x hxv hDLeN]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have htrImpl : (fun m : Fin (d + 1) => y (Fin.castLE hDLeN m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.sections (2 * R * k)).1 := (castLEIff E node hg hR hDLeN y hyv).2 (htrImpl ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := valueEqZero_475 node y d hyv
    refine ⟨arithmeticAction A.M.W (reindexMatrix ℚ (revPermInProof R)) x,
      SubmoduleSystem.Sub.specIffTop.2 ⟨x, by rw [hP, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [arithmeticActionIdentity_182]
      refine hxv _ ?_
      have h := revPermEqMul (R := R) ((revPermInProof R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [arithmeticActionIdentity_182, hsymm, ← arithmeticActionIdentity_144 node x hxv hDLeN, hxB, ← hc, arithmeticActionEqLast]
      simp [y]
      rfl

theorem oneLeDeg : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.ringHomBound (1, 0)) ≤ -d.deg (pull node R (subInProof_64 E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have hMvPolynomialEqZero_2 : A.IsStepGenerated (pull node R (subInProof_64 E.z R)) :=
    ArithmeticGaussianGeometry.comapSubmoduleSub _ (ArithmeticGaussianGeometry.submoduleSystemSub_3 fun v => ArithmeticGaussianGeometry.submoduleSystem fun m => (E.fin v).2 _)
  have submoduleInProof_679 : A.IsStepGenerated (ArithmeticGaussianGeometry.reindexSubspace (revPermInProof R) (pull node R (subInProof_64 E.z R))) := ArithmeticGaussianGeometry.subInProof_16 _ hMvPolynomialEqZero_2
  have hToBlocksEqSym := ZeroFreeHalfPlane.degLeRange_3 d submoduleInProof_679
  rw [d.reindex _ _ hMvPolynomialEqZero_2] at hToBlocksEqSym
  have onePointInfty_2 : E.subalgebraMvPolynomial ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [BinaryForms.Data.natDegreeNeEval, E.cast v, hg v, zMod_9, intMatrixCast]
  have hIsIntegralEqBy_6 : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (ZeroFreeHalfPlane.subInProof_27 n (ArithmeticGaussianGeometry.reindexSubspace (revPermInProof R) (pull node R (subInProof_64 E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.ringHomBound ((1 : ℚ), 0)).step ((E.sumR : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.ringHomBound ((1 : ℚ), 0)).step ((E.sumR : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [revPermEqMatrix E node hg hR hn, RedDisjointEmptyLeftTheory.stepEqAdd E.toData onePointInfty_2]
  have hCardLeR : 2 * E.sumR = 2 * R * k := by
    simp [BinaryForms.Data.sumR, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : atTopElim ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [atTopElim]
  have hD := ZeroFreeHalfPlane.IntegralBiUnionFinsetOfRealLeIffLeTheory.rangeIdentity_53 d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ onePointInfty_2)
  rw [hq, Finset.sum_neg_distrib, hCardLeR] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have hpowImpl : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have differentiableOnEqExp : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast hpowImpl)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have hl2Impl : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have realInProof_33 : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at differentiableOnEqExp
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [realInProof_33]; ring
  linarith

theorem sumEqIoc (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem degEqSum {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (subInProof_64 E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.IsStepGenerated ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [subInProof_64, d.subEqDeg (fun v => ArithmeticGaussianGeometry.submoduleSystem (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : BinaryForms.IsIntegerStepWithin (E.z v) R := hR v ▸ E.int v
  rw [d.degIdentity_3 (hw v), ZeroFreeHalfPlane.iocIdentity_9 d (E.fin v) hint, neg_neg]
  exact sumEqIoc (fun a => d.deg ((E.z v).step a)) R

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
