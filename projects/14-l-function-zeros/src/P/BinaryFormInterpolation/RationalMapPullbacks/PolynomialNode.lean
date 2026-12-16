module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NodeModLt
public import P.BinaryFormInterpolation.NodePolynomials.MatrixEqSel
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.KerCongr

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.QuotKerEquivRangeSymmApplyImageTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

section MonomialOrderBasisCondition

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem tEqMul_2 (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end MonomialOrderBasisCondition

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem aevalNeZero_3 (v : Fin k) : F.metricStrictBound v ≠ 0 := by
  unfold NodeInjInjectiveNodeData.metricStrictBound NodeInjInjectiveNodeData.univErase
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem matrixEqOne_78 : ∃ L : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ,
    L * intMatrixCast ℚ F.matrixInProof_40 = 1 := by
  choose Q hQ using fun v => ArtinLSeries.NodeInterpolation.InfEqRightPadicValIntTheory.matrixEqSel_2 F v
  refine ⟨Matrix.of fun lieLeNorm r => ((F.metricStrictBound lieLeNorm.2 : ℚ) ^ (2 * (2 * F.intermediateFieldFrame)))⁻¹ * (Q lieLeNorm.2 lieLeNorm.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.metricStrictBound v : ℚ) ^ (2 * (2 * F.intermediateFieldFrame))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (aevalNeZero_3 F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.matrixInProof_40 r (j, w) : ℚ) =
      (F.metricStrictBound v : ℚ) ^ (2 * (2 * F.intermediateFieldFrame)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.matrixInProof_40 r (j, w) : ℚ) = (((Q v * F.matrixInProof_40) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, selImpl, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [intMatrixCast, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases hValuationLeOne_2 : (j, w) = (i, v)
  · rw [if_pos hValuationLeOne_2, if_pos hValuationLeOne_2.symm]
  · rw [if_neg hValuationLeOne_2, if_neg fun h' => hValuationLeOne_2 h'.symm]

def matrixInProof_614 (a : ℕ) : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℚ :=
  diagonal fun fIff => (a : ℚ) ^ ((2 * F.intermediateFieldFrame - fIff.1 : ℕ) : ℤ)

theorem matrixEqOne_88 {a : ℕ} (ha : 1 ≤ a) : F.matrixInProof_16 a * matrixInProof_614 F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [NodeInjInjectiveNodeData.matrixInProof_16, matrixInProof_614, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext fIff
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem matrixEqOne_54 {a : ℕ} (ha : 1 ≤ a) : matrixInProof_614 F a * F.matrixInProof_16 a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [NodeInjInjectiveNodeData.matrixInProof_16, matrixInProof_614, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext fIff
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem diagonalBound (w : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.intermediateFieldFrame) × Fin k)) ≤ F.S := by
  rw [SubmoduleSystem.Sub.xMembership_4]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
  rw [NodeInjInjectiveNodeData.S, SubmoduleSystem.Sub.submoduleSystemIff] at hx ⊢
  intro v
  have hxv := hx v
  unfold mulEqPrime at hxv ⊢
  rw [BinaryForms.iffEquivIdentity] at hxv ⊢
  intro j
  have e : (fun _ : Unit => arithmeticAction A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [arithmeticActionEqSum, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem matrixIdentity_802 {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.matrixInProof_16 a) : A.M.Sub (Fin (2 * F.intermediateFieldFrame) × Fin k)) = F.S := by
  refine le_antisymm (diagonalBound F _) ?_
  calc F.S = (F.S.map (matrixInProof_614 F a)).map (F.matrixInProof_16 a) := by
        rw [SubmoduleSystem.Sub.hIdentity, matrixEqOne_88 F ha, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ F.S.map (F.matrixInProof_16 a) := SubmoduleSystem.Sub.monoIdentity _ (diagonalBound F _)

theorem matrixIdentity_634 {a : ℕ} (ha : 1 ≤ a) :
    ∃ idealAddSubmonoid_3 : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ,
      idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = 1 ∧ (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) * idealAddSubmonoid_3 = 1 := by
  obtain ⟨L, hL⟩ := matrixEqOne_78 F
  have h1 : (matrixInProof_614 F a * L) * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, matrixEqOne_54 F ha]
  refine ⟨matrixInProof_614 F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.intermediateFieldFrame))).trans finProdFinEquiv.symm).symm).mp h1

theorem unfoldSubmoduleSystem : A.IsStepGenerated F.S := by
  unfold NodeInjInjectiveNodeData.S
  exact submoduleSystemSub_3 fun v => by unfold mulEqPrime; exact submoduleSystem fun i => (F.E.fin v).2 _

def polynomialNode_5 (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.mvPolynomialNeZero_3 c m) + 1)

theorem polynomialNodeEqPolynomial_4 (a : ℕ) (c : Fin k) (m : ℕ) :
    polynomialNode_5 F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.mvPolynomialNeZero_3 c m) + 1)) := by
  rw [polynomialNode_5, C_neg, sub_eq_add_neg]

theorem polynomialIdentity_45 (a : ℕ) (c : Fin k) (m : ℕ) :
    F.ProjectiveVarietiesCondition_3 a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.mvPolynomialNeZero_3 c m) + 1)) := by
  rw [NodeInjInjectiveNodeData.ProjectiveVarietiesCondition_3, C_neg, sub_eq_add_neg]

theorem matrixIdentity_747 (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    intMatrixCast ℚ (polyMulMatrix (∏ m ∈ Finset.range n, polynomialNode_5 F a c m) e e') =
      polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) e e' := by
  rw [show intMatrixCast ℚ (polyMulMatrix (∏ m ∈ Finset.range n, polynomialNode_5 F a c m) e e') =
      (polyMulMatrix (∏ m ∈ Finset.range n, polynomialNode_5 F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    matrixIdentity_66, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [polynomialNode_5, NodeInjInjectiveNodeData.ProjectiveVarietiesCondition_3]

theorem matrixIdentity_1080 (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    polyMulMatrix p' e' e'' * polyMulMatrix p e e' = polyMulMatrix (p' * p) e e'' := by
  apply MatrixDegreeCalculus.injectiveMatrix_11
  rw [MatrixDegreeCalculus.castIdentity_3]
  change (polyMulMatrix p' e' e'').map (Int.castRingHom ℚ) * (polyMulMatrix p e e').map (Int.castRingHom ℚ) =
    (polyMulMatrix (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [matrixIdentity_66, matrixIdentity_66, matrixIdentity_66, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact ComapEqTruncTheory.eIdentity_2 _ (by omega) e''

theorem matrixEqOne_65 {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * polyMulMatrix (∏ m ∈ Finset.range n, polynomialNode_5 F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [polyMulMatrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.mvPolynomialNeZero_3 c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.mvPolynomialNeZero_3 c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := matrixEqOne_15 hcop e
    refine ⟨s' * s, ?_⟩
    have hdegImpl : (polynomialNode_5 F a c n).natDegree + e ≤ e + 1 := by
      rw [polynomialNodeEqPolynomial_4]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.mvPolynomialNeZero_3 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← matrixIdentity_1080 _ _ hdegImpl e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, polynomialNodeEqPolynomial_4, ← matrixIdentity_30, hs']

theorem nodeInProof_3 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.subalgebraMvPolynomial (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = intMatrixCast ℚ (zMod_9 (F.node v)) := by rw [F.E.cast, F.hZModIdentity_3]
    have mulIdentity_22 : intMatrixCast ℚ (zMod_9 (F.node v)) 0 0 = 1 := by simp [zMod_9, intMatrixCast]
    have hPermIdentity : intMatrixCast ℚ (zMod_9 (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [zMod_9, intMatrixCast]
    intro h
    simp only [BinaryForms.Data.natDegreeNeEval, hg, mulIdentity_22, hPermIdentity] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [NodeInjInjectiveNodeData.u]
    linear_combination h

theorem comapSubmoduleIdentity_85 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.sections e').comap (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) e e') = F.E.sections e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, ComapEqTruncTheory.oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]
  | succ n ih =>
    intro e e' he
    have hdegImpl : (F.ProjectiveVarietiesCondition_3 a c n).natDegree + e ≤ e + 1 := by
      rw [polynomialIdentity_45]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.mvPolynomialNeZero_3 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← ComapEqTruncTheory.eIdentity_2 _ hdegImpl e', ← SubmoduleSystem.Sub.comapEqV,
      ih (e + 1) e' (by omega), polynomialIdentity_45, ← matrixIdentity_30]
    have h : F.E.subalgebraMvPolynomial (-((a : ℚ) * F.node (F.mvPolynomialNeZero_3 c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using nodeInProof_3 F ha hu (F.mvPolynomialNeZero_3 c n) (s := -1) (by norm_num)
    exact F.E.comapSubmoduleIdentity_5 h e

variable (d : ArakelovDegree A)

theorem torIdentity {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.IsStepGenerated S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.addIdentity_31 hS t hq, SubmoduleSystem.Sub.smulMemMapSmulEq (IsUnit.mk0 q hq),
    SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (IsUnit.mk0 q hq)]
  ring

theorem idealMvPolynomial_34 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.valueEqZero_62 subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 t), bot_inf_eq, SubmoduleSystem.Sub.subEqBot_2, d.degEqZero, d.degEqZero]
  ring

theorem torEqZero {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.IsStepGenerated X) : tor d X (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := matrixEqOne_65 F (a := a) c n e e' he
  rw [← matrixIdentity_747, torIdentity_4 d hX]
  refine (evalDistinctIdentity_14 hX _ s ?_).1
  rw [hs, sub_self, MatrixDegreeCalculus.matrixEqZero_27, SubmoduleSystem.Sub.comapSubmoduleEqTop]
  exact le_top

end ArtinLSeries.NodeInterpolation.QuotKerEquivRangeSymmApplyImageTheory
