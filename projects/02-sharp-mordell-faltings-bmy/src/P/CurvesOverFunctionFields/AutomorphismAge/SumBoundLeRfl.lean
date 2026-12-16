import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace CiInfMonoRTheory

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem integralIdentityEqDet (hN : ContinuousEtaleCoordinatesCondition Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : UnivSupCondition b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    integralIdentity Ω μ (fun i => ∑ j, M i j • y j) = b M.det * integralIdentity Ω μ y := by
  choose Y hY using fun i => UnivSupCondition.yMemSubmodule_2 (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.integralIdentityEqProd μ m φ (M * Matrix.of Y) hφ, h1, hN.integralIdentityEqProd μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem integralIdentityBound (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : integralIdentity Ω μ y ≤ integralIdentity Ω μ' y := by
  unfold integralIdentity
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem integralIdentityLeOne (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : integralIdentity Ω μ y ≤ 1 := by
  unfold integralIdentity
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end CiInfMonoRTheory

theorem sumBoundLeRfl : CanonConditionSpanConditionCondition := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c sumBound
  obtain ⟨-, hLeRfl_12, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, hNBound_6, valuationInProof_86⟩, -⟩ := (hA.mean L Ω t hb).valuationIdentity_2 C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, valueEqZero_57] at valuationInProof_86; linarith
  have hN := hA.norm Ω F F b.1
  have hon : UnivSupCondition b.1 (C.ν 2 b) fun i => c i • q i := sumBound.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.toFunEqZero] at h1
    exact zero_ne_one h1
  have hMulLeM : ∀ i, q i ∈ C.X.R 2 0 := fun i => sumBound.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have constantZeroNumberField : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (hMulLeM i)
    · rw [← sumBound.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← constantZeroNumberField, finrank_span_eq_card hon.linearIndependentGtPow, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, hfsImpl, hRInProof_9⟩ := hLeRfl_12.1 b
  have rInProof_3 : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← hfsImpl, finrank_span_eq_card hRInProof_9.linearIndependentGtPow, Fintype.card_fin]
  subst rInProof_3
  set e := fun i => c i • q i with he
  set k := fun i => if logLeNatAbs (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have hk0Impl : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have hkN : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, hNBound_6]
  set d := fun i => k i * (c i)⁻¹ with hd
  have hd0Impl : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (hk0Impl i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have realInProof_54 : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have hSubmoduleIdentity_11 : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hSubmoduleIdentity_49 : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (hSubmoduleIdentity_11 i)
  have hOneLeIffNeZeroIdentity_9 : ∀ i, q' i ∈ C.X.R 2 0 := fun i => constantZeroNumberField ▸ hSubmoduleIdentity_49 i
  have hSubmoduleIdentity_39 : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [hfsImpl]; exact hOneLeIffNeZeroIdentity_9 i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have hbd0 : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hd0Impl i)
  have hSizeIdentity_5 : ∀ i, logLeNatAbs (b.1 (d i)) = (if logLeNatAbs (b.1 (c i)) = 0 then 0 else b.mvPolynomialIdentity C.N) - logLeNatAbs (b.1 (c i)) := by
    intro i
    have hbkImpl : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hk0Impl i)
    show logLeNatAbs (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, mulBoundInProof_5 hbkImpl (inv_ne_zero (hbc i)), logInvEq]
    simp only [hk]
    split_ifs
    · rw [map_one, valueEqZero_15]; ring
    · rw [valuationInProof_86]; ring
  have hOrderBot : ∀ i, 0 ≤ logLeNatAbs (b.1 (d i)) := fun i => by
    rw [hSizeIdentity_5]; have h1 := sumBound.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have hbd1 : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := hOrderBot i
    simp only [logLeNatAbs, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have submoduleZMod_124 : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨hOneLeIffNeZeroIdentity_9 i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, hkN i⟩
        rw [realInProof_54, Algebra.smul_def, map_mul, C.heightConjectureIffRoot, hfix, sumBound.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (hSubmoduleIdentity_11 i), hon.apply i, mul_one]
        exact hbd1 i
    unfold MvPolynomialDenCondition.hat expLen
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    UnivSupCondition.yMemSubmodule_2 (e := e) (algebraMapIdentity (C.X.R 2 0) i) (by rw [constantZeroNumberField]; exact framePreMembership _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with hMdefImpl
  have hbase : algebraMapIdentity (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (hd0Impl j), mul_one]
  have polynomialAeval_26 : integralIdentity Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.integralIdentityEqProd _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < integralIdentity Ω (C.ν 2 b) q' := by
    rw [polynomialAeval_26]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (hbd0 i)
  have hmono := CiInfMonoRTheory.integralIdentityBound (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) hOneLeIffNeZeroIdentity_9 fun v hvImpl => (hle b v hvImpl).1
  have injectivePos_2 : 0 < integralIdentity Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have hle1 : integralIdentity Ω (C.hat 2 b) q' ≤ 1 := CiInfMonoRTheory.integralIdentityLeOne _ q' submoduleZMod_124
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => logLeNatAbs (b.1 (c j)) ≠ 0).card : ℝ) * b.mvPolynomialIdentity C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, CiInfMonoRTheory.integralIdentityEqDet hN (C.ν 2 b) e q' hon hSubmoduleIdentity_49 M, CiInfMonoRTheory.integralIdentityEqDet hN (C.hat 2 b) f q' hRInProof_9 hSubmoduleIdentity_39 M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [mulBoundInProof_5 hM hpos.ne', mulBoundInProof_5 hM injectivePos_2.ne']
  have h1 : 0 ≤ logLeNatAbs (integralIdentity Ω (C.hat 2 b) q') := by
    have := negLeNegIffLogLeLogLe injectivePos_2 hle1; rwa [valueEqZero_15] at this
  have h2 : logLeNatAbs (integralIdentity Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => logLeNatAbs (b.1 (c j)) ≠ 0).card : ℝ) * b.mvPolynomialIdentity C.N := by
    rw [polynomialAeval_26, prodEqSum _ _ fun i _ => hbd0 i]
    calc ∑ i, logLeNatAbs (b.1 (d i)) ≤ ∑ i, (if logLeNatAbs (b.1 (c i)) = 0 then 0 else b.mvPolynomialIdentity C.N) :=
          Finset.sum_le_sum fun i _ => by rw [hSizeIdentity_5]; linarith [(sumBound.size i).1]
      _ = ∑ i ∈ univ.filter fun j => logLeNatAbs (b.1 (c j)) ≠ 0, b.mvPolynomialIdentity C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : logLeNatAbs (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
