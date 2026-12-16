import P.GaussianGeometryMethod.DependencyLiftSteps.RangeInclusionLtMul
import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → submoduleInProof_16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResidueGeometry.Loc.productSubmodules hZImpl).comp f

private theorem submoduleIdentity_100 {σ τ : Type} (g : subgroupEquiv) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_16) :
    submoduleInProof_21 g (eNNRealIdentity φ Z) = eNNRealIdentity φ (submoduleInProof_21 g Z) :=
  rfl

theorem depHComp : DepConditionCondition_2 := by
  intro hDepIdentity_6 coeUnitOfCoprime shiftInProof_6 arithmeticCondition_170 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzInProof_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCondition_216,
    dvdTrans_2, -, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCondition_9, -⟩ := arithmeticCondition_170 K dep τ hN hS R q m hG
  have injectiveAlgebraMap_25 := hDepIdentity_6 K dep τ hN hS
  have hSLImpl := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have modelCondition_11 : ∀ (β : FamElimInrDepNilData dep) (I : K.C), |((y (G.FamElimInrDepNilData.submatrixIdentity β) I : ℤ) : ℝ)| *
      Real.exp (logHeightLeFinrank_2 K dep τ (.inr (β, true)) + K.realInProof_2) ≤ Real.exp (logHeightLeFinrank_2 K dep τ (.inr (β, false)) - K.existsMvPolynomialAeval I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.logBoundLePow _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [logHeightLeFinrank_2]; linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have hTopEqRangeInclusion : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l) := by
    funext l I
    by_cases h : top K τ l = rangeInclusion K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.zEqZero_2 (c := 1) (I := ∅) (rangeInclusionLtMul hN injectiveAlgebraMap_25 hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := ((shiftInProof_6 K hN).2 R.Z (logHeightLeFinrank_2 K dep τ) R.hElimGt injectiveAlgebraMap_25.card.1).2.2
    (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true))
    (fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)) iSupConstZero (fun _ => le_rfl) modelCondition_11
  have hW : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop R.Z) (eNNRealIdentity (depInProof_21 K dep y) R.Z) (K.π / 4) := hIntegralLtIndicator
  have hSubmoduleGtDep : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DepMatrixCarrier K dep × K.C) (ω : MixedSampleSpace) => eNNRealIdentity (depInProof_21 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hzInProof_2 _ _ _ hW fun (x : DepMatrixCarrier K dep × K.C) v => v (.inl x.1, x.2)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep × K.C) (ω : MixedSampleSpace) => eNNRealIdentity (depInProof_21 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSLImpl.hDepEqInl_2 y _ x.1 x.2
  rw [hDepEqInl_4] at hSubmoduleGtDep
  have hWEqPolynomial : dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ≤ m * (3 * K.erImpl 60) :=
    spanCondition_9 subalgebraEqTop (le_trans hSubmoduleGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) + dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (subalgebraEqTop • R.mvPolynomialEqAeval q m) + dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) +
            dist (R.mvPolynomialEqAeval q m) (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) + dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) := by
            rw [_root_.dist_smul, dist_comm (R.mvPolynomialEqAeval q m)]; ring
    have differentiableOnEqExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJImpl := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erImpl 11 * K.J := by
      have h1 : K.L * K.erImpl 0 = K.erImpl 13 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.erImpl 13 = K.erImpl 11 := hN.powIdentity_4 rfl
      rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.erImpl 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowIdentity : K.L * K.erImpl 60 = K.erImpl 73 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 60
    have hLamIdentity_6 : K.erImpl 73 ≤ K.erImpl 11 := hN.powLePowOfLeOneInvPosLe (by norm_num)
    have h11Impl : 100 * K.erImpl 11 ≤ K.erImpl 10 := hN.mulBoundInProof_6 (by norm_num)
    have hValuePosIdentity_4 := hN.valuePos_4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBound.le))
        (mul_nonneg (by norm_num) (hN.valuePos_4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.erImpl 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) differentiableOnEqExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.erImpl 11 + 3 * K.erImpl 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowIdentity
      _ ≤ K.erImpl 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJImpl.le
  ·
    have E1Impl : subalgebraMvPolynomial (submoduleInProof_21 continuousLinearMapProj_3 R.F) (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
        updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2))
        (K.π / 4) :=
      hzInProof_2 _ _ _ hDep_6 fun (x : matrixInProof_2 dep × K.C) v => v (algebraMapIdentity K dep τ x.1, x.2)
    have hLocIdentity_4 : ∀ x, Loc (submoduleInProof_21 continuousLinearMapProj_3 R.F x) := fun x => (hZImpl _).locInProof continuousLinearMapProj_3
    have hLocGt_3 : ∀ x : matrixInProof_2 dep × K.C, Loc (fun ω : MixedSampleSpace =>
        updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2)) :=
      fun x => locGt_3 R.Z hZImpl fun v =>
        updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algebraMapIdentity K dep τ x.1, x.2)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocIdentity_4 hLocGt_3 E1Impl
    have SubPairwiseCondition : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
          updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2)))
        (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
          updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depInProof_21 K dep y fun α => R.Z α ω)
            (algebraMapIdentity K dep τ x.1, x.2)) (K.π / 4) :=
      hzInProof_2 _ _ _ hW fun (x : matrixInProof_2 dep × K.C) v =>
        updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algebraMapIdentity K dep τ x.1, x.2)
    have FullCondition : (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
          updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depInProof_21 K dep y fun α => R.Z α ω)
            (algebraMapIdentity K dep τ x.1, x.2)) =
        eNNRealIdentity (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l))
          (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
            updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2)) := by
      funext x ω
      exact hTopEqRangeInclusion ▸ congrFun (hSLImpl.hDepIdentity_4 (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [FullCondition] at SubPairwiseCondition
    have E6 := hzInProof_2 _ _ _ (liftCondition_216 _ _ _ E1Impl) fun (x : matrixInProof_2 dep × K.C) v =>
      matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) v x
    have T : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F))
        (eNNRealIdentity (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) (submoduleInProof_21 continuousLinearMapProj_3 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwiseCondition) E6
    have hLocEqBy : ∀ x, Loc (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F) x) := fun x => ((hZImpl _).locInProof continuousLinearMapProj_3).locInProof subalgebraEqTop
    have hLocGtRangeInclusion : ∀ x, Loc (eNNRealIdentity (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l))
        (submoduleInProof_21 continuousLinearMapProj_3 R.F) x) := fun x =>
      locGt_3 (submoduleInProof_21 continuousLinearMapProj_3 R.F) hLocIdentity_4 fun v =>
        matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) v x
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submoduleInProof_21 continuousLinearMapProj_3⁻¹ (submoduleInProof_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submoduleInProof_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submoduleInProof_21 continuousLinearMapProj_3⁻¹ (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submoduleIdentity_100, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
