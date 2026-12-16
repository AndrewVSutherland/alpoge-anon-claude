import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem locGt_3 {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResidueGeometry.Loc.productSubmodules hZImpl).comp f

private theorem finrankIdentityIdentity_14 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : matrixInProof_2 dep → submoduleInProof_16) (α : matrixInProof_2 dep) (ω : MixedSampleSpace) :
    G.finrankIdentity dep z E α ω = G.finrankIdentity dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem depIdentity_6 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : matrixInProof_2 dep → submoduleInProof_16) :
    G.finrankIdentity dep z E = fun α ω => G.finrankIdentity dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => finrankIdentityIdentity_14 z E α ω

private theorem submoduleEqFinrankIdentity {ι : Type} {dep : ι → ℕ} (g : subgroupEquiv) (z : ι → ℤ) (E : matrixInProof_2 dep → submoduleInProof_16) :
    submoduleInProof_21 g (G.finrankIdentity dep z E) = G.finrankIdentity dep z (submoduleInProof_21 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem depHComp : DepConditionCondition_2 := by
  intro varArithmetic _ coeUnitOfCoprime varArithmeticDep_11 arithmeticCondition_170 A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzInProof_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCondition_216, dvdTrans_2,
    -, -, -, -, -⟩ := varArithmetic.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCondition_9, -⟩ := arithmeticCondition_170 K dep τ hN hS R q m hG
  have hSLImpl := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCondition_11 : ∀ β : FamElimInrDepNilData dep, |((y (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ℝ)| * Real.exp (logHeightLeFinrank_2 K dep (.inr (β, true)) + K.realInProof_2) ≤
      Real.exp (logHeightLeFinrank_2 K dep (.inr (β, false))) := by
    intro β
    simp only [logHeightLeFinrank_2]
    calc |((y (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ℝ)| * Real.exp (K.realInProof_2 + K.realInProof_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realInProof_2 + K.realInProof_2) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realInProof_2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.realInProof_5 := Real.exp_le_exp.2 hN.logDetEqMax.2.2.2.1
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := varArithmeticDep_11 K hN (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep))
    (fun β => .inr (β, true)) (fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)) R.Z (logHeightLeFinrank_2 K dep) iSupConstZero hS.card R.hElimGt modelCondition_11
  have hSubmoduleGtDep : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (R.Z ∘ Sum.inl)) (fun (x : DepMatrixCarrier K dep) (ω : MixedSampleSpace) => eNNRealIdentity (depInProof_21 K dep y) R.Z (.inl x) ω)
      (K.π / 4) := hzInProof_2 _ _ _ hIntegralLtIndicator fun (x : DepMatrixCarrier K dep) v => v (.inl x)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep) (ω : MixedSampleSpace) => eNNRealIdentity (depInProof_21 K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact hSLImpl.hDepEqInl_2 y _ x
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
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.erImpl 11 + 3 * K.erImpl 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowIdentity
      _ ≤ K.erImpl 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJImpl.le
  ·
    have E1Impl : subalgebraMvPolynomial (submoduleInProof_21 continuousLinearMapProj_3 R.F)
        (fun α ω => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (algebraMapIdentity K dep τ α)) (K.π / 4) :=
      hzInProof_2 _ _ _ hDep_6 fun α v => v (algebraMapIdentity K dep τ α)
    have hLocIdentity_4 : ∀ α, Loc (submoduleInProof_21 continuousLinearMapProj_3 R.F α) := fun α => (hZImpl _).locInProof continuousLinearMapProj_3
    have hLocGt_3 : ∀ α, Loc ((fun α ω => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (algebraMapIdentity K dep τ α) : matrixInProof_2 dep → submoduleInProof_16) α) :=
      fun α => locGt_3 R.Z hZImpl fun v => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) v (algebraMapIdentity K dep τ α)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocIdentity_4 hLocGt_3 E1Impl
    have SubPairwiseCondition : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (fun α ω => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (algebraMapIdentity K dep τ α)))
        (fun α ω => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (depInProof_21 K dep y fun α' => R.Z α' ω) (algebraMapIdentity K dep τ α))
        (K.π / 4) :=
      hzInProof_2 _ _ _ hIntegralLtIndicator fun α v => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) v (algebraMapIdentity K dep τ α)
    have FullCondition : (fun α (ω : MixedSampleSpace) => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (depInProof_21 K dep y fun α' => R.Z α' ω)
          (algebraMapIdentity K dep τ α)) =
        G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l))
          (fun α ω => depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (algebraMapIdentity K dep τ α)) := by
      funext α ω
      rw [finrankIdentityIdentity_14]
      have h := congrFun (hSLImpl.hDepIdentity_4 (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [FullCondition] at SubPairwiseCondition
    have E6 := hzInProof_2 _ _ _ (liftCondition_216 _ _ _ E1Impl) fun α v => G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) v α
    rw [← depIdentity_6, ← depIdentity_6] at E6
    have T := dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwiseCondition) E6
    have hLocEqBy : ∀ α, Loc (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F) α) := fun α => ((hZImpl _).locInProof continuousLinearMapProj_3).locInProof subalgebraEqTop
    have hLocGtRangeInclusion : ∀ α, Loc (G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) (submoduleInProof_21 continuousLinearMapProj_3 R.F) α) := by
      intro α
      rw [depIdentity_6]
      exact locGt_3 (submoduleInProof_21 continuousLinearMapProj_3 R.F) hLocIdentity_4 fun v => G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) v α
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submoduleInProof_21 continuousLinearMapProj_3⁻¹ (submoduleInProof_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submoduleInProof_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submoduleInProof_21 continuousLinearMapProj_3⁻¹ (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submoduleEqFinrankIdentity, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic.E.RuleSystemTransfer
