module
public import P.Framework.SubmoduleSystems.L2Filtrations.StepIdentity
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M)

theorem topInProof_48 (y : M.F) : IdealIndRenameBindData c.z c.z' (c.valueNonnegPolynomialLe.mapFiltration y) :=
  c.topInProof.iffStepAddComm.1 fun a => by rw [FiniteMassSubmoduleSystem.LaxHom.stepEqApp]; exact c.topIntSub _

theorem topBox_5 (y : M.F) : L2Filtration.PairingsCancelOnSteps c.z c.z' (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') :=
  c.topInProof.stepInProof (c.topInProof.iffStepAddComm.2 (topInProof_48 c y)) c.topInProof.constSmulConst

theorem botIdentity_12 {y : M.F} {S : ℕ} (hy : IsIntegerStepWithin y S) : IsIntegerStepWithin (c.valueNonnegPolynomialLe.mapFiltration y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [FiniteMassSubmoduleSystem.LaxHom.stepEqApp]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.valueNonnegPolynomialLe.app_top Unit
  · rw [hy.2.2]; exact c.botIdentity_8 Unit

variable {n : ℕ} {N L : ℤ}

private theorem swapLeInf {U : M.Sub Unit} (hU : L2Filtration.PairingsCancelAt c.z c.z' U) :
    FiniteMassSubmoduleSystem.rank (M := M) (detLogIff 𝔟 g c ⊓ U) ≤ FiniteMassSubmoduleSystem.rank (M := M) (𝔟.subInProof_12 g c ⊓ U) := by
  rw [← (swap c).topIntMatrixEq Unit, swapIdentity]
  refine FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_inf ((swap c).monotoneInProof_13 Unit inf_le_left) ?_)
  exact ((swap c).monotoneInProof_13 Unit inf_le_right).trans ((swap c).sIdentity_8 (swapIff.2 hU)).le

omit hg in
private theorem ltOrGeBotLeLe {y y' : M.F} {S S' : ℕ} (hy : IsIntegerStepWithin y S) (hy' : IsIntegerStepWithin y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : subInProof (mulEqDiagonal y) n N ≤ subInProof (mulEqDiagonal y') n N' :=
  supportMonomialLe fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [topIdentity_8 hy' h']; exact le_top
    · rw [botIdentity_6 hy (by omega)]; exact bot_le

include hg

private theorem addIdentity_545 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) - FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n (N + 1)) = 𝔟.rank := by
  have e : freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N ⊓ subInProof (mulEqDiagonal c.z) n (N + 1) = freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n (N + 1) := by
    rw [freeAlgebraLePow, freeAlgebraLePow, inf_assoc, inf_eq_right.2 (addBound_64 (antitoneInProof_2 _) n N)]
  rw [← e, ← leadEqSub (infLeRightLe 𝔟 _), leadIdentity_2 𝔟 hg h₀ h₁, addIdentityBotIdentityEq 𝔟 hg]

private theorem addEqMul_30 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) - FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n (N + D)) = D * 𝔟.rank := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [addIdentity_545 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem iteratedPreimage_5 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteMassSubmoduleSystem.rank (M := M) (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g n L ⊓ subInProof (mulEqDiagonal c.z) n N) -
        FiniteMassSubmoduleSystem.rank (M := M) (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g n L ⊓ subInProof (mulEqDiagonal c.z) n (N + 1)) ≤
      FiniteMassSubmoduleSystem.rank (M := M) (𝔟.subInProof_12 g c ⊓ mulEqDiagonal (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') (L - N)) := by
  have hY : freeAlgebraLePow 𝔟 (mulEqDiagonal y) g n L ⊓ subInProof (mulEqDiagonal c.z) n N ≤ subInProof (mulEqDiagonal c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (addBound_64 (antitoneInProof_2 _) n N), ← inf_assoc, ← leadEqSub hY]
  refine (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_inf ?_ ?_)).trans (swapLeInf 𝔟 c (topBox_5 c y _))
  · rw [← leadIdentity_2 𝔟 hg h₀ h₁]
    exact leadBound (inf_le_inf_right _ inf_le_left)
  · refine SubmoduleSystem.Sub.uLeV fun v hvImpl => ?_
    obtain ⟨x, hx, rfl⟩ := (leadIff hY).1 hvImpl
    have hy := primeLePow.1 ((inf_le_left.trans (infLeRightLe 𝔟 (mulEqDiagonal y))) hx)
    have hz := primeLePow.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := L2Filtration.stepBoundInProof_3 (c.valueNonnegPolynomialLe.mapFiltration y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact SubmoduleSystem.Sub.hALe h ⟨addIdentityLeISupMem (hy i) (hz i), stepIdentityCastNegMem c _ _⟩

theorem subLeMatrix_6 {y : M.F} {S : ℕ} (hy : IsIntegerStepWithin y S) :
    𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g c.z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.subInProof_12 g c
  set w := c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z'
  have hw : IsIntegerStepWithin w D := ((botIdentity_12 c hy).box c.isIntegralIff).mono (by omega)
  have subIdentity_13 : ∀ {x : M.F} {P : ℕ}, IsIntegerStepWithin x P → P ≤ T →
      𝔟.isIntegralToSubring g x = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal x) g (2 * T) T) - T * 𝔟.rank := fun hx hP => by
    rw [SaturatedFamily.natAbsInlBoundEq hg 𝔟 (hx.mono hP), SaturatedFamily.matrixLimUnder, mulIdentity_300]; rfl
  rw [subIdentity_13 hy (by omega), subIdentity_13 c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    FiniteMassSubmoduleSystem.rank (M := M) (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g (2 * T) T ⊓ subInProof (mulEqDiagonal c.z) (2 * T) ((T : ℤ) - D + k))
  have pairIdentity : f 0 = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((infLeRightLe 𝔟 (mulEqDiagonal y)).trans
      (ltOrGeBotLeLe hy c.int (N := T) (N' := T - D) (by omega)))]
  have mvPolynomialLam : f (2 * D) = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (2 * T) (T + D)) := by
    simp only [f, freeAlgebraLePow]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (ltOrGeBotLeLe c.int hy (by omega))]
  have cardBound_2 : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ FiniteMassSubmoduleSystem.rank (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := iteratedPreimage_5 hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [mulEqDiagonal, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum cardBound_2
  have supportedInProof_3 := hw.matrixEqRange_2 φ
  rw [Finset.sum_range_sub', pairIdentity, mvPolynomialLam] at sum
  rw [swapIdentityEq hg] at supportedInProof_3
  linarith [addEqMul_30 hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem subLeDist_31 (y y' : M.F) : 𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g y' ≤ √𝔟.rank * dist y y' := by
  refine le_of_tendsto ((SaturatedFamily.tendstoGtMatrix_2 hg 𝔟 y).sub (SaturatedFamily.tendstoGtMatrix_2 hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : radius (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) = √(q * 𝔟.rank) := by
    rw [← Real.sqrt_sq (valueNonneg _), L2Filtration.powIdentity_5, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.mulIdentity_17 𝔟 hg]
  have hb : dist (subInProof_25 y q) (subInProof_25 y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, distIdentity_37, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := matrixLeDist (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (subInProof_25 y q) (subInProof_25 y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, matrixIdentity, matrixIdentity (L2Filtration.ofLatticeElement _) (subInProof_25 y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem monotoneGtNatAbs (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.isIntegralToSubring g ((x.shift θ).discretize 1 0 one_pos) :=
  fun θ θ' h => SaturatedFamily.stepLeOfTendstoOfTendstoLe hg 𝔟 fun a => by
    simp only [L2Filtration.inlBoundEqStep, L2Filtration.natAbsEqStep]
    exact x.anti (by linarith)

omit hg in
private theorem natAbsIdentity_32 (x : M.F) (θ : ℝ) :
    c.valueNonnegPolynomialLe.mapFiltration ((x.shift θ).discretize 1 0 one_pos) =
      ((c.valueNonnegPolynomialLe.mapFiltration x).shift θ).discretize 1 0 one_pos := by
  ext a
  simp only [FiniteMassSubmoduleSystem.LaxHom.stepEqApp, L2Filtration.inlBoundEqStep, L2Filtration.natAbsEqStep]

omit hg in
private theorem natAbsInlBound_3 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStepWithin (((y.truncate A).shift θ).discretize 1 0 one_pos) (A + 1) := by
  have hA := L2Filtration.lowIteEqLeft y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [L2Filtration.inlBoundEqStep, L2Filtration.natAbsEqStep]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem matrixEqConst (y : M.F) : conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') =
    (SaturatedFamily.const (𝔟.subInProof_12 g c)).isIntegralToSubring g (c.valueNonnegPolynomialLe.mapFiltration y) + conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) c.z' := by
  rw [SaturatedFamily.constEqMatrix_2 hg]
  exact IdealIndRenameBindData.matrixBound c.topInProof.symm (topInProof_48 c y).symm (submonoidEndComapBound 𝔟 g c).symm

private theorem subLeMatrix_5 (y : M.F) (A : ℕ) :
    𝔟.isIntegralToSubring g (y.truncate A) - 𝔟.isIntegralToSubring g c.z ≤
      conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration (y.truncate A) ⊞₂ c.z') := by
  have i₁ := (monotoneGtNatAbs hg 𝔟 (y.truncate A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (monotoneGtNatAbs hg (SaturatedFamily.const (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration (y.truncate A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) c.z'))) fun θ hθ => by
      rw [← natAbsIdentity_32, ← matrixEqConst hg 𝔟 c]
      exact subLeMatrix_6 hg 𝔟 c (natAbsInlBound_3 y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← SaturatedFamily.natAbsIdentity_8 hg,
    ← SaturatedFamily.natAbsIdentity_8 hg] at h
  rw [matrixEqConst hg 𝔟 c]
  simpa using h

theorem subLeMatrix_2 (y : M.F) :
    𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g c.z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') := by
  set φ := 𝔟.subInProof_12 g c
  set k := √𝔟.rank + radius (L2Filtration.ofLatticeElement φ)
  have bound : ∀ A : ℕ, 𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g c.z - conePairing (L2Filtration.ofLatticeElement φ) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') ≤
      k * dist y (y.truncate A) := fun A => by
    have h₁ := subLeDist_31 hg 𝔟 y (y.truncate A)
    have h₂ := subLeMatrix_5 hg 𝔟 c y A
    rw [matrixEqConst hg 𝔟 c, SaturatedFamily.constEqMatrix_2 hg] at h₂ ⊢
    have h₃ := matrixLeDist (L2Filtration.ofLatticeElement φ) (c.valueNonnegPolynomialLe.mapFiltration (y.truncate A)) (c.valueNonnegPolynomialLe.mapFiltration y)
    have h₄ := c.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul (y.truncate A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.truncate A)] at h₄
    nlinarith [valueNonneg (L2Filtration.ofLatticeElement φ)]
  have lim := (L2Filtration.tendstoGtDist_2 y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
