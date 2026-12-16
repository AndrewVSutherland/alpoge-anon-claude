module

public import P.RationalPointApproximation.StepIntegrals.SubIffFamCondition
public import P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
export _root_.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases (toAffinePoint_2 subIff_6 logBound_62 coordInProof_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (NumberFieldAlgebraMapCondition isRatBound_2 isRatBound resIdentity_4 distBound_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (subringMembership tiImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

namespace toAffinePoint_2
open _root_.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.toAffinePoint_2
variable {s : Sc} (h : toAffinePoint_2 s)
include h
theorem lamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBound.le

theorem matrixZMod (r : ℕ) : (s.matrixZMod r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.valuePos_5.le r)

theorem arithmeticPos : 0 < s.subringMembership ∧ s.subringMembership ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.subringMembership; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem arithmeticLeLam : (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  rw [hiN, Real.coe_toNNReal', hiEnd]
  exact max_le (by nlinarith [h.arithmeticPos, h.lamStrictBound]) (by linarith [h.lamStrictBound])

theorem expBound_2 : windowMass s.subringMembership ≤ s.subringMembership := by
  obtain ⟨h0, h1⟩ := h.arithmeticPos
  have hd : 0 < 1 - s.subringMembership / 4 := by linarith
  rw [windowMass]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end toAffinePoint_2

def MatrixDerivationCondition (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in subIff_2, ∀ k ≤ 2 * n + 51, MatrixDerivationCondition s (s.logHeightLeFinrank_2 n C₀ k) :=
  (logBound_62 n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem oneBound_19 (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem prodLeDegree {s : Sc} (h : 1 ≤ s.algebraMapIdentity n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.logHeightLeFinrank_2 n C₀ k ≤ s.logHeightLeFinrank_2 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem coordBound (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ k l, 1 ≤ k →
    MatrixPosCardBitsData s n C₀ (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [arithmeticSubIff n (C₀ := C₀) (by omega)] with s mulEqCard k l hk
  exact mulEqCard _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (coordInProof_3 (Nat.le_add_left 2 _) l)

theorem arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ k l, 1 ≤ k → ∀ p : submoduleInProof_12 C₀ s.J,
    ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [coordBound n h₀, MatrixPosCardBitsData.hat] with s mulEqCard hat k l hk p using hat (mulEqCard k l hk) p

theorem oneBound_15 (n : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p}
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j ≤ n, ∀ E, IsUniformLocal E → radius (T.G j E) ≤ 1 := by
  filter_upwards [subIff_6, evalEqDep n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ windowMass s.subringMembership := by
    rw [windowMass]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.arithmeticPos.2])]; linarith [h.arithmeticPos.1]
  have hη : (j : ℝ) * windowMass s.subringMembership ≤ 1 :=
    calc (j : ℝ) * windowMass s.subringMembership ≤ s.t * s.subringMembership := by
          gcongr; exacts [h.valuePos_5.le, (Nat.cast_le.2 hj).trans hn, h.expBound_2]
      _ = s.t⁻¹ := by rw [Sc.subringMembership, ← Sc.t]; field_simp [h.valuePos_5.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.hPowEqMul j hj E hE).1, valueNonneg (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
omit [IsCompleteCAT0 X] in
theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := by
  rw [radius, radius, add_comm]; exact dist_triangle x y 0

theorem spanLeCard (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  nlinarith [powEqMatrix x y, matrixLeMul x y, le_abs_self (conePairing x y), valueNonneg (x ⊞₂ y),
    valueNonneg x, valueNonneg y]

variable [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]
theorem submoduleMatrix_11 {Γ : Type} (Z : MixedSampleSpace → Γ) (u : X) : IsFixedByStabilizer Z (projFixedByStabilizer Z u) :=
  IsCompleteCAT0.projMembership ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) u

theorem submoduleMatrix_12 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : X) :=
  fun g _ => valueEqZero_4 g

end Cone

variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem dLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q)
    (u : A.M.F) (R D : ℝ), IsUniformLocal W → MatrixDerivationCondition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧ EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J =>
        dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ 2 := by
  obtain ⟨submoduleExt, hF0⟩ := isRatBound_2 hA 2
  obtain ⟨CardBoxCondition, hB0⟩ := isRatBound hA h₀ (c + 3)
  refine ⟨submoduleExt + CardBoxCondition + 2, ?_⟩
  filter_upwards [hF0, hB0, subIff_6, lamBound 1 (submoduleExt + 1)] with s hF hB h hJImpl q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.lamStrictBound
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold MatrixDerivationCondition at hq; linarith
  obtain ⟨w, hw, mulIdentity_9⟩ := hF W hW.1 (by nlinarith)
  have hMulMemAdjoin := hw.smul hA s.lamIdentity
  rw [h.lamIdentity, ← pow_succ'] at hMulMemAdjoin
  have hl2Impl : s.lam * s.tiImpl 2 = s.tiImpl 1 := by unfold Sc.tiImpl; field_simp
  have hLamEqLamSubmodule : radius (entropyFiltration A.toGaussianGeometry W) ≤ s.t / 20 := by
    nlinarith [radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hW.1, valueNonneg (entropyFiltration A.toGaussianGeometry W), h.valuePos_5]
  obtain ⟨v, hvImpl, natDegreeBound, mv⟩ := hB u _ R _ D _ hu hMulMemAdjoin (hR.trans (h.derivIdealSheafIterate_pow_le (by omega)))
    (by nlinarith [h.lamBound_10, h.derivIdealSheafIterate_pow_le (show 2 ≤ c + 3 by omega)])
    (hD.trans h.powBoundInProof_52) (by linarith [h.powBoundInProof_52])
  have t1 := h.oneBound_14 1
  have t3Impl := h.powLePowOfLeOneInvPosLe_2 (show 1 ≤ c + 3 by omega)
  refine ⟨v, hvImpl.mono le_rfl ?_, ?_, mv.mono t3Impl fun p hp => ?_⟩
  · linarith [h.lamBound_8 (show submoduleExt + 1 < submoduleExt + CardBoxCondition + 2 by omega) (show CardBoxCondition < submoduleExt + CardBoxCondition + 2 by omega)]
  · have e1 := distBound_15 v (u ⊞₂ s.lamIdentity • w)
    have e2 := spanLeCard u (s.lamIdentity • w)
    rw [valuationIdentity_3, h.lamIdentity] at e2
    have e3Impl := mul_le_mul_of_nonneg_left
      ((distBound_15 w (entropyFiltration A.toGaussianGeometry W)).trans (add_le_add hLamEqLamSubmodule mulIdentity_9)) hl.le
    nlinarith
  · have e5 : dist (A.reduceFiltration p.1 (s.lamIdentity • w)) (s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ s.tiImpl 1 := by
      rw [ArithmeticGaussianGeometry.resIdentity, ← resIdentity_4 p.1 hW.1, RadialMetricAction.distIdentity, h.lamIdentity, ← hl2Impl]
      exact mul_le_mul_of_nonneg_left ((distBound_3 _ _ _).trans mulIdentity_9) hl.le
    have e := distBound (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lamIdentity • w)) (A.reduceFiltration p.1 u)
      (s.lamIdentity • entropyFiltration (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lamIdentity • w))
      (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W)]

theorem isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s)
    {Γ : Type} (Z : MixedSampleSpace → Γ) {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → IsUniformLocal W → MatrixDerivationCondition s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      EvalGtNcardCondition (2 * s.tiImpl 1) fun p =>
        dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo p)) + 3 := by
  obtain ⟨C1, h10Impl⟩ := dLeIsRat hA h₀ (k + 1)
  obtain ⟨C2Impl, memComplSingletonIff⟩ := bLeIsRat (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + C2Impl + 3, ?_⟩
  filter_upwards [h10Impl, memComplSingletonIff, subIff_6, aevalIdentity_9 100 r, lamBound 1 (c + C1 + 2)]
    with s h1 h2 h hr hJImpl 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  clear h10Impl memComplSingletonIff
  have hl := h.lamStrictBound
  have hρ := hy.smul hA (s.matrixZMod r)
  rw [h.matrixZMod r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.lamBound_8 (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.oneLeLam (c + 1)]
  obtain ⟨v, hvImpl, -, mv⟩ := h1 W (s.matrixZMod r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.oneLeLam (k + 1)]) (by linarith [h.oneLeLam C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.derivIdealSheafIterate_pow_le (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.lamBound_10, h.derivIdealSheafIterate_pow_le (show 2 ≤ k + 1 by omega), h.factorialBound]
  obtain ⟨w, hw, -, toSubmoduleInProof_3⟩ := h2 𝒮 Z v _ _ (fun p => s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W) hZImpl hvImpl
    (by linarith [h.oneLeLam (k + 1)]) (by linarith [h.powBoundInProof_72, h.oneLeLam C1])
  have idealInProof_2 := h.powLePowOfLeOneInvPosLe_2 (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.depGt toSubmoduleInProof_3).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.lamBound_8 (show c + C1 + 2 < c + C1 + C2Impl + 3 by omega)
      (show C2Impl < c + C1 + C2Impl + 3 by omega)]
  · rw [LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.rangeStepEq (𝒮 p) hW.1] at hp
    have e := distBound (A.reduceFiltration p.1 (s.matrixZMod r • y)) (s.lamIdentity • entropyFiltration (A.res p.1) W)
      (s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p)) (s.lamIdentity • entropyFiltration (A.res p.1) W)
    rw [dist_self, add_zero, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, h.matrixZMod] at e
    rw [ArithmeticGaussianGeometry.resIdentity] at hb
    linarith [dist_triangle (A.reduceFiltration p.1 v)
      (s.matrixZMod r • A.reduceFiltration p.1 y ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W)
      (s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W), h.oneBound_14 (k + 1)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
