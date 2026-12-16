module
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.UnipotentAveraging.OneBound
public import P.ResidueGeometry.ResidueFamilies.SubmoduleMatrixLeLam
public import P.ResidueGeometry.ResidueFamilies.SumLeData
public import P.ResidueGeometry.ScaleRegimes.AddNeLog
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
namespace toAffinePoint_2
variable {s : Sc} (h : toAffinePoint_2 s)
include h
end toAffinePoint_2
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ k ≤ 2 * n + 51, MatrixDerivationCondition s (s.logHeightLeFinrank_2 n C₀ k) :=
  Arithmetic.AbsoluteValueCastCondition.logBound_62 n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.Arithmetic.AbsoluteValueCastCondition.coordBound (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ k l, 1 ≤ k →
    MatrixPosCardBitsData s n C₀ (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff n (C₀ := C₀) (by omega),
    Arithmetic.AbsoluteValueCastCondition.oneBound_31 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDegree hb hk)) (coordInProof_3 (s.leAddLeftLamIdentityLe n C₀ k) l)
  simp [Sc.logHeightLeFinrank_2]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ k l, 1 ≤ k → ∀ p : submoduleInProof_12 C₀ s.J,
    ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.coordBound n h₀,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_6] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
theorem _root_.Arithmetic.AbsoluteValueCastCondition.oneBound_15 (n : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p}
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j ≤ n, ∀ E, IsUniformLocal E → radius (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    Arithmetic.AbsoluteValueCastCondition.powBoundInProof_19 n 0 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring_2 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valueNonneg _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * windowMass s.subringMembership ≤ j * s.erImpl 2 := mul_le_mul_of_nonneg_left hs.expBound_2 (Nat.cast_nonneg _)
    _ ≤ n * s.erImpl 1 := mul_le_mul hj' (hs.powLePowOfLeOneInvPosLe one_le_two) (hs.valuePos_4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erImpl] using hn
section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
variable [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]
end Cone
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.AbsoluteValueCastCondition.dLeIsRat (c : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic : 3 * c + 10 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q) (u : A.M.F) (R D : ℝ),
    IsUniformLocal W → MatrixDerivationCondition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, hArithmetic_2, hF⟩ := Arithmetic.AbsoluteValueCastCondition.isRatBound_2 hA 1 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, prodMulDistribHprod⟩ := Arithmetic.AbsoluteValueCastCondition.isRatBound hA h₀ (c + 2) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    hF,
    prodMulDistribHprod,
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 (C₁ + 1) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))] with s hs hF prodMulDistribHprod hJImpl q _ W u R D hW hq hu hR hD
  clear hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valueNonneg_20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamIdentity
  rw [hs.lamIdentity, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBound
  have ht := hs.valuePos_5
  obtain ⟨v, hvImpl, isOpenMemTarget, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivIdealSheafIterate_pow_le (by omega)))
    (by linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBoundInProof_52)) (by linarith [hs.powBoundInProof_52])
  refine ⟨v, hvImpl.mono le_rfl ?_, ?_, red.mono (hs.powLePowOfLeOneInvPosLe_2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBound_8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entropyFiltration A.toGaussianGeometry W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [radius_sq_entropyFiltration_eq_entropy hW.1]; linarith) (by positivity) |>.2
    have hLamIdentityEqBy : radius (s.lamIdentity • F) ≤ s.lam * (s.t / 20 + s.tiImpl 1) := by
      rw [valuationIdentity_3, hs.lamIdentity]
      gcongr
      linarith [distBound_15 F (entropyFiltration A.toGaussianGeometry W)]
    linarith [distBound_15 v (u ⊞₂ s.lamIdentity • F), spanLeCard u (s.lamIdentity • F), hs.oneBound_14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFiltration p.1 (s.lamIdentity • F)) (s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ 1 := by
      rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.lamIdentity, ← resIdentity_4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBound_3 p.1 _ _).trans hDifferentiableAt
    have := distBound (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lamIdentity • F)) (A.reduceFiltration p.1 u) (s.lamIdentity • entropyFiltration (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lamIdentity • F))
      (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W), hs.oneBound_14 (c + 2)]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : r + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) (hAddLeArithmetic : 30 * k + 79 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) (hAddLeArithmetic_3 : c + 3 * k + 17 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {Γ : Type} (Z : MixedSampleSpace → Γ)
    {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → IsUniformLocal W → MatrixDerivationCondition s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcardCondition (2 * s.tiImpl 1) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo p)) + 3) := by
  obtain ⟨C₁, hArithmetic_2, prodMulDistribHprod⟩ := Arithmetic.AbsoluteValueCastCondition.dLeIsRat hA h₀ (k + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, hproj⟩ := Arithmetic.AbsoluteValueCastCondition.bLeIsRat (n := n) hA h₀ (k + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    prodMulDistribHprod,
    hproj,
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 4 r (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 (c + C₁ + 2) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s hs prodMulDistribHprod hproj hr hJImpl 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  clear hAddLeArithmetic_2 hAddLeArithmetic hAddLeArithmetic_3 hArithmetic_2 hArithmeticLogBound
  have aevalInProof_88 := hy.smul hA (s.matrixZMod r)
  rw [hs.matrixZMod] at aevalInProof_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBound m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ k + 1 by omega), hs.lamBound_7 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hFinrankIdentity : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivIdealSheafIterate_pow_le (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBound_7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivIdealSheafIterate_pow_le (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBound (pow_pos hs.valuePos_5 2)
  obtain ⟨v, hvImpl, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalInProof_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W) hZImpl hvImpl (by linarith)
    (by linarith [hs.powBoundInProof_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hFinrankIdentity _).trans (hs.lamBound_8 (by omega) (by omega))
  · linarith [hs.powLePowOfLeOneInvPosLe_2 (show 1 ≤ k + 1 by omega)]
  · have := distBound (A.reduceFiltration p.1 (s.matrixZMod r • y)) (s.lamIdentity • entropyFiltration (A.res p.1) W) (s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p))
      (s.lamIdentity • entropyFiltration (A.res p.1) W)
    rw [dist_self, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.matrixZMod, ← ArithmeticGaussianGeometry.resIdentity] at this
    have hMvPolynomialEqK : (𝒮 p).evalEqZero_2 (s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W) =
        s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W := by
      rw [LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPolynomialEqK] at h₂
    linarith [hp.1, hs.oneBound_14 (k + 1), dist_triangle (A.reduceFiltration p.1 v)
      (A.reduceFiltration p.1 (s.matrixZMod r • y) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W) (s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W)]
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
