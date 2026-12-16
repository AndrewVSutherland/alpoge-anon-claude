module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.UnipotentAveraging.IsRatGtDist
public import P.ResidueGeometry.UnipotentAveraging.OneBound
public import P.ResidueGeometry.ResidueFamilies.SubmoduleMatrixLeLam
public import P.ResidueGeometry.ScaleRegimes.PolynomialIffLeLam
public import P.ResidueGeometry.UnipotentAveraging.SubIffFamCondition
public import P.ResidueGeometry.UnipotentAveraging.AckMembership

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.Arithmetic.AbsoluteValueCastCondition.filterUpwardsIsRat (a : ℕ) : Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition_3 d n C₀ 0 a 0 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcardCondition.filterCondition (hs.valuePos_4 a).le fun p E hE => ?_⟩
  have red : A.reduceFiltration p.1 0 = 0 := iffDistEqZeroDistIdentity.1 ((resIdentity_2 p.1 0).2.trans valueEqZero_8)
  beta_reduce
  rw [red, (𝒮 p).T.valueEqZero_21 E hE.1, LamDenseIsDenseLamData.valueEqZero_31, dist_self]
  exact (hs.valuePos_4 a).le
include h₀
theorem _root_.Arithmetic.AbsoluteValueCastCondition.famZMod_3 {j a c : ℕ} (h : Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition_3 d n C₀ j a c)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ 𝒮 : FamImpl A n C₀ s,
    ∃ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) := by
  filter_upwards [h,
    Arithmetic.AbsoluteValueCastCondition.coordBound n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBound _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (insert (coordIndex (s.logHeightLeFinrank_2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jStrictBound (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.Arithmetic.AbsoluteValueCastCondition.subIffFam
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_4 n h₀,
    Arithmetic.AbsoluteValueCastCondition.oneBound_15 n,
    Arithmetic.AbsoluteValueCastCondition.valuePos_13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcardCondition.jLeFinrank lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBound_15 (A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))
  rw [(resIdentity_2 p.1 G).2, (LamDenseIsDenseLamData.coneIdentityMatrixIdentityEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.Arithmetic.AbsoluteValueCastCondition.submoduleMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic : 36 * k + 183 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) (hAddLeArithmetic_3 : c + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatrixDerivationCondition s q → MatrixDerivationCondition s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, IsFixedByStabilizer (pairVariables B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (projFixedByStabilizer B.X w) ≤ s.tiImpl 2 ∧
      radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcardCondition (s.tiImpl 1) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) + 20
        let u := countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e ∧ radius (polynomialIff u) ≤ e ∧ radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e) := by
  obtain ⟨C₁, hArithmetic_2, hQ⟩ := Arithmetic.AbsoluteValueCastCondition.submoduleMatrixLeLam (n := n) hA h₀ k (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    hQ,
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 c (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))] with s hs hQ hJImpl 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  clear hAddLeArithmetic hAddLeArithmetic_3 hArithmetic_2
  unfold MatrixDerivationCondition at sq sq'
  have ht := hs.valuePos_5
  obtain ⟨w, hw, isOpenMemTarget, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, isOpenMemTarget.trans (hs.powLePowOfLeOneInvPosLe_2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLePowOfLeOneInvPosLe_2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le hk, hs.oneLeLam k]
  · linarith [hs.lamBound_7 (show c < c + C₁ + 1 by omega), hs.lamBound_7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBound]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.ackMembership (a' : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : 3 * a' + 9 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) →
    ∃ y, MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erImpl a') ∧ radius y ≤ s.t * s.lam)) := by
  obtain ⟨a₁, hArithmetic_2, hloc⟩ := Arithmetic.AbsoluteValueCastCondition.distLePolynomialIff n h₀ (a' + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨C₁, hArithmeticLogBound, prodMulDistribHprod⟩ := Arithmetic.AbsoluteValueCastCondition.dLeIsRat hA h₀ 2 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticMvPolynomial, hQ⟩ := Arithmetic.AbsoluteValueCastCondition.submoduleMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    hloc,
    prodMulDistribHprod,
    hQ,
    Arithmetic.AbsoluteValueCastCondition.arithmeticBound_2 n h₀,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_4 n h₀,
    Arithmetic.AbsoluteValueCastCondition.subIffFam (A := A) (n := n) h₀,
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 (c + 1) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.mulBoundInProof_7 1 (a' + 1) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJImpl one tiImpl 𝒮 j hj B G hG
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound hArithmeticMvPolynomial
  set ε := s.erImpl (a₁ + a' + 2)
  have hl := hs.lamStrictBound
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow_10]
  have hl1Impl : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.leAddLeftLamIdentityLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamIdentity
  rw [hs.lamIdentity, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (coordInProof_3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
    (by linarith [hs.lamBound_10]) (by linarith)
  have hOneBoundIdentity_2 := sqrtLog_7 𝒮 j hj.le _ _ _ G (oneBound_19 n j) (by linarith [hs.mulLeOne_2 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [valuationIdentity_3, hs.lamIdentity] at hCoordSmall
  choose valueNonpos fix isOpenMemTarget sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, hCardIdentity_43, hValueNonposSmall⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leAddLeftLamIdentityLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBound_8 (by omega) (by omega)))
    (by linarith [hs.lamBound_10, hs.factorialBound]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((hRedEqVerts.depGt hG.lift).depGt hValueNonposSmall).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.factorialBound]⟩
  · linarith [hs.addBound_26 a', hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valuePos_4 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.naturalInProof_2 (oneBound_19 n j) p
  have hz₀ : dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := isOpenMemTarget p E hE
    rw [← (𝒮 p).distIdentity_8, boxMidIdentityEq, LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.isometryDistEqEq,
      LamDenseIsDenseLamData.rangeStepEq _ (coordInProof_3 hq _).1, dist_comm] at h₁
    have h₂ := distBound (A.reduceFiltration p.1 (s.lamIdentity • G)) (s.lamIdentity • entropyFiltration (A.res p.1) B.X) (s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))
      (s.lamIdentity • entropyFiltration (A.res p.1) B.X)
    rw [dist_self, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.lamIdentity, ← ArithmeticGaussianGeometry.resIdentity] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 (s.lamIdentity • G) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) B.X)
      (s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) B.X) ((𝒮 p).evalEqZero_2 (valueNonpos p))]
  have hMulLeMulOfNonnegRightIdentity_4 := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeMulOfNonnegRightIdentity_3 := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hl.le
  have range : StepCondition y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
