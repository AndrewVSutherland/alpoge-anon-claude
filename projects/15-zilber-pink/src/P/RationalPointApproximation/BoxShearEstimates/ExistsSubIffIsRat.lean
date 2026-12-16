module

public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (existsCharZeroIsAlgClosed)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (logIdentityCardBoundLe iocIdentity lamBound_4 isRatBound subIffLeIsRat resIdentity_14)
export _root_.ArithmeticProofFramework.ResidueGeometry (powEqSubmoduleSize submoduleSize_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (subringMembership)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Lift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem logIdentity_7 : H (submoduleSize B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.valuationIdentity_2 h h'
  have e : H (submoduleSize B.I) = H (pairVariables B.X B.Y) :=
    le_antisymm (logIdentityCardBoundLe u.1 (B.submoduleSize_2 h h').2) (logIdentityCardBoundLe (submoduleSize_4 _).1 (B.submoduleSize_2 h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]
theorem labelMonoGt (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : IsFixedByStabilizer (pairVariables B.X B.Y) z) : countableAlgebraicNumbers θ B z =
    projFixedByStabilizer (submoduleSize B.I) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => B.g (toNNRealSubmodule v) • z) 6 ⊞₂ θ • negCoordinateFiltration W B.I) := by
  have fix : ∀ v, IsFixedByStabilizer (submoduleSize B.I) (B.g (toNNRealSubmodule v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, eyImpl⟩ := Prod.ext_iff.1 ((B.submoduleSize_2 h h').1 ω ω' e)
    change (moveVar _ B.X ω, moveVar _ B.Y ω) = (moveVar _ B.X ω', moveVar _ B.Y ω')
    rw [B.mvPolynomialInl, B.mvPolynomialInl_2]
    simp only [mvPolynomialPolynomial_2, lieLeNorm, show coordVar q B.naturalInProof_3 ω = _ from ex, show coordVar q' B.naturalInProof_2 ω = _ from eyImpl]
  rw [countableAlgebraicNumbers, iocIdentity (B := FamElimInrDepNilData.cardLeMul B.I) (setoidIdentity _) (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) fix 6), FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul,
    one_smul]

end Shadow

theorem distLeMulNNRealLe {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} (Z : MixedSampleSpace → Γ) (u : W.M.F) :
    radius (projFixedByStabilizer Z u) ≤ radius u := by
  have cc := (submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
  have z0 : projFixedByStabilizer Z (0 : W.M.F) = 0 := IsCompleteCAT0.projEqX cc fun g _ => valueEqZero_4 g
  have := (IsCompleteCAT0.lipschitzWithProj cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (projFixedByStabilizer Z u) (projFixedByStabilizer Z 0) ≤ dist u 0 at this
  simpa [radius, z0] using this

theorem lamBound_21 {s : Sc} (h : 0 ≤ s.lam) : (toNNRealSubmodule_3 s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.subringMembership := by unfold Sc.subringMembership; positivity
  rw [toNNRealSubmodule_3, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

theorem existsSubIffIsRat (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MixedAlphabetIndex) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (submoduleSize I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (submoduleSize I)) + 8 ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6 ⊞₂
          θ • negCoordinateFiltration (A.res p.1) I) ≤ ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, powEqDet⟩ := existsArithmeticSubIff hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := subIffLeIsRat hA (c + 2)
  obtain ⟨C₃, box⟩ := isRatBound hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [powEqDet, neg, box, lamBound_2, cLeLam 18, lamBound 2 (C₁ + C₂ + 1), lamBound_4 2 0 c,
    lamBound_4 2 1 c, antitoneStrictBound] with s powEqDet neg box ⟨t2, tendstoGtCoeff, comapSubtype⟩ hLeRflIdentity_15 idealMvPowerSeries_7 ti1 ti2 ⟨_, _, tpos, lamBoundNeg⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.tiImpl (c + 1) ≤ s.tiImpl c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.tiImpl (c + 2) ≤ s.tiImpl c := by simpa using ti2
  have finrankEqSubmodule : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have le1Impl : s.tiImpl c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := finrankEqSubmodule 0 c c.zero_le
  have valueNeZero_6 : (0 : ℝ) ≤ θ := θ.2
  have rationalInProof_7 : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have logLeMul : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) tendstoGtCoeff 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right hLeRflIdentity_15 (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have hLamEqLeSelfPow_7 : 18 ≤ s.lam ^ 4 := hLeRflIdentity_15.trans (le_self_pow₀ (by linarith) (by norm_num))
  have SubmoduleIdealConditionCondition : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul comapSubtype comapSubtype (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := powEqDet y R D hy (hR.trans (finrankEqSubmodule _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have hLamEqBy_4 : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, mulIdentity_9, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left hLamEqLeSelfPow_7 (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [finrankEqSubmodule C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [finrankEqSubmodule (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : radius (negCoordinateFiltration A.toGaussianGeometry I) = √(H (submoduleSize I)) := by
    rw [← (powEqSubmoduleSize (W := A.toGaussianGeometry) I).2, Real.sqrt_sq (valueNonneg _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (negCoordinateFiltration A.toGaussianGeometry I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [distIdentity_4] at nb
  change radius _ ≤ radius (θ • w₂) + radius _ at nb
  change radius w₂ ≤ _ + radius _ at n₂
  change radius w ≤ _ + radius _ at n₀
  rw [valuationIdentity_3] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have univPiFinset : s.tiImpl (c + 4) ≤ s.tiImpl (c + 1) := lamBoundNeg (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.depGt m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      finrankEqSubmodule C₁ (C₁ + C₂ + C₃ + 1) (by omega), finrankEqSubmodule (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      finrankEqSubmodule C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have hMulLeMulOfNonnegLeftIdentity_8 := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) valueNeZero_6
    rw [mul_add] at hMulLeMulOfNonnegLeftIdentity_8
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (submoduleSize I)))]
  · have e1 : dist (A.reduceFiltration p.1 (θ • w₂)) (θ • negCoordinateFiltration (A.res p.1) I) ≤ θ * s.tiImpl (c + 2) := by
      rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, ← resIdentity_14]
      exact mul_le_mul_of_nonneg_left ((distBound_3 _ _ _).trans d₂) valueNeZero_6
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (distBound _ _ _ _)).trans ?_)
    linarith only [k, univPiFinset, ti1, ti2, e2, le1Impl]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Lift
