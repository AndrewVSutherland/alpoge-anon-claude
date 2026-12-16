module

public import P.RationalPointApproximation.StepIntegrals.PolynomialIffLeLam
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup
import P.RationalPointApproximation.BoxShearEstimates.ExistsSubIffIsRat
import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (MatrixPosCardBitsData dependsOnCoord distBound_2 distBound_23 valuePos_13 matrixConditionIffPolynomialIff)
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixCondition_2 coneIdentity_4 instProperSpaceMatrix setoidKer submoduleCondition polynomialIffIdentity_2)
export _root_.ArithmeticProofFramework.ResidueGeometry (resIdentity_7)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixPosCardBitsData
export _root_.ArithmeticProofFramework.ResidueGeometry.MatrixPosCardBitsData (hat)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixPosCardBitsData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Lift
export _root_.ArithmeticProofFramework.ResidueGeometry.Lift (distBound_27 subgroupInProof_26 bLeIsRat_2 projInProof distBound_59 subgroupInProof_23)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Lift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory (addBound_5)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.EvalGtNcardCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.EvalGtNcardCondition (jLeFinrank mono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.EvalGtNcardCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.submoduleInProof_12
export _root_.ArithmeticProofFramework.ResidueGeometry.submoduleInProof_12 (adjoinIntegralClosure)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.submoduleInProof_12
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

abbrev FamImpl (A : ArithmeticGaussianGeometry) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : submoduleInProof_12 C₀ s.J, LamDenseIsDenseLamData (p := p.1) (A.res p.1) n s.lam s.subringMembership
def RedAlgebraMapMapAlgebraMapOnFunData {s : Sc} (𝒮 : FamImpl A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MixedSampleSpace → ℤ) : Prop :=
  EvalGtNcardCondition ς fun p => ∀ E, FilterPrimesPrimesCondition s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {lam η : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η)
theorem LamDenseIsDenseLamData.distIdentity_8 (x y : S.W.M.F) : dist (S.evalEqZero_2 x) (S.evalEqZero_2 y) = dist x y :=
  (FiniteMassSubmoduleSystem.isometryCone S.φ S.logLeNatAbs).dist_eq x y
theorem LamDenseIsDenseLamData.coneIdentityMatrixEq (x y : S.W.M.F) : S.evalEqZero_2 (x ⊞₂ y) = S.evalEqZero_2 x ⊞₂ S.evalEqZero_2 y :=
  FiniteMassSubmoduleSystem.coneIdentity _ _ x y
theorem LamDenseIsDenseLamData.isometryDistEqEq (c : ℝ≥0) (x : S.W.M.F) : S.evalEqZero_2 (c • x) = c • S.evalEqZero_2 x :=
  FiniteMassSubmoduleSystem.coneIdentity_2 _ _ c x
theorem LamDenseIsDenseLamData.appMapTopEq (g : mixedRenamingGroup) (x : S.W.M.F) : S.evalEqZero_2 (g • x) = g • S.evalEqZero_2 x :=
  S.submoduleLocEq g x
theorem LamDenseIsDenseLamData.submoduleLocEq_3 (a : ℝ≥0) (x : S.W.M.F) : S.evalEqZero_2 (x.truncate a) = (S.evalEqZero_2 x).truncate a :=
  FiniteMassSubmoduleSystem.coneIdentity_6 _ _ a x
theorem LamDenseIsDenseLamData.coneIdentityMatrixIdentityEq (x : S.W.M.F) : (S.evalEqZero_2 x).firstMoment = x.firstMoment ∧ radius (S.evalEqZero_2 x) = radius x :=
  ⟨FiniteMassSubmoduleSystem.coneIdentity_5 _ _ x, coneIdentity_4 _ _ x⟩
theorem LamDenseIsDenseLamData.valueEqZero_31 : S.evalEqZero_2 0 = 0 :=
  FiniteMassSubmoduleSystem.coneEqZero _ _
theorem LamDenseIsDenseLamData.rangeStepEq {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) : S.evalEqZero_2 (entropyFiltration S.W Z) = entropyFiltration submoduleInProof_29 Z :=
  S.hConeEqSubmodule _ (setoidKer h)
theorem LamDenseIsDenseLamData.submoduleIdentity_10 (I : Finset MixedAlphabetIndex) : S.evalEqZero_2 (negCoordinateFiltration S.W I) = negCoordinateFiltration submoduleInProof_29 I :=
  S.hConeEqSubmodule _ (submoduleCondition I)
theorem LamDenseIsDenseLamData.projIdentity_8 (Γ : Subgroup mixedRenamingGroup) [Finite Γ] (x : S.W.M.F) :
    S.evalEqZero_2 (IsCompleteCAT0.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      IsCompleteCAT0.proj {y | ∀ g ∈ Γ, g • y = y} (S.evalEqZero_2 x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : mixedRenamingGroup)⟩
  have : IsIsometricSMul Γ submoduleInProof_29.M.F := ⟨fun g : Γ => isometry_smul _ (g : mixedRenamingGroup)⟩
  have e : ∀ (X : Type) [MulAction mixedRenamingGroup X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← IsCompleteCAT0.univEqProj x, ← IsCompleteCAT0.univEqProj (S.evalEqZero_2 x)]
  refine (IsCompleteCAT0.kMembershipRangeGt _ _ _ (fun _ _ => by positivity) h1
    (FiniteMassSubmoduleSystem.isometryCone S.φ S.logLeNatAbs)).trans ?_
  congr 1
  funext g
  exact S.submoduleLocEq (g : mixedRenamingGroup) x
theorem LamDenseIsDenseLamData.appIncGt {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.evalEqZero_2 (hZImpl p c z s) = hZImpl p c (fun v => S.evalEqZero_2 (z v)) s :=
  (appInProof p hc S.φ S.logLeNatAbs z s).symm
end Inc

namespace RedAlgebraMapMapAlgebraMapOnFunData
variable {s : Sc} {𝒮 : FamImpl A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MixedSampleSpace → ℤ}
theorem mono (h : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renamingInProof_10 : ς ≤ ratMono_2) (he : e ≤ e') :
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ratMono_2 e' y x V :=
  EvalGtNcardCondition.mono h renamingInProof_10 fun _ hp E hE => (hp E hE).trans he
theorem g (h : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : mixedRenamingGroup) :
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e (g • y) x (moveVar g V) :=
  EvalGtNcardCondition.mono h le_rfl fun p hp E hE => by
    have hat : FilterPrimesPrimesCondition s (moveVar g⁻¹ E) V := by simpa only [ShareDistSmulTheory.zIdentity_8] using hE.locInProof (hV.locInProof g) g⁻¹
    rw [← ShareDistSmulTheory.zIdentity_7 g E, ← hx p g _ hat.1, LamDenseIsDenseLamData.appMapTopEq, resIdentity_7, _root_.dist_smul]
    exact hp _ hat
end RedAlgebraMapMapAlgebraMapOnFunData
private theorem submoduleBound_14 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [evalEqDep 1, aevalIdentity_9 (n * (C₀ + 1)) 1, lamBound 1 1, cBound 1] with s ht hl hJImpl hJ1 p
  have hJ0Impl : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem arithmeticSubIff_8 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : MixedSampleSpace → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → MatrixPosCardBitsData s n C₀ V' →
    eventProbability (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V →
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς (e + s.tiImpl c) y x V' := by
  filter_upwards [cBound 4, cLeLam 4, nLeLam (c + 1), submoduleBound_14 n C₀, antitoneStrictBound] with
    s hJImpl hl binEntropyBound card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' hVV' h
  refine EvalGtNcardCondition.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hJImpl
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : FilterPrimesPrimesCondition s E₁ V :=
    ⟨u₁, (ENNRealIsDenseTheory.addBound_5 h₁ hVV' fun ω a b => by simp_all [submoduleInProof_2]).trans (by linarith)⟩
  have F : ShareDistSmulTheory.BinEntropyLogCondition (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.tiImpl c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((binEntropyBound _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.distLeMul_2 (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (ShareDistSmulTheory.powBoundInProof_59 ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E₁)) ((𝒮 p).evalEqZero_2 (x p E)),
    LamDenseIsDenseLamData.distIdentity_8 (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem arithmeticSubIff_3 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : MixedSampleSpace → ℤ), (∀ p E, IsUniformLocal E → IntegrableDoubleFactorialCondition (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).firstMoment = 0) →
    MatrixPosCardBitsData s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς (e + s.tiImpl c) y' x V := by
  filter_upwards [lamBound_2, evalEqDep 100, cLeLam 2, distBound_23 (c + 1), MatrixPosCardBitsData.hat, valuePos_13 h₀,
    antitoneStrictBound] with
    s ⟨_, htlImpl, _⟩ hmarkedImpl hl2Impl clip mulEqCard instProperSpaceMatrix ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV renamingInProof_10 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.tiImpl (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.tiImpl, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have hLamEqBy_2 : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, FilterPrimesPrimesCondition s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e →
      dist (A.reduceFiltration p.1 (y.truncate a).shiftByNegFirstMoment) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e + s.tiImpl (c + 1) ∧
        |(y.truncate a).firstMoment| ≤ e + s.tiImpl (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := distBound_2 (show totalRank ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.reduceFiltration p.1 y).truncate a) ((((𝒮 p).coneIdentityMatrixIdentityEq _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), valueNonneg (x p E)])
    rw [← LamDenseIsDenseLamData.distIdentity_8 (𝒮 p), LamDenseIsDenseLamData.submoduleLocEq_3, dist_comm] at q
    have l := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E))
    rw [Lift.resIdentity_6, ArithmeticGaussianGeometry.resIdentity_10, ← (resIdentity_2 p.1 (y.truncate a)).1, ArithmeticGaussianGeometry.resIdentity_10]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.reduceFiltration p.1 y).truncate a) (((𝒮 p).evalEqZero_2 (x p E)).truncate a) ((𝒮 p).evalEqZero_2 (x p E))]
  obtain ⟨p, hp⟩ := EvalGtNcardCondition.jLeFinrank h renamingInProof_10 instProperSpaceMatrix
  obtain ⟨E, hE⟩ := mulEqCard hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.inlConditionLeDist hA a).mono (by rw [ha]; linarith) le_rfl, EvalGtNcardCondition.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem bLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {Γ : Type} (Z : MixedSampleSpace → Γ)
    (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projFixedByStabilizer Z v) ≤ s.tiImpl c ∧ EvalGtNcardCondition (s.tiImpl c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (existsAnalyticAtMulPos p))) ≤
        dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)) + s.tiImpl c := by
  obtain ⟨C', hC'⟩ := Lift.bLeIsRat_2 hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', cLeLam 1, lamBound_4 3 0 c, antitoneStrictBound] with
    s mean hl t3Impl ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvImpl hR hB
  have := submoduleInProof_12.adjoinIntegralClosure C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.distBound_27 hZImpl v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.distBound_27 hZImpl (existsAnalyticAtMulPos p) (pos (c + 2)))).exists
  have := Lift.subgroupInProof_26 Z I
  obtain ⟨w, hw, d₁, algebraMapGt⟩ :=
    mean (Lift.subgroupInProof_23 Z I) v R B hvImpl (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at t3Impl
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) (projFixedByStabilizer Z v)],
    algebraMapGt.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← LamDenseIsDenseLamData.distIdentity_8 (𝒮 p), LamDenseIsDenseLamData.projIdentity_8] at this
  linarith [Lift.distBound_59 (Lift.subgroupInProof_23 Z I) (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)),
    dist_triangle4 (A.reduceFiltration p.1 w)
    (Lift.projInProof (Lift.subgroupInProof_23 Z I) (A.reduceFiltration p.1 v)) (Lift.projInProof (Lift.subgroupInProof_23 Z I) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)))
    ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (existsAnalyticAtMulPos p)))]
theorem isRelPrimeBind (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (v : A.M.F) (R B : ℝ)
    (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    EvalGtNcardCondition (s.tiImpl c) fun p =>
      radius (polynomialIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)) + s.tiImpl c := by
  obtain ⟨C', hC'⟩ := bLeIsRat hA h₀ (c + 1)
  filter_upwards [hC', cLeLam 1, lamBound_4 2 0 c, antitoneStrictBound] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B existsAnalyticAtMulPos hvImpl hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, algebraMapGt⟩ := op 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvImpl
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [polynomialIffIdentity_2] at d₁ algebraMapGt
  rw [(matrixConditionIffPolynomialIff v).1 (matrixCondition_2 hvImpl.mean)] at d₁
  refine algebraMapGt.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).evalEqZero_2 (polynomialIff (existsAnalyticAtMulPos p))) (A.reduceFiltration p.1 w) 0
  have h2 := (resIdentity_2 p.1 w).2
  rw [← ((𝒮 p).coneIdentityMatrixIdentityEq _).2]
  unfold radius at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem submoduleMatrixLeLam (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, IsFixedByStabilizer (pairVariables B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (projFixedByStabilizer B.X w) ≤ s.tiImpl c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcardCondition (s.tiImpl c) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) + 20
        let u := countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e ∧ radius (polynomialIff u) ≤ e ∧
          radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e := by
  obtain ⟨C₁, powEqDet⟩ := Lift.existsSubIffIsRat hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := bLeIsRat hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [powEqDet, proj, isRelPrimeBind hA h₀ (c + 4), ShareDistSmulTheory.arithmeticSubIff_9 h₀, lamBound_2, cLeLam 23,
    lamBound 1 (C₁ + C₂), cBound 3, lamBound_4 18 0 c, antitoneStrictBound] with
    s powEqDet proj co prime ⟨ht2Impl, htlImpl, _⟩ hl hJLeIsLocalRing idealCondition hCardEqAddMem_2
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at hCardEqAddMem_2 hJLeIsLocalRing
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.tiImpl (c + 4) ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have factorialBound : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) htlImpl 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [finrankEqSubmodule (by omega : c ≤ c + 3), finrankEqSubmodule (by omega : 3 ≤ c + 3)]
  have q1Impl := finrankEqSubmodule (by omega : C₁ ≤ C₁ + C₂)
  have q2Impl := finrankEqSubmodule (by omega : C₂ ≤ C₁ + C₂)
  have BbImpl : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := powEqDet (fun v => B.g (toNNRealSubmodule v) • z) R D B.I (toNNRealSubmodule_3 s.subringMembership s.lam)
    (fun v => hz.g hA _)
    (hR.trans (finrankEqSubmodule (by omega))) hD (by rwa [Lift.logIdentity_7 B hq hq']) (Lift.lamBound_21 (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (submoduleSize B.I) w₀ _ _ (fun p => hZImpl (p.1 : ℕ) (fun v => (toNNRealSubmodule v : ℤ))
    (fun v => B.g (toNNRealSubmodule v) • valueNonpos p) 6 ⊞₂ toNNRealSubmodule_3 s.subringMembership s.lam • negCoordinateFiltration (𝒮 p).W B.I) (submoduleSize_4 B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p))
    ⟨_, dependsOnCoord _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p)) r₂ (by linarith) (by linarith)
  have hMaxEqLeTrans := co 𝒮 (B.g 6 • w) _ _ (fun p => projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p))) (r.g hA _)
    (by linarith) (by linarith)
  have valuationSubringInProof_2 : ∀ (g : mixedRenamingGroup) (u : A.M.F), radius (g • u) = radius u := fun g u => by
    rw [radius, radius, ← _root_.dist_smul g u 0, valueEqZero_4]
  have q3Impl : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) ht2Impl 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (IsCompleteCAT0.distBound_14 ((submoduleMatrixIsClosed B.X).1.projIdentitySmul (submoduleMatrixIsClosed B.X).2) w
      (ShareDistSmulTheory.submoduleMatrix_11 B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.distLeMulNNRealLe (submoduleSize B.I) w₀
    have := Lift.distLeMulNNRealLe B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, valuationSubringInProof_2, Lift.logIdentity_7 B hq hq'] at n₀ this
    unfold radius at *
    linarith [dist_triangle w (projFixedByStabilizer B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (projFixedByStabilizer (submoduleSize B.I) w₀) 0]
  · refine ((((m₀.depGt m₂).depGt m₃).depGt m₄).depGt hMaxEqLeTrans).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.labelMonoGt B hq hq' (prime p) _ (hfix p), LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq,
      LamDenseIsDenseLamData.appIncGt _ (injectiveGtAlgebraicClosure (prime p)), LamDenseIsDenseLamData.submoduleIdentity_10] at h₂
    have := h₀' fun v => (𝒮 p).evalEqZero_2 (B.g (toNNRealSubmodule v) • valueNonpos p)
    simp only [resIdentity_7, LamDenseIsDenseLamData.appMapTopEq, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.reduceFiltration p.1 w), ← LamDenseIsDenseLamData.appMapTopEq, locIdentity_3, smul_inv_smul] at h₃
    dsimp only [Box.submoduleZMod_5] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
