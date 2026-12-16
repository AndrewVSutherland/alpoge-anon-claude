module

public import P.RationalPointApproximation.StepIntegrals.BoxExport
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.MulIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (BinEntropyLogCondition indepIndepGtEq distBound_17 distBound_57 addIdentity_34 addIdentity_70)
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (submoduleMatrixGt submoduleMatrix_11 submoduleMatrix_7 spanLeCard logBound_37 distBound_12)
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (indepGtMonoEq vIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (polynomialIffMatrixCondition submoduleMatrixIsClosed distLeLamSubmodule submoduleMatrix_35 distBound_25 isRatLeSqrt)
export _root_.ArithmeticProofFramework.ResidueGeometry (monoSubsetUnionRightEq polynomialIff projMonoEq distBoundUIdentityEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (H)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ENNRealIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ Δ : Type}

namespace ShareDistSmulTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
section PrimeNeZeroCondition
variable {m : ℕ} [NeZero m] {E₁ E₂ : MixedSampleSpace → ZMod m}

omit [NeZero m] in
theorem shiftZMod_2 {Z : MixedSampleSpace → Δ} (h₁ : IsDeterminedBy E₁ Z) (h₂ : IsDeterminedBy E₂ Z) (s : ℤ) :
    IsDeterminedBy (isHomogeneousMemAlgebraMap E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [isHomogeneousMemAlgebraMap, h₁ ω ω' h, h₂ ω ω' h]

theorem shiftZMod (h : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) : IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact ExportDependsOnTheory.submoduleIndep h e

omit [NeZero m] in
theorem indepInProof_11 {Z : MixedSampleSpace → Δ} (h : Indep (pairVariables E₁ E₂) Z) (s : ℤ) :
    Indep (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) Z :=
  h.mono (zInProof (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) s) (submoduleInjective_2 _ _)) (submoduleInjectiveSubmodule Z)

omit [NeZero m] in
theorem addIdentity_87 (V₁ V₂ : MixedSampleSpace → ZMod m) (s : ℤ) : isHomogeneousMemAlgebraMap (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + isHomogeneousMemAlgebraMap V₁ V₂ s ω := by
  funext ω
  simp only [isHomogeneousMemAlgebraMap]
  ring

omit [NeZero m] in
theorem locIdentity_7 (g : mixedRenamingGroup) (s : ℤ) : moveVar g (isHomogeneousMemAlgebraMap E₁ E₂ s) = isHomogeneousMemAlgebraMap (moveVar g E₁) (moveVar g E₂) s := rfl

end PrimeNeZeroCondition

abbrev isDenseSubmodule (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := aevalEqRange W θ (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem submoduleLoc {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (θ : ℝ≥0) :
    IsFixedByStabilizer Z (isDenseSubmodule θ y) :=
  submoduleMatrix_35 hZImpl (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6) θ

theorem submoduleLocGt {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v))
    (θ : ℝ≥0) (g : mixedRenamingGroup) : g • isDenseSubmodule θ y = isDenseSubmodule θ fun v => g • y v := by
  rw [isDenseSubmodule, monoSubsetUnionRightEq g ((injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6).impMono hZImpl), appActGt (injectiveGtAlgebraicClosure hp)]

theorem distBound_42 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, IsFixedByStabilizer Z (y v)) (hy' : ∀ v, IsFixedByStabilizer Z' (y' v)) (θ : ℝ≥0) :
    dist (isDenseSubmodule θ y) (isDenseSubmodule θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (distBound_25 ((injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6).impMono hZImpl) ((injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy' 6).impMono hZ')
    θ).trans (distBound_19 p (injectiveGtAlgebraicClosure hp) y y' 6)

theorem distBound_92 {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v))
    (θ : ℝ≥0) (g : mixedRenamingGroup) : dist (g • isDenseSubmodule θ y) (isDenseSubmodule θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [submoduleLocGt hp hZImpl hy]
  exact distBound_42 hp (hZImpl.locInProof g) hZImpl (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem exactsDiffHj [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η} {j : ℕ} (hj : j < n)
    {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    IsCenteredEquivariant r ∧ Le r (entropyFiltration W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.eqvReflInd j hj, T.valuationLeOne_2 j hj⟩, ⟨T.eqvReflSubmoduleMatrix (j + 1) hj, T.diffHj (j + 1) hj⟩]

end ShareDistSmulTheory
open ShareDistSmulTheory

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η}
theorem lamToNNReal (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    {Z : MixedSampleSpace → Δ} (hi : Indep (pairVariables E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (σ : mixedRenamingGroup)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • T.G j E₂
    let spanUniv_3 := aevalEqRange W (toNNRealSubmodule_3 η lam) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6)
    let Φ := T.q j (isHomogeneousMemAlgebraMap E₁ E₂ 6) ⊞₂ hiN η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ spanUniv_3)) (Φ ⊞₂ spanUniv_3) ≤
      δ + 2 * √(2 * (∑ v, radius (x v) + toNNRealSubmodule_3 η lam * √(H (pairVariables E₁ E₂))) * radius (polynomialIff spanUniv_3)) := by
  intro x spanUniv_3 Φ hδ
  obtain ⟨hN, hCutEqMin, hsplit⟩ := T.toNNRealSubmodule_4 j hj r hr E₁ E₂ hE
  have hinj := injectiveGtAlgebraicClosure hp
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have fx : ∀ v, IsFixedByStabilizer (pairVariables E₁ E₂) (x v) := fun v =>
    submoduleMatrixGt (submoduleMatrix_7 (((exactsDiffHj hj hr).1.eqv.aevalEqU (indepIff.1 (shiftZMod hE _)).1).mono
      (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) _)) _)
      (submoduleMatrix_7 ((hG.eqv.aevalEqU (indepIff.1 hE).2.1).mono (submoduleInjective_2 _ _)) _)
  have primeInProof := injectiveAlgebraicClosure hinj fx 6
  have xEqZero := injectiveAlgebraicClosure hinj hy 6
  set w := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6 ⊞₂ hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6 with hw
  have submoduleInProof_37 : IsFixedByStabilizer (pairVariables (pairVariables E₁ E₂) Z) w :=
    submoduleMatrixGt (primeInProof.mono (submoduleInjective _ _)) (xEqZero.mono (submoduleInjective_2 _ _))
  have hloc := hi.1.evalEqZero hi.2.1
  obtain ⟨hSupportEqSumLeCardNsmul, primrecGtUnpair, powDivisibility⟩ := indepIff.1 (shiftZMod hE 6)
  have hΦ : IsPolarToInvariants Φ := (polynomialIffMatrixCondition powDivisibility ((T.hLtInProof_2 j hj).isCentered _ hSupportEqSumLeCardNsmul) ((T.hLtInProof_2 j hj).eqv.aevalEqU hSupportEqSumLeCardNsmul)
    (submoduleMatrix_7 (hG.eqv.aevalEqU primrecGtUnpair) _)).2 ((hG.isCentered _ primrecGtUnpair).smul _)
  have hcb := distLeLamSubmodule hE hi primeInProof xEqZero (toNNRealSubmodule_3 η lam) hN (hCutEqMin ▸ hΦ)
  rw [hCutEqMin] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (sumBound_9 p hinj x 6) le_rfl) zero_le_two)
    (valueNonneg _))))
  set padicIntDistinct := aevalEqRange W (toNNRealSubmodule_3 η lam) w with algebraMapInProof_149
  have hσ : dist (σ • padicIntDistinct) padicIntDistinct ≤ δ := by
    rw [algebraMapInProof_149, monoSubsetUnionRightEq σ (submoduleInProof_37.impMono hloc)]
    refine (distBound_25 ((submoduleInProof_37.smul σ).impMono (hloc.locInProof σ)) (submoduleInProof_37.impMono hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, appActGt hinj]
    exact (distBound_19 p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ spanUniv_3)) (σ • padicIntDistinct) padicIntDistinct (Φ ⊞₂ spanUniv_3)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ spanUniv_3)] at h4
  linarith

namespace ShareDistSmulTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
structure SubringLamCondition (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  valueNonneg_39 : 0 ≤ lam
  mvPolynomialAeval_16 : 0 ≤ η
  arithmeticPos : η ≤ 1
  binEntropyBound : BinEntropyLogCondition (ZMod m) τ κ
  normLeN : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace SubringLamCondition
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : SubringLamCondition m lam η τ κ ℓ)
include h
theorem lamIdentity_12 : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.valueNonneg_39

theorem lamIdentity_5 : (toNNRealSubmodule_3 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.valueNonneg_39 (by linarith [h.arithmeticPos]))

theorem lamIdentity_26 : (hiN η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.valueNonneg_39 (by linarith [h.mvPolynomialAeval_16]))

theorem valueNonneg_49 : 0 ≤ κ := le_trans (by positivity) h.binEntropyBound.2

theorem lamBound_5 : (hiN η lam : ℝ) ≤ 2 * lam := by
  rw [h.lamIdentity_26]; nlinarith [h.valueNonneg_39, h.arithmeticPos]

theorem lamBound_18 : (toNNRealSubmodule_3 η lam : ℝ) ≤ 2 * lam := by
  rw [h.lamIdentity_5]; nlinarith [h.valueNonneg_39, h.mvPolynomialAeval_16]

theorem lamIdentity_15 : toNNRealSubmodule_3 η lam + hiN η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.lamIdentity_5, h.lamIdentity_26, h.lamIdentity_12]; ring)

end SubringLamCondition

variable {τ κ ℓ : ℝ} (ok : SubringLamCondition (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem distLeLam_6 {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : MixedSampleSpace → ZMod (p ^ n)} (hA : IsUniformLocal (pairVariables A₁ A₂)) {Z : MixedSampleSpace → Δ}
    (hi : Indep (pairVariables A₁ A₂) Z) (hD : IsUniformLocal D) (extInProof_22 : IsDeterminedBy D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, IsFixedByStabilizer Z (c v)) (σ : mixedRenamingGroup) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ c v))
      (lam.toNNReal • r (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ c v) ≤ δ)
    {spanUniv_3 : W.M.F} (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : radius (polynomialIff spanUniv_3) ≤ π) :
    dist (σ • ((T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ spanUniv_3))
      ((T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ spanUniv_3) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have hrn := exactsDiffHj hj hr
  have mvPolynomialLam := submoduleMatrix_7 ((hG.eqv.aevalEqU hD).mono extInProof_22) lam.toNNReal
  have key := lamToNNReal (δ := 3 * δ) hp hj hr hA hi (fun v => submoduleMatrixGt (hc v) mvPolynomialLam) σ
  dsimp only at key
  subst hysImpl
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.normLeN
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, powMemMem, -⟩ := indepIff.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨affineInProof, -, hIndepEqMono_4⟩ := indepIff.1 (shiftZMod hA (toNNRealSubmodule v))
    rw [indepIndepGtEq hIndepEqMono_4 (indepInProof_11 hi _) ((hrn.1.isCentered _ affineInProof).smul _) (submoduleMatrix_7 (hrn.1.eqv.aevalEqU affineInProof) _)
      ((hG.isCentered _ powMemMem).smul _) (submoduleMatrix_7 (hG.eqv.aevalEqU powMemMem) _) (hc v) mvPolynomialLam, isometrySmulLipschitzWithEq]
    refine (distBound _ _ _ _).trans ?_
    rw [← boxIdentity, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, IsUniformLocal L → IsUniformLocal E →
      radius (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E affineInProof subInProof_14 => by
    have a1 := mul_le_mul_of_nonneg_left ((logBound_37 hrn.1 hrn.2 affineInProof).trans ok.normLeN) ok.valueNonneg_39
    have a2 := mul_le_mul_of_nonneg_left ((logBound_37 hG (T.diffHj j hj.le) subInProof_14).trans ok.normLeN)
      ok.valueNonneg_39
    refine (spanLeCard _ _).trans ?_
    rw [valuationIdentity_3, valuationIdentity_3, ok.lamIdentity_12]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (indepIff.1 (shiftZMod hA (toNNRealSubmodule v))).1 powMemMem).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (pairVariables A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [IsUniformLocal.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.normLeN).2]⟩
  have hθ := mul_le_mul ok.lamBound_18 hH (Real.sqrt_nonneg _) (by linarith [ok.valueNonneg_39])
  have hValueNeZero := (valueNonneg _).trans hπ
  have h9Impl := mul_le_mul (add_le_add hS hθ) hπ (valueNonneg _) (by nlinarith [ok.valueNonneg_39])
  nlinarith [ok.valueNonneg_39, mul_nonneg (mul_nonneg ok.valueNonneg_39 hℓ) hValueNeZero]

theorem lamSpanUniv {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : MixedSampleSpace → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hD : IsUniformLocal D) (extInProof_22 : IsDeterminedBy D Z)
    (eqvInProof_56 : IsDeterminedBy V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, IsFixedByStabilizer Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, IsUniformLocal L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + isHomogeneousMemAlgebraMap V D (toNNRealSubmodule v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {spanUniv_3 : W.M.F} (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : radius (polynomialIff spanUniv_3) ≤ π) {C : MixedSampleSpace → Γ} (hC : IsDeterminedBy C Z) {f : Γ → ZMod (p ^ n)}
    (hf : eventProbability (fun ω => isHomogeneousMemAlgebraMap V D 6 ω ≠ f (C ω)) ≤ τ) :
    IndepDistCondition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (projFixedByStabilizer C spanUniv_3) := by
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have hNatDegreeBound := T.hLtInProof_2 j hj
  obtain ⟨A, hYMembership, hAZ⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) hZImpl
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : IsUniformLocal (pairVariables A₁ A₂) := hYMembership
  have hi : Indep (pairVariables A₁ A₂) Z := hAZ
  obtain ⟨σ, h₁, h₂, hLocEqZ⟩ := addIdentity_70 hA hi eqvInProof_56 extInProof_22
  have hL : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ s) = fun ω => isHomogeneousMemAlgebraMap A₁ A₂ s ω + isHomogeneousMemAlgebraMap V D s ω := fun s => by
    rw [locIdentity_7, h₁, h₂, addIdentity_87]
  have mvPolynomialLam := submoduleMatrix_7 ((hG.eqv.aevalEqU hD).mono extInProof_22) lam.toNNReal
  have hSpanUnivEqSubmoduleLoc : IsFixedByStabilizer Z spanUniv_3 := hysImpl ▸ submoduleLoc hp hZImpl (fun v => submoduleMatrixGt (hc v) mvPolynomialLam) _
  obtain ⟨-, hIndepIffIdentity_3, -⟩ := indepIff.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [isometrySmulLipschitzWithEq, hG.eqv σ A₂ hIndepIffIdentity_3, hG.eqv σ D hD, h₂, vIdentity hLocEqZ extInProof_22]
    exact T.hLe_15 j hj.le A₂ D (indepIff.2 ⟨hIndepIffIdentity_3, hD, hi.mono (submoduleInjective_2 _ _) extInProof_22⟩)
  have hW := distLeLam_6 ok hp hj hr hA hi hD extInProof_22 hc σ flat (fun v => by
    obtain ⟨affineInProof, -, -⟩ := indepIff.1 (shiftZMod hA (toNNRealSubmodule v))
    rw [isometrySmulLipschitzWithEq, smul_comm σ lam.toNNReal, (exactsDiffHj hj hr).1.eqv σ _ affineInProof, hL, hc v σ hLocEqZ]
    exact move v _ affineInProof ((indepInProof_11 hi _).mono (submoduleInjective _ _) (submoduleInjectiveSubmodule Z))) hysImpl hπ
  obtain ⟨hSupportEqSumLeCardNsmul, primrecGtUnpair, powDivisibility⟩ := indepIff.1 (shiftZMod hA 6)
  have iZ := (indepInProof_11 hi 6).mono (submoduleInjective _ _) (submoduleInjectiveSubmodule Z)
  have fVImpl := shiftZMod_2 eqvInProof_56 extInProof_22 6
  set P := pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) Z
  have mvPolynomialPowerSeries : IsDeterminedBy (moveVar σ P) P ∧ IsDeterminedBy P (moveVar σ P) := by
    change IsDeterminedBy (pairVariables (moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ 6)) (moveVar σ Z)) P ∧
      IsDeterminedBy P (pairVariables (moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ 6)) (moveVar σ Z))
    rw [hL, hLocEqZ]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, pairVariables, Prod.mk.injEq] at e ⊢
    · rw [e.1, fVImpl ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [fVImpl ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have hPowEqOne_2 := (distBound_57 mvPolynomialPowerSeries.1 mvPolynomialPowerSeries.2 _).trans hW
  have hself : projFixedByStabilizer Z spanUniv_3 = spanUniv_3 := projEqX ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) hSpanUnivEqSubmoduleLoc
  rw [indepGtMonoEq powDivisibility (indepInProof_11 hi 6) (submoduleInjectiveSubmodule Z) (hNatDegreeBound.isCentered _ hSupportEqSumLeCardNsmul) (hNatDegreeBound.eqv.aevalEqU hSupportEqSumLeCardNsmul)
    ((hG.isCentered _ primrecGtUnpair).smul _) (submoduleMatrix_7 (hG.eqv.aevalEqU primrecGtUnpair) _) hSpanUnivEqSubmoduleLoc, hself, isometrySmulLipschitzWithEq,
    hNatDegreeBound.eqv σ _ hSupportEqSumLeCardNsmul, hL, hSpanUnivEqSubmoduleLoc σ hLocEqZ] at hPowEqOne_2
  obtain ⟨τ', e₁, e₂⟩ :=
    addIdentity_34 (f := fun ω => f (C ω)) hSupportEqSumLeCardNsmul iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : IsUniformLocal fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + f (C ω) := e₁ ▸ hSupportEqSumLeCardNsmul.locInProof τ'
  have i1Impl : Indep (fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.locInProof τ'; rwa [e₁, e₂] at this
  have hCardEqBy := ok.binEntropyBound.distLeMul_2 hNatDegreeBound.eqv (T.diagonalLePow j hj) (hL 6 ▸ hSupportEqSumLeCardNsmul.locInProof σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine hEHi hNatDegreeBound.eqv (submoduleMatrix_11 C spanUniv_3) hSupportEqSumLeCardNsmul (iZ.mono (submoduleInjectiveSubmodule _) hC) ?_
  rw [← distBoundUIdentityEq i1Impl hC (hNatDegreeBound.isCentered _ u1) (hNatDegreeBound.eqv.aevalEqU u1) hSpanUnivEqSubmoduleLoc,
    ← distBoundUIdentityEq iZ hC (hNatDegreeBound.isCentered _ hSupportEqSumLeCardNsmul) (hNatDegreeBound.eqv.aevalEqU hSupportEqSumLeCardNsmul) hSpanUnivEqSubmoduleLoc,
    projMonoEq (Z' := pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (distBound_12 _ _ _).trans ((dist_triangle _ (T.q j (fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + isHomogeneousMemAlgebraMap V D 6 ω) ⊞₂ spanUniv_3)
    _).trans ?_)
  have := (distBound_17 _ _ spanUniv_3).trans hCardEqBy
  rw [dist_comm] at this
  nlinarith [ok.lamBound_5, ok.valueNonneg_49]

end ShareDistSmulTheory
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
