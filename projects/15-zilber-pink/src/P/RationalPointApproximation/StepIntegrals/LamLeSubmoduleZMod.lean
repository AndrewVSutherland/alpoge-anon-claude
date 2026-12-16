module

public import P.RationalPointApproximation.StepIntegrals.DistLeLam

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (eqvEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (polynomialIffBound powLeMatrix)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
open RadialMetricAction ENNRealIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem distLeAdd_16 [Fintype Γ] [AddCommGroup Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {y : W.M.F} (hy : IsFixedByStabilizer E y)
    {β γ Q : ℝ} (low : IndepDistCondition β x E id y) (high : DistSubmoduleCondition β (locInProof_3 E y) x)
    (hγ : radius (polynomialIff y) + β ≤ γ) (hQ : radius (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := eqvEqY hE hy
  have hb := polynomialIffBound eqv hx high hE
  rw [base] at hb
  have ha := powLeMatrix hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, matrixIdentity] at ha
  obtain ⟨E', hEImpl, i'⟩ := isRatLeSqrt Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' hEImpl i')
  have hd := integrableOnEqIoi y (x E)
  have h₀ := valueNonneg (x E)
  have h₁ := valueNonneg (polynomialIff y)
  have sq := pow_le_pow_left₀ (valueNonneg y) (hb.trans (by linarith : _ ≤ radius (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section OnePointZModCondition
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstantsImpl W n lam η} (ok : SubringLamCondition (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : SubmoduleSubmoduleConditionCondition T j δ yh)
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {spanUniv_3 : W.M.F}
  (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : radius (polynomialIff spanUniv_3) ≤ π)
include mid hE
omit [W.IsDense] in
theorem submoduleMatrix_92 (v : ℤ) : IsFixedByStabilizer (pairVariables E₁ E₂) (yh (isHomogeneousMemAlgebraMap E₁ E₂ v)) :=
  (mid.eqv.aevalEqU (indepIff.1 (shiftZMod hE v)).1).mono
    (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) v)

include ok hp hj hysImpl hπ
theorem lamSpanUniv_2 (hτ : 0 ≤ τ) :
    IndepDistCondition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (isHomogeneousMemAlgebraMap E₁ E₂ 6) id
      (projFixedByStabilizer (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3) := by
  refine lamSpanUniv ok hp hj (.inr rfl) hE.1 (indepIff.1 hE).2.1 (submoduleInjective_2 _ _) (submoduleInjective _ _)
    (c := fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v))) (fun v => submoduleMatrix_92 mid hE _) (fun v L hL iL => ?_) hysImpl hπ
    (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) 6) ((valueEqZero_28 fun _ h => h rfl).trans_le hτ)
  have lv := shiftZMod_2 (submoduleInjective E₁ E₂) (submoduleInjective_2 E₁ E₂) (toNNRealSubmodule v)
  exact mid.low L _ (finTwoArrowEquivLinearIndependent hL (indepIff.1 (shiftZMod hE (toNNRealSubmodule v))).1 (indepInProof_2 iL lv))

theorem lamLoc :
    DistSubmoduleCondition (3 * δ + 2 * √(20 * lam * ℓ * π)) (locInProof_3 (isHomogeneousMemAlgebraMap E₁ E₂ 6) (projFixedByStabilizer (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3))
      (T.q j) := by
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have hq := T.hLtInProof_2 j hj
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : IsUniformLocal (pairVariables A₁ A₂) := hA
  replace hi : Indep (pairVariables E₁ E₂) (pairVariables A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := addIdentity_70 hE hi (submoduleInjective A₁ A₂) (submoduleInjective_2 A₁ A₂)
  have lE := shiftZMod_2 (submoduleInjective E₁ E₂) (submoduleInjective_2 E₁ E₂)
  have submoduleSubfield_3 := shiftZMod_2 (submoduleInjective A₁ A₂) (submoduleInjective_2 A₁ A₂)
  have subInProof_14 := fun s => (indepIff.1 (shiftZMod hE s)).1
  have powMemMem := fun s => (indepIff.1 (shiftZMod hA s)).1
  have hBinEntropy := fun s => finTwoArrowEquivLinearIndependent (subInProof_14 s) (powMemMem s) (indepInProof_2 (indepInProof_3 hi (lE s)) (submoduleSubfield_3 s))
  have hIndepIffIdentity_3 := (indepIff.1 hA).2.1
  have hIndepIffIdentity_4 := (indepIff.1 hE).2.1
  have intermediateFieldEquivOfEq : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap E₁ E₂ s) = fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + isHomogeneousMemAlgebraMap A₁ A₂ s ω := fun s => by
    rw [locIdentity_7, σ₁, σ₂, addIdentity_87]
  have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ s) = isHomogeneousMemAlgebraMap A₁ A₂ s := fun s => vIdentity σA (submoduleSubfield_3 s)
  have main := distLeLam_6 ok hp hj (.inl rfl) hA hi.symm hIndepIffIdentity_4 (submoduleInjective_2 _ _)
    (c := fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v))) (fun v => submoduleMatrix_92 mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    hysImpl hπ
  rotate_left
  · rw [isometrySmulLipschitzWithEq, hG.eqv σ _ hIndepIffIdentity_3, hG.eqv σ _ hIndepIffIdentity_4, vIdentity σA (submoduleInjective_2 _ _), σ₂, boxMidIdentityEq,
      T.hLe_15 j hj.le _ _ (finTwoArrowEquivLinearIndependent hIndepIffIdentity_4 hIndepIffIdentity_3 (indepInProof_2 (indepInProof_3 hi (submoduleInjective_2 _ _))
        (submoduleInjective_2 _ _))), boxMidIdentityEq]
  · rw [isometrySmulLipschitzWithEq, smul_comm σ, (T.eqvReflInd j hj).eqv σ _ (powMemMem _), trivSqZeroExtToRingHom, mid.eqv σ _ (subInProof_14 _), intermediateFieldEquivOfEq]
    simpa only [boxMidIdentityEq] using mid.high _ _ (hBinEntropy (toNNRealSubmodule v))
  have hSpanUnivEqSubmoduleLoc : IsFixedByStabilizer (pairVariables E₁ E₂) spanUniv_3 := hysImpl ▸ submoduleLoc hp hE.1
    (fun v => submoduleMatrixGt (submoduleMatrix_92 mid hE _) (submoduleMatrix_7 ((hG.eqv.aevalEqU hIndepIffIdentity_4).mono (submoduleInjective_2 _ _)) _)) _
  have algebraMapIdentity_5 : σ • T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) = T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) := by rw [hq.eqv σ _ (powMemMem 6), trivSqZeroExtToRingHom]
  have part : moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) =
      pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (moveVar σ (isHomogeneousMemAlgebraMap E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) rfl
  have key : projFixedByStabilizer (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3 ⊞₂ T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) = projFixedByStabilizer (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))
      ((T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ spanUniv_3) := by
    rw [boxMidIdentityEq, indepGtMonoEq (indepIff.1 (shiftZMod hA 6)).2.2 (indepInProof_11 hi.symm 6)
      (lE 6) (hq.isCentered _ (powMemMem 6)) (hq.eqv.aevalEqU (powMemMem 6)) ((hG.isCentered _ hIndepIffIdentity_3).smul _)
      (submoduleMatrix_7 (hG.eqv.aevalEqU hIndepIffIdentity_3) _) hSpanUnivEqSubmoduleLoc]
  obtain ⟨eqv, base⟩ := eqvEqY (subInProof_14 6) (submoduleMatrix_11 (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3)
  refine sumInProof_3 eqv hq.eqv (hBinEntropy 6) ?_
  rw [← intermediateFieldEquivOfEq, locIdentity_6 (submoduleMatrix_11 _ spanUniv_3), base, ← algebraMapIdentity_5, ← isometrySmulLipschitzWithEq, algebraMapIdentity_5, key]
  refine (distBound_57 (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [intermediateFieldEquivOfEq]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [intermediateFieldEquivOfEq] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end OnePointZModCondition

variable {s : Sc} {T : TowerConstantsImpl W n s.lam s.subringMembership} {κ ℓ δ : ℝ}
  (ok : SubringLamCondition (p ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : PairFilterLogUpdateCommData s (p ^ n) q q')
  {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : SubmoduleSubmoduleConditionCondition T j δ yh)
include ok hj mid
omit hp in
theorem distLeLam_8 {E₁ E₂ E₁' E₂' : MixedSampleSpace → ZMod (p ^ n)} {V₁ V₂ : MixedSampleSpace → ℤ} (h₁ : FilterPrimesPrimesCondition s E₁ V₁)
    (h₂ : FilterPrimesPrimesCondition s E₂ V₂) (h₁' : FilterPrimesPrimesCondition s E₁' V₁) (h₂' : FilterPrimesPrimesCondition s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.binEntropyBound.isOpenMemTarget mid.eqv mid.up h₁.1 h₁'.1 (powBoundInProof_59 h₁ h₁')
  have b := distLeLam_3 (T := T) ok hj h₂ h₂'
  rw [ok.lamIdentity_12] at a
  linarith [distBound (yh E₁) (s.lamIdentity • T.G j E₂) (yh E₁') (s.lamIdentity • T.G j E₂')]

include sz in
omit hp in
theorem distLeLam_5 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h₁ : FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X))
    (h₂ : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y)) :
    ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧ ∀ E₁' E₂', FilterPrimesPrimesCondition s E₁' (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂' (lieLeNorm B.Y) →
      dist z (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (pairVariables B.X B.Y) := (B.valuationIdentity_2 sz.two sz.vIdentity_2).1
  set u := yh E₁ ⊞₂ s.lamIdentity • T.G j E₂
  refine ⟨projFixedByStabilizer (pairVariables B.X B.Y) u, submoduleMatrix_11 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have isOpenMemTarget : dist u (projFixedByStabilizer (pairVariables B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    distBound_30 _ u fun g hg => by
      rw [isometrySmulLipschitzWithEq, smul_comm g, mid.eqv g _ h₁.1, (T.eqvReflSubmoduleMatrix j hj.le).eqv g _ h₂.1]
      exact distLeLam_8 ok hj mid (locInProof_7 h₁ loc (by traceDivisibilityY) hg) (locInProof_7 h₂ loc (by traceDivisibilityY) hg)
        h₁ h₂
  linarith [distLeLam_8 ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (projFixedByStabilizer (pairVariables B.X B.Y) u)
    (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') u]

include hp sz
theorem lamLeSubmoduleZMod : ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
    (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) →
      dist z (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ π →
      radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) →
        dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.valuationIdentity_2 sz.two sz.vIdentity_2
  obtain ⟨hSupportEqSumLeCardNsmul, setoidInProof_20, hIndepIffSubmoduleZMod_2⟩ := indepIff.1 (sz.submoduleZMod_18 B 6)
  have J₀ := sz.powNonneg
  have J₁ := sz.share
  obtain ⟨F₀, hMid_7, hMid_8⟩ := sz.mulEqCard _ hSupportEqSumLeCardNsmul
  obtain ⟨F, inlInr_6, fractionRingMvPolynomial_13, morGt_2⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm (submoduleZMod_4 B 6))) hIndepIffSubmoduleZMod_2
    (fun ω ω' e => by simp only [submoduleInProof_2, lieLeNorm, e]) hMid_7
  obtain ⟨G₀, hMid_9, hMid_5⟩ := sz.subMemQ _ setoidInProof_20
  obtain ⟨E₂, hIndepIffIdentity_4, hIndepIdentity_5, hSubmodule_23⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm B.Y)) fractionRingMvPolynomial_13.symm (by traceDivisibilityY) hMid_9
  replace morGt_2 := morGt_2.trans hMid_8
  replace hSubmodule_23 := hSubmodule_23.trans hMid_5
  have hIndepIdentity_59 : Indep E₂ (pairVariables F B.submoduleZMod_5) := indepInProof_3 hIndepIdentity_5 (submoduleInjective _ _)
  set E₁ := isHomogeneousMemAlgebraMap F E₂ (-6)
  have hE : IsUniformLocal (pairVariables E₁ E₂) :=
    shiftZMod (finTwoArrowEquivLinearIndependent inlInr_6 hIndepIffIdentity_4 (indepInProof_2 hIndepIdentity_59 (submoduleInjective _ _)).symm) _
  have L₆ : isHomogeneousMemAlgebraMap E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, isHomogeneousMemAlgebraMap]; push_cast; ring
  have p₁ : eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ (lieLeNorm B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.submoduleLePow B morGt_2 hSubmodule_23).trans_eq (by ring)
  have hByIdentity_36 : FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) := ⟨(indepIff.1 hE).1, by linarith⟩
  have hLamSubmoduleIdentity : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) := ⟨hIndepIffIdentity_4, by linarith⟩
  have hSubmoduleZModIdentity_18 : ∀ v : Fin 3, FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) (lieLeNorm (submoduleZMod_4 B (toNNRealSubmodule v))) := fun v =>
    ⟨(indepIff.1 (shiftZMod hE _)).1, by linarith [sz.submoduleLePow_3 B p₁ hSubmodule_23 (revertNeZeroLe v)]⟩
  obtain ⟨z, subringInProof_8, isOpenMemTarget⟩ := distLeLam_5 ok hj B sz mid hByIdentity_36 hLamSubmoduleIdentity
  refine ⟨z, subringInProof_8, isOpenMemTarget, fun π e γ Q he hπ subringInProof_521 hγ hQ E hat => ?_⟩
  set u := countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z
  set spanUniv_3 := isDenseSubmodule (toNNRealSubmodule_3 s.subringMembership s.lam) fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂ with hysImpl
  have fl : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables E₁ E₂) (yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂) := fun v =>
    submoduleMatrixGt (submoduleMatrix_92 mid hE _) (submoduleMatrix_7 (((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hIndepIffIdentity_4).mono (submoduleInjective_2 _ _)) _)
  have powNeZero : ∀ v : Fin 3, dist (yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂) (B.g (toNNRealSubmodule v) • z) ≤ e :=
    fun v => by
      have d := (isOpenMemTarget _ _ (sz.submoduleZModLoc B (hSubmoduleZModIdentity_18 v)) (sz.locBox B hLamSubmoduleIdentity (toNNRealSubmodule v))).trans he
      rw [← _root_.dist_smul (B.g (toNNRealSubmodule v)), isometrySmulLipschitzWithEq, smul_comm (B.g _), mid.eqv _ _ ((hSubmoduleZModIdentity_18 v).1.locInProof _),
        (T.eqvReflSubmoduleMatrix j hj.le).eqv _ _ (hIndepIffIdentity_4.locInProof _), zIdentity_7, zIdentity_7, dist_comm] at d
      exact d
  have close : dist spanUniv_3 u ≤ 3 * e := (distBound_42 hp hE.1 uXY.1 fl (fun v => smulMono B subringInProof_8 _) _).trans
    ((Finset.sum_le_sum fun v _ => powNeZero v).trans_eq (by simp))
  have proj := (distBound_12 (pairVariables F B.submoduleZMod_5) spanUniv_3 u).trans close
  rw [eqvEq hIndepIdentity_59 (submoduleInjective _ _) ((submoduleLoc hp hE.1 fl _).mono
      (zInProof (shiftZMod_2 (submoduleInjective_2 _ _) (submoduleInjective _ _) _) (submoduleInjective _ _))),
    eqvEq (Z := pairVariables F B.submoduleZMod_5) (E := B.submoduleZMod_5) (u := u) fractionRingMvPolynomial_13.symm (submoduleInjective_2 _ _)
      ((submoduleLoc hp uXY.1 (fun v => smulMono B subringInProof_8 _) _).mono (submoduleZMod_47 B 6))] at proj
  have hSurjectiveEqIdeal : radius (polynomialIff spanUniv_3) ≤ π + 3 * e := (distBound_16 _ _).trans (add_le_add hπ close)
  have low := lamSpanUniv_2 ok hp hj mid hE hysImpl hSurjectiveEqIdeal (by positivity)
  have high := lamLoc ok hp hj mid hE hysImpl hSurjectiveEqIdeal
  rw [L₆] at low high
  have dimInProof : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.valueNonneg_39) ok.valueNonneg_49
  have main := distLeAdd_16 (γ := γ) (Q := Q) (T.hLtInProof_2 j hj) (T.diagonalLePow j hj) inlInr_6 (submoduleMatrix_11 F spanUniv_3)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right dimInProof))
    (by linarith [distBound_16 (projFixedByStabilizer F spanUniv_3) (projFixedByStabilizer B.submoduleZMod_5 u)]) ((T.hLamBound j hj F inlInr_6).trans hQ)
  have last := (ok.binEntropyBound.distLeMul_2 (T.hLtInProof_2 j hj).eqv (T.diagonalLePow j hj) inlInr_6 hat.1
    (powBoundInProof_59 ⟨inlInr_6, morGt_2.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.lamBound_5 ok.valueNonneg_49)
  linarith [dist_triangle4 (projFixedByStabilizer B.submoduleZMod_5 u) (projFixedByStabilizer F spanUniv_3) (T.q j F) (T.q j E),
    dist_comm (projFixedByStabilizer F spanUniv_3) (projFixedByStabilizer B.submoduleZMod_5 u)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
