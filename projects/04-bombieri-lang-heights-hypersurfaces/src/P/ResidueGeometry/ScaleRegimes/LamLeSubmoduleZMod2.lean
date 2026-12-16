module
public import P.ResidueGeometry.ScaleRegimes.DistLeLam
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.ScaleRegimes.DistLeLam2
public import P.ResidueGeometry.ScaleRegimes.LamLeSubmoduleZMod

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction ENNRealIsDenseTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section OnePointZModCondition
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstantsImpl W n lam η} (ok : SubringLamCondition (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : SubmoduleSubmoduleConditionCondition T j δ yh) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
  {spanUniv_3 : W.M.F} (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : radius (polynomialIff spanUniv_3) ≤ π)
include mid hE
include ok hp hj hysImpl hπ
end OnePointZModCondition
variable {s : Sc} {T : TowerConstantsImpl W n s.lam (Arithmetic.ScaleRegime.subringMembership s)} {κ ℓ δ : ℝ} (ok : SubringLamCondition (p ^ n) s.lam (Arithmetic.ScaleRegime.subringMembership s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairFilterLogUpdateCommData s (p ^ n) q q')
  {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : SubmoduleSubmoduleConditionCondition T j δ yh)
include ok hj mid
omit hp in
theorem _root_.Arithmetic.ScaleRegime.distLeLam_8 {E₁ E₂ E₁' E₂' : MixedSampleSpace → ZMod (p ^ n)} {V₁ V₂ : MixedSampleSpace → ℤ} (h₁ : FilterPrimesPrimesCondition s E₁ V₁) (h₂ : FilterPrimesPrimesCondition s E₂ V₂)
    (h₁' : FilterPrimesPrimesCondition s E₁' V₁) (h₂' : FilterPrimesPrimesCondition s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.binEntropyBound.isOpenMemTarget mid.eqv mid.up h₁.1 h₁'.1 (powBoundInProof_59 h₁ h₁')
  rw [ok.lamIdentity_12] at this
  linarith [distBound (yh E₁) (s.lamIdentity • T.G j E₂) (yh E₁') (s.lamIdentity • T.G j E₂'), Arithmetic.ScaleRegime.distLeLam_3 (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem _root_.Arithmetic.ScaleRegime.distLeLam_5 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h₁ : FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X)) (h₂ : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y)) :
    ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧ ∀ E₁' E₂', FilterPrimesPrimesCondition s E₁' (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂' (lieLeNorm B.Y) →
      dist z (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have hValuationIdentityIdentity_6 := (B.valuationIdentity_2 sz.two sz.vIdentity_2).1
  refine ⟨projFixedByStabilizer (pairVariables B.X B.Y) (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂), submoduleMatrix_11 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have isOpenMemTarget := distBound_30 (pairVariables B.X B.Y) (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [isometrySmulLipschitzWithEq, mid.eqv g _ h₁.1, smul_comm g, (T.eqvReflSubmoduleMatrix j hj.le).eqv g _ h₂.1]
    exact Arithmetic.ScaleRegime.distLeLam_8 ok hj mid (locInProof_7 h₁ hValuationIdentityIdentity_6 (by traceDivisibilityY) hg) (locInProof_7 h₂ hValuationIdentityIdentity_6 (by traceDivisibilityY) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add isOpenMemTarget (Arithmetic.ScaleRegime.distLeLam_8 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem _root_.Arithmetic.ScaleRegime.lamLeSubmoduleZMod : ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
    (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) →
      dist z (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B z)) ≤ π →
      radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) →
        dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.valuationIdentity_2 sz.two sz.vIdentity_2
  obtain ⟨hSubmoduleZModIdentity_3, setoidInProof_20, powDivisibility⟩ := indepIff.1 (sz.submoduleZMod_18 B 6)
  have sh := sz.share
  have dimSep := sz.powNonneg
  obtain ⟨hMid_10, hMid_6, hMid_11⟩ := sz.mulEqCard _ hSubmoduleZModIdentity_3
  obtain ⟨EsImpl, us, is, psImpl⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm (submoduleZMod_4 B 6))) powDivisibility (fun _ _ e => by rw [submoduleInProof_2, submoduleInProof_2, lieLeNorm, lieLeNorm, e]) hMid_6
  obtain ⟨E₀, u₀, p₀⟩ := sz.subMemQ _ setoidInProof_20
  obtain ⟨E₂, lamSubmodule, i₂, p₂⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm B.Y)) is.symm (by traceDivisibilityY) u₀
  replace psImpl := psImpl.trans hMid_11
  replace p₂ := p₂.trans p₀
  have hIndepIdentity_5 : Indep E₂ (pairVariables EsImpl (submoduleZMod_4 B 6)) := indepInProof_3 i₂ (submoduleInjective _ _)
  set E₁ := isHomogeneousMemAlgebraMap EsImpl E₂ (-6)
  have hE : IsUniformLocal (pairVariables E₁ E₂) := shiftZMod (finTwoArrowEquivLinearIndependent us lamSubmodule (indepInProof_2 hIndepIdentity_5 (submoduleInjective _ _)).symm) _
  have powEqDet : isHomogeneousMemAlgebraMap E₁ E₂ 6 = EsImpl := funext fun ω => by simp [E₁, isHomogeneousMemAlgebraMap]
  have p₁ := sz.submoduleLePow B psImpl p₂
  have hLamSubmoduleIdentity : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) := ⟨lamSubmodule, by linarith⟩
  have hSubmoduleZModIdentity_16 : ∀ v : Fin 3, FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) (lieLeNorm (submoduleZMod_4 B (toNNRealSubmodule v))) := fun v =>
    ⟨(indepIff.1 (shiftZMod hE _)).1, by linarith [sz.submoduleLePow_3 B p₁ p₂ (revertNeZeroLe v)]⟩
  obtain ⟨z, subringInProof_8, isOpenMemTarget⟩ := Arithmetic.ScaleRegime.distLeLam_5 ok hj B sz mid ⟨(indepIff.1 hE).1, by linarith⟩ hLamSubmoduleIdentity
  refine ⟨z, subringInProof_8, isOpenMemTarget, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B z
  have primeInProof : IsFixedByStabilizer (pairVariables B.X B.Y) u := submoduleLoc hp uXY.1 (fun v => smulMono B subringInProof_8 _) _
  set spanUniv_3 := isDenseSubmodule (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂ with hysImpl
  have xEqZero : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables E₁ E₂) (yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂) := fun v =>
    submoduleMatrixGt (submoduleMatrix_92 mid hE _) (submoduleMatrix_7 (((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU lamSubmodule).mono (submoduleInjective_2 _ _)) _)
  have close : dist spanUniv_3 u ≤ 3 * e := by
    refine (distBound_42 hp hE.1 uXY.1 xEqZero (fun v => smulMono B subringInProof_8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (isOpenMemTarget _ _ (sz.submoduleZModLoc B (hSubmoduleZModIdentity_16 v)) (sz.locBox B hLamSubmoduleIdentity (toNNRealSubmodule v))).trans he
    rwa [← _root_.dist_smul (B.g (toNNRealSubmodule v)), isometrySmulLipschitzWithEq, smul_comm (B.g _), mid.eqv _ _ ((hSubmoduleZModIdentity_16 v).1.locInProof _),
      (T.eqvReflSubmoduleMatrix j hj.le).eqv _ _ (lamSubmodule.locInProof _), zIdentity_7, zIdentity_7, dist_comm] at this
  have close' : dist (projFixedByStabilizer EsImpl spanUniv_3) (projFixedByStabilizer (submoduleZMod_4 B 6) u) ≤ 3 * e := by
    rw [← eqvEq hIndepIdentity_5 (submoduleInjective _ _) ((submoduleLoc hp hE.1 xEqZero _).mono
        (zInProof (shiftZMod_2 (submoduleInjective_2 _ _) (submoduleInjective _ _) _) (submoduleInjective _ _))),
      ← eqvEq is.symm (submoduleInjective_2 _ _) (primeInProof.mono (submoduleZMod_47 B 6))]
    exact (distBound_12 _ _ _).trans close
  have hSurjectiveEqIdeal := (distBound_16 _ _).trans (add_le_add hπ close)
  have low := lamSpanUniv_2 ok hp hj mid hE hysImpl hSurjectiveEqIdeal (by positivity)
  have high := lamLoc ok hp hj mid hE hysImpl hSurjectiveEqIdeal
  rw [powEqDet] at low high
  have dimInProof : 0 ≤ 2 * s.lam * κ := by have := ok.valueNonneg_39; have := ok.valueNonneg_49; positivity
  have main := distLeAdd_16 (T.hLtInProof_2 j hj) (T.diagonalLePow j hj) us (submoduleMatrix_11 EsImpl spanUniv_3) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right dimInProof))
    ((add_le_add_left ((distBound_16 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.hLamBound j hj _ us).trans hQ)
  have last := (ok.binEntropyBound.distLeMul_2 (T.hLtInProof_2 j hj).eqv (T.diagonalLePow j hj) us hat.1
    (powBoundInProof_59 ⟨us, psImpl.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.lamBound_5 ok.valueNonneg_49)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (projFixedByStabilizer EsImpl spanUniv_3) _ ▸ close') main last)
end ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
