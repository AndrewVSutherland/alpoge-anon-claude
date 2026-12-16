module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.SubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (distBound_18 distIdentity_64 eqvSmul algebraicNumbersEqConj indepGt_2 sumInProof_3)
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (hEHi_2 distBound_16 addGt_2 zIdentity_7)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (distIdentity_3 lamSubmoduleIdentity distBound_30 eqvSubmodule submoduleInProof_68 locIdentity_3)
export _root_.ArithmeticProofFramework.ResidueGeometry (eqvEqY addIdentity_10 rankLeMinpoly)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ENNRealIsDenseTheory ShareDistSmulTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {Γ Δ : Type} {n : ℕ}

theorem submoduleInProof_7.isOpenMemTarget {lam η : ℝ} {T : TowerConstantsImpl W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo hAlgebraMapEqRingHom : (MixedSampleSpace → ZMod q) → W.M.F} (h : submoduleInProof_7 T j δ yo) (h' : Eqv hAlgebraMapEqRingHom) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) (hd : dist (yo X) (hAlgebraMapEqRingHom X) ≤ e) : submoduleInProof_7 T j (δ + 2 * e) hAlgebraMapEqRingHom := by
  have d : ∀ X', IsUniformLocal X' → dist (yo X') (hAlgebraMapEqRingHom X') ≤ e := fun X' hX' =>
    (distIdentity_64 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.totalDegreeIffEval X' hX' E hE hi, dist_triangle4 (a ⊞₂ hAlgebraMapEqRingHom X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ hAlgebraMapEqRingHom X'), distBound_18 a (hAlgebraMapEqRingHom X') (yo X'),
      distBound_18 (T.q j E) (yo X') (hAlgebraMapEqRingHom X'), d X' hX', dist_comm (yo X') (hAlgebraMapEqRingHom X')]
  · set F := hiN η lam • entropyFiltration W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (hAlgebraMapEqRingHom (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (hAlgebraMapEqRingHom E ⊞₂ F), distBound_17 (hAlgebraMapEqRingHom fun ω => E ω + E' ω) y F, distBound_17 (yo E) (hAlgebraMapEqRingHom E) F,
      d _ (addGt_2 hE), d E (indepIff.1 hE).1, dist_comm y (hAlgebraMapEqRingHom fun ω => E ω + E' ω)]

namespace ShareDistSmulTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
variable [W.IsDense]
private theorem arrGt {q q' m : ℕ} (B : Box q q') (E : MixedSampleSpace → ZMod m) :
    (∀ v, IsDeterminedBy (submoduleZMod_4 B v) (pairVariables B.X (pairVariables E B.Y))) ∧ IsDeterminedBy E (pairVariables B.X (pairVariables E B.Y)) :=
  ⟨submoduleZMod_62 B (submoduleInjective _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem submoduleMatrixMulIdentityEq [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (hLamBound_3 : θ + ϱ = 3 * l)
    {X₀ C : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h₀ : IsUniformLocal X₀) (hi : Indep X₀ Z) (hC : IsDeterminedBy C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) {g : mixedRenamingGroup} (g₀ : moveVar g X₀ = X₀)
    (maxInProof_7 : moveVar g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • entropyFiltration W X₀ ⊞₂ y v) = l • entropyFiltration W X₀ ⊞₂ y v) :
    g • projFixedByStabilizer C (isDenseSubmodule θ y) ⊞₂ ϱ • entropyFiltration W X₀ = projFixedByStabilizer C (isDenseSubmodule θ y) ⊞₂ ϱ • entropyFiltration W X₀ := by
  have key : g • (ϱ • entropyFiltration W X₀ ⊞₂ isDenseSubmodule θ y) = ϱ • entropyFiltration W X₀ ⊞₂ isDenseSubmodule θ y := by
    have split : isDenseSubmodule θ (fun v => l • entropyFiltration W X₀ ⊞₂ y v) = ϱ • entropyFiltration W X₀ ⊞₂ isDenseSubmodule θ y := by
      rw [isDenseSubmodule, mulIdentity_104 (injectiveGtAlgebraicClosure hp) h₀ hi hy, Nat.cast_ofNat, lamSubmoduleIdentity h₀ hi (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6)
        (by rw [← hLamBound_3]; exact le_self_add), ← hLamBound_3, add_tsub_cancel_left]
    rw [← split, submoduleLocGt hp (h₀.1.evalEqZero hi.2.1) fun v =>
      submoduleMatrixGt (submoduleMatrix_7 ((submoduleMatrix_3 h₀.1).mono (submoduleInjective _ _)) _) ((hy v).mono (submoduleInjective_2 _ _))]
    simp only [gy]
  have proj := distBoundUIdentityEq hi hC ((matrixCondition h₀.1).smul ϱ) (submoduleMatrix_7 (submoduleMatrix_3 h₀.1) ϱ)
    (submoduleLoc hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [locIdentity_3, key, show moveVar g (pairVariables X₀ C) = pairVariables (moveVar g X₀) (moveVar g C) from rfl, g₀, maxInProof_7,
    projMonoEq (Z' := pairVariables X₀ C) ?_ ?_, proj, isometrySmulLipschitzWithEq, smul_comm g ϱ, locIdentity g h₀.1, g₀] at e
  · rw [boxMidIdentityEq, ← e, boxMidIdentityEq]
  · traceDivisibilityY
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [pairVariables, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : TowerConstantsImpl W n s.lam s.subringMembership} {κ ℓ : ℝ}
  (ok : SubringLamCondition (p ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : PairFilterLogUpdateCommData s (p ^ n) q q')
include ok hj
omit hp in
theorem distLeLam_3 {E E' : MixedSampleSpace → ZMod (p ^ n)} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V) (h' : FilterPrimesPrimesCondition s E' V) :
    dist (s.lamIdentity • T.G j E) (s.lamIdentity • T.G j E') ≤ s.lam * κ := by
  have := ok.binEntropyBound.distLeMul_2 (eqvSmul (T.eqvReflSubmoduleMatrix j hj.le).eqv s.lamIdentity) ((T.diffHj j hj.le).smul s.lamIdentity) h.1 h'.1
    (powBoundInProof_59 h h')
  rwa [Sc.lamIdentity, ok.lamIdentity_12] at this

include hp sz
section OnePointZModCondition
variable {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (hi : Indep B.X (pairVariables E B.Y)) {spanUniv_3 : W.M.F}
  (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 s.subringMembership s.lam) fun v => s.lamIdentity • entropyFiltration W (submoduleZMod_4 B (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E)
include hE hi hysImpl
theorem lamGtZMod (hSubmoduleDistinct : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : radius (polynomialIff spanUniv_3) ≤ π) :
    IndepDistCondition (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (submoduleZMod_4 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (projFixedByStabilizer (submoduleZMod_4 B 6) spanUniv_3) := by
  obtain ⟨hXv, hD⟩ := arrGt B E
  have hV : IsDeterminedBy (submoduleInProof_2 (p ^ n) (lieLeNorm B.X)) (pairVariables B.X (pairVariables E B.Y)) := fun _ _ e => by
    simp only [submoduleInProof_2, lieLeNorm, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      eventProbability (fun ω => isHomogeneousMemAlgebraMap (submoduleInProof_2 (p ^ n) (lieLeNorm B.X)) E v ω ≠ submoduleInProof_2 (p ^ n) (lieLeNorm (submoduleZMod_4 B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v hvImpl => by
    linarith [sz.submoduleLePow_3 B (E₁ := submoduleInProof_2 (p ^ n) (lieLeNorm B.X)) (a := 0) (by simp [eventProbability]) hSubmoduleDistinct hvImpl, sz.share,
      sz.powNonneg]
  refine lamSpanUniv ok hp hj (.inl rfl) (hi.1.evalEqZero hi.2.1) hE hD hV
    (c := fun v => s.lamIdentity • entropyFiltration W (submoduleZMod_4 B (toNNRealSubmodule v))) (δ := s.lam * κ)
    (fun v => submoduleMatrix_7 ((submoduleMatrix_3 (indepIff.1 (sz.submoduleZMod_18 B _)).1.1).mono (hXv _)) _)
    (fun v L hL hiL => ?_) hysImpl hπ (hXv 6) ?_
  rotate_left
  · have hTauIdentity := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at hTauIdentity
    exact (measureRealMonoSubmoduleLe fun ω h e => h (by rw [e]; simp [submoduleInProof_2, lieLeNorm])).trans hTauIdentity
  have hx := eqvSmul (T.eqvReflInd j hj).eqv s.lamIdentity
  have hl := (T.valuationLeOne_2 j hj).smul s.lamIdentity
  have constantCoeffEqAdd := addIdentity_10 hx hl hL (indepInProof_2 hiL (hXv (toNNRealSubmodule v))) fun x => (x.val : ZMod (p ^ n))
  have binEntropyBound := ok.binEntropyBound.distLeMul_2 hx hl (shift hL hiL (shiftZMod_2 hV hD (toNNRealSubmodule v))).1
    (shift (f := fun ω => ((submoduleZMod_4 B (toNNRealSubmodule v) ω).val : ZMod (p ^ n))) hL hiL fun ω ω' e => by
      simp only [hXv (toNNRealSubmodule v) ω ω' e]).1
    ((measureRealMonoSubmoduleLe fun ω h e => h (by rw [e]; simp [submoduleInProof_2, lieLeNorm])).trans (tau _ (revertNeZeroLe v)))
  simp only [Sc.lamIdentity, ok.lamIdentity_12] at constantCoeffEqAdd binEntropyBound ⊢
  rw [← constantCoeffEqAdd]
  exact (distBound_17 _ _ _).trans binEntropyBound

theorem submoduleZModGtArithmetic : DistSubmoduleCondition 0 (locInProof_3 (submoduleZMod_4 B 6) (projFixedByStabilizer (submoduleZMod_4 B 6) spanUniv_3)) fun X => hiN s.subringMembership s.lam • entropyFiltration W X := by
  obtain ⟨hXv, hD⟩ := arrGt B E
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have matrixInProof_113 : ∀ v, IsUniformLocal (submoduleZMod_4 B v) := fun v => (indepIff.1 (sz.submoduleZMod_18 B v)).1
  obtain ⟨hx, h₆⟩ := eqvEqY (matrixInProof_113 6) (submoduleMatrix_11 (submoduleZMod_4 B 6) spanUniv_3)
  obtain ⟨X₀, u₀, i₀⟩ := isRatLeSqrt (ZMod q) (hi.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, dualNumberModel_2⟩ := addIdentity_34 (indepIff.1 (B.valuationIdentity_2 sz.two sz.vIdentity_2)).1
    (indepGt_2 hi i₀.symm) (submoduleInjective_2 _ _)
  have inrLeValuation := submoduleZModIdentity_6 B mvPolynomialInl (funext fun ω => congrArg (·.1.2) (congrFun dualNumberModel_2 ω))
  have g₀ : moveVar g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun dualNumberModel_2 ω)
  have key := submoduleMatrixMulIdentityEq hp (l := s.lamIdentity) ok.lamIdentity_15 u₀ i₀ (hXv 6)
    (fun v => submoduleMatrixGt (submoduleMatrix_7 ((submoduleMatrix_3 (matrixInProof_113 (toNNRealSubmodule v)).1).mono (hXv _)) s.lamIdentity)
      (submoduleMatrix_7 ((hG.eqv.aevalEqU hE).mono hD) s.lamIdentity)) g₀ (inrLeValuation 6) fun v => by
    rw [(distIdentity_3 (indepInProof_2 i₀ (zInProof (hXv _) hD)) ((matrixCondition u₀.1).smul _)
      (submoduleMatrix_7 (submoduleMatrix_3 u₀.1) _) (submoduleMatrix_7 ((submoduleMatrix_3 (matrixInProof_113 _).1).mono (submoduleInjective _ _)) _)
      (submoduleMatrix_7 ((hG.eqv.aevalEqU hE).mono (submoduleInjective_2 _ _)) _)).2, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm g _ (entropyFiltration W X₀),
      locIdentity g u₀.1, g₀, smul_comm g _ (entropyFiltration W _), locIdentity g (matrixInProof_113 _).1, inrLeValuation, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show moveVar g E = E from funext fun ω => congrArg (·.1.1) (congrFun dualNumberModel_2 ω),
      boxMidIdentityEq (_ • entropyFiltration W X₀), ((submoduleInProof_68 (W := W) (Γ := ZMod q)).smul s.lamIdentity) _ X₀
        (finTwoArrowEquivLinearIndependent (matrixInProof_113 _) u₀ (indepInProof_2 i₀ (hXv _)).symm)]
    exact congrArg (· ⊞₂ _) (boxMidIdentityEq _ _)
  rw [← hysImpl] at key
  refine sumInProof_3 hx (eqvSmul eqvSubmodule _) (finTwoArrowEquivLinearIndependent (matrixInProof_113 6) u₀ (indepInProof_2 i₀ (hXv 6)).symm) ?_
  rw [← inrLeValuation, ← hx g _ (matrixInProof_113 6), h₆, key, dist_self]

theorem submoduleLam_2 (hSubmoduleDistinct : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : radius (polynomialIff spanUniv_3) ≤ π) :
    submoduleInProof_7 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (locInProof_3 (submoduleZMod_4 B 6) (projFixedByStabilizer (submoduleZMod_4 B 6) spanUniv_3)) := by
  have u₆ : IsUniformLocal (submoduleZMod_4 B 6) := (indepIff.1 (sz.submoduleZMod_18 B 6)).1
  obtain ⟨hx, h₆⟩ := eqvEqY u₆ (submoduleMatrix_11 (submoduleZMod_4 B 6) spanUniv_3)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (submoduleZModGtArithmetic ok hp hj B sz hE hi hysImpl E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.valueNonneg_39 ok.valueNonneg_49, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₆ hX
  have totalDegreeIffEval := hEHi_2 (T.hLtInProof_2 j hj).eqv (lamGtZMod ok hp hj B sz hE hi hysImpl hSubmoduleDistinct hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' hEImpl hi' => (totalDegreeIffEval E' hEImpl hi').trans (le_of_eq (by ring))

end OnePointZModCondition

theorem distLeLam : ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
    (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ π →
      submoduleInProof_7 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (locInProof_3 B.submoduleZMod_5 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) := by
  rw [show B.submoduleZMod_5 = submoduleZMod_4 B 6 from rfl]
  have uXY := B.valuationIdentity_2 sz.two sz.vIdentity_2
  obtain ⟨eqvInProof_51, setoidInProof_20, hIndepIffUXY⟩ := indepIff.1 uXY
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.subMemQ B.Y setoidInProof_20
  obtain ⟨E, hE, hi, pE⟩ := existsSubmoduleZMod (V := submoduleInProof_2 (p ^ n) (lieLeNorm B.Y)) hIndepIffUXY.symm
    (fun _ _ e => by simp only [submoduleInProof_2, lieLeNorm, e]) u₀
  have hat : FilterPrimesPrimesCondition s E (lieLeNorm B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.powNonneg]⟩
  set u := s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E
  have isOpenMemTarget : ∀ E', FilterPrimesPrimesCondition s E' (lieLeNorm B.Y) →
      dist (projFixedByStabilizer (pairVariables B.X B.Y) u) (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hEImpl => ((dist_triangle_left _ _ u).trans (add_le_add
    (distBound_30 _ u fun g hg => by
      rw [isometrySmulLipschitzWithEq, smul_comm g, locIdentity g eqvInProof_51.1, vIdentity hg (submoduleInjective _ _), smul_comm g,
        hG.eqv g E hE]
      exact (distBound_18 _ _ _).trans (distLeLam_3 ok hj (locInProof_7 hat uXY.1 (by traceDivisibilityY) hg) hat))
    ((distBound_18 _ _ _).trans (distLeLam_3 (T := T) ok hj hat hEImpl)))).trans_eq (two_mul _).symm
  refine ⟨_, submoduleMatrix_11 _ _, isOpenMemTarget, fun π hπ => ?_⟩
  obtain ⟨hXv, hD⟩ := arrGt B E
  set spanUniv_3 := isDenseSubmodule (toNNRealSubmodule_3 s.subringMembership s.lam) fun v => s.lamIdentity • entropyFiltration W (submoduleZMod_4 B (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E with hysImpl
  have close : dist spanUniv_3 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (projFixedByStabilizer (pairVariables B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (distBound_42 hp (hi.2.1.evalEqZero hi.1) uXY.1 (fun v => submoduleMatrixGt
      (submoduleMatrix_7 ((submoduleMatrix_3 (indepIff.1 (sz.submoduleZMod_18 B _)).1.1).mono (hXv _)) _)
      (submoduleMatrix_7 ((hG.eqv.aevalEqU hE).mono hD) _)) (fun v => smulMono B (submoduleMatrix_11 _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := isOpenMemTarget _ (sz.locBox B hat (toNNRealSubmodule v))
        rwa [← _root_.dist_smul (B.g (toNNRealSubmodule v)), isometrySmulLipschitzWithEq, smul_comm (B.g _), smul_comm (B.g _),
          locIdentity _ eqvInProof_51.1, hG.eqv _ _ (hE.locInProof _), zIdentity_7, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : IsUniformLocal (submoduleZMod_4 B 6) := (indepIff.1 (sz.submoduleZMod_18 B 6)).1
  have e₁ := eqvEqY u₆ (submoduleMatrix_11 _ spanUniv_3)
  have e₂ := eqvEqY u₆ (submoduleMatrix_11 (submoduleZMod_4 B 6) (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (projFixedByStabilizer (pairVariables B.X B.Y) u)))
  refine ((submoduleLam_2 ok hp hj B sz hE hi.symm hysImpl (pE.trans p₀) ((distBound_16 _ _).trans
    (add_le_add hπ close))).isOpenMemTarget e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (distBound_12 _ _ _).trans close

end ShareDistSmulTheory
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
