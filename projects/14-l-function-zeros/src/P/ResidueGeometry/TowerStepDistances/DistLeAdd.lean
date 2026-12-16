module

public import P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : PowBoundAddBoundLamSqLeData s n C₀ p) {T : TowerConstantsImpl W n s.lam s.subringMembership} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F}
  (hS : submoduleInProof_7 T j δ yo) (hP : PderivGtCondition T s j δ q' yo)
  (mulEqCard : ∀ Y : MixedSampleSpace → ZMod q', IsUniformLocal Y →
    ∃ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem distIdentityHyEq {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [boxMidIdentityEq y x, ← (distIdentity_3 hi hN hx hy hy').2, indepIndepGtEq hi hN hx hy hy']

include h hq hS hP mulEqCard
theorem zModLeDist_2 {Δ : Type} {X₁ : MixedSampleSpace → ZMod q} {A : MixedSampleSpace → Δ} {Z : MixedSampleSpace → ℤ} (hX : IsUniformLocal X₁)
    (hi : Indep X₁ A) (hZImpl : IsDeterminedBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (hmqImpl : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod (p ^ n)), IsUniformLocal X ∧ IsUniformLocal E ∧ Indep X (pairVariables E A) ∧
      Indep E (pairVariables X₁ A) ∧
      dist (yo (mvPolynomialPolynomial_2 X₁ fun ω => p * Z ω) ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z))
        (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ hiN s.subringMembership s.lam • T.G j E) (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, cardGt⟩, ⟨-, s4Impl⟩, ⟨-, s3Impl⟩⟩ := And.intro (h.ncardCard 4) (And.intro (h.ncardCard 3) (h.ncardCard 2))
  obtain ⟨Y, setoidInProof_20, iY⟩ := isRatLeSqrt (ZMod q') (hi.1.evalEqZero hi.2.1)
  obtain ⟨E₀, eqvInProof_53, distInProof_12⟩ := mulEqCard Y setoidInProof_20
  obtain ⟨E, subInProof_14, hSubmodule_25, hE⟩ := existsSubmoduleZMod iY (V := submoduleInProof_2 (p ^ n) (lieLeNorm Y)) (by traceDivisibilityY) eqvInProof_53
  have hIndepIdentity_32 : Indep Y A := indepInProof_3 (indepInProof_2 hSubmodule_25 (submoduleInjective_2 X₁ A)) (submoduleInjective_2 E Y)
  have hIndepIdentity_25 : Indep E (pairVariables X₁ A) := indepInProof_3 hSubmodule_25 (submoduleInjective E Y)
  have submoduleZMod_11 : IsDeterminedBy (mvPolynomialPolynomial_2 Y Z) (pairVariables (pairVariables E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [mvPolynomialPolynomial_2, e1, hZImpl ω ω' (congrArg Prod.snd e)]
  set X := mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm Y ω) with hX'
  obtain ⟨eqvInProof_51, iX⟩ := indepInProof_7 (V := fun ω => -(p * lieLeNorm Y ω)) hX
    (indepInProof_12 (indepInProof_2 hSubmodule_25 (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))) hi.symm) (by traceDivisibilityY)
  have wrap := submoduleZModLePow setoidInProof_20 (indepInProof_2 hIndepIdentity_32 hZImpl) hm
  have hatImpl : FilterPrimesPrimesCondition s (mvPolynomialPolynomial_2 E Z) (lieLeNorm (mvPolynomialPolynomial_2 Y Z)) := by
    refine ⟨(indepInProof_7 subInProof_14 (indepInProof_2 hIndepIdentity_25 (submoduleInjective_2 X₁ A)) hZImpl).1,
      (addBound_5 (hE.trans distInProof_12) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show mvPolynomialPolynomial_2 E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show submoduleInProof_2 (p ^ n) (lieLeNorm (mvPolynomialPolynomial_2 Y Z)) ω = ((lieLeNorm (mvPolynomialPolynomial_2 Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [submoduleInProof_2]
  have u1 := (indepInProof_7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have primrecGtUnpair := (indepInProof_7 (V := fun ω => p * lieLeNorm (mvPolynomialPolynomial_2 Y Z) ω) eqvInProof_51 (indepInProof_2 iX submoduleZMod_11)
    fun ω ω' e => by simp only [lieLeNorm, e]).1
  have finrankEqProd := isOpenMemTarget h.powBoundLamLe hq hS.eqv hS.up u1 primrecGtUnpair <| (measureRealMonoSubmoduleLe fun ω hNeInProof hC => hNeInProof (by
    simp only [mvPolynomialPolynomial_2]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, eqvInProof_51, subInProof_14, indepInProof_2 iX (zInProof (zInProof_2 (submoduleInjective E Y) (submoduleInjective _ A))
    (submoduleInjective_2 _ A)), hIndepIdentity_25, ((dist_triangle _ _ _).trans
    (add_le_add ((distBound_18 _ _ _).trans finrankEqProd)
    (hP X _ _ (finTwoArrowEquivLinearIndependent eqvInProof_51 (indepInProof_7 setoidInProof_20 hIndepIdentity_32 hZImpl).1 (indepInProof_2 iX submoduleZMod_11)) hatImpl))).trans ?_, ?_⟩
  · linarith [h.mulLeOne_3 h.lamBound_17.2]
  · have k := hP X Y E (finTwoArrowEquivLinearIndependent eqvInProof_51 setoidInProof_20 (indepInProof_2 iX (zInProof_2 (submoduleInjective_2 E Y)
      (submoduleInjective _ A)))) ⟨subInProof_14, (hE.trans distInProof_12).trans (by linarith)⟩
    rwa [show (mvPolynomialPolynomial_2 X fun ω => p * lieLeNorm Y ω) = X₁ by
      funext ω; simp only [hX', mvPolynomialPolynomial_2]; push_cast; ring] at k

include hj
theorem distLeAdd_7 {m : ℝ} (hmqImpl : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ}
    (hX : IsUniformLocal X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (mvPolynomialPolynomial_2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, eqvInProof_51, subInProof_14, -, hBoundedDegreeIdentity_2, h1, h2⟩ := zModLeDist_2 h hq hS hP mulEqCard (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) hmqImpl
  have eInProof := (indepInProof_7 (V := fun ω => V ω / p) subInProof_14 (indepInProof_2 hBoundedDegreeIdentity_2 (submoduleInjective_2 X₁ V))
    fun ω ω' e => by simp only [e]).1
  have hDLeG : T.G j (mvPolynomialPolynomial_2 E fun ω => V ω / p) = T.G j E := T.zMod_24 j hj.le _ _ eInProof subInProof_14 fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show mvPolynomialPolynomial_2 E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [mvPolynomialPolynomial_2], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (mvPolynomialPolynomial_2 X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), hDLeG] at h1
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  rw [← (distIdentity_3 hBoundedDegreeIdentity_2 ((eqvRefl.isCentered E subInProof_14).smul _) (submoduleMatrix_33 eqvRefl.eqv subInProof_14 (submoduleInjectiveSubmodule _) _)
    ((hS.eqv.aevalEqU (indepInProof_7 hX hi (submoduleInjectiveSubmodule V)).1).mono (by traceDivisibilityY))
    ((hS.eqv.aevalEqU hX).mono (submoduleInjective _ _))).1, boxMidIdentityEq _ (yo (mvPolynomialPolynomial_2 X₁ V)), boxMidIdentityEq _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem distLeAdd_10 (hmqImpl : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MixedSampleSpace → ZMod q}
    {E' : MixedSampleSpace → ZMod (p ^ n)} (hu : IsUniformLocal (pairVariables X₁ E')) :
    dist (yo (mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm E' ω)) ⊞₂ hiN s.subringMembership s.lam • T.G j E')
      (yo X₁ ⊞₂ hiN s.subringMembership s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hIndepIff_68, eInProof, hIndepEqElim_2⟩ := indepIff.1 hu
  obtain ⟨X, E, eqvInProof_51, subInProof_14, iX, hBoundedDegreeIdentity_2, h1, h2⟩ := zModLeDist_2 h hq hS hP mulEqCard (Z := fun ω => -lieLeNorm E' ω) hIndepIff_68
    hIndepEqElim_2 (by traceDivisibilityY) (fun ω => by simpa using qBound E' ω) hmqImpl
  simp only [mul_neg] at h1
  set D := mvPolynomialPolynomial_2 E fun ω => -lieLeNorm E' ω with hD
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  have frameFrame := indepInProof_7 (V := fun ω => -lieLeNorm E' ω) subInProof_14 hBoundedDegreeIdentity_2 (by traceDivisibilityY)
  have hIndepIdentity_138 : Indep D (pairVariables X E') :=
    indepInProof_12 (indepInProof_2 iX (by rw [hD]; traceDivisibilityY)) (indepInProof_2 frameFrame.2 (submoduleInjective_2 _ _)).symm
  have hIndepIdentity_114 : Indep E (pairVariables X E') :=
    indepInProof_12 (indepInProof_2 iX (by traceDivisibilityY)) (indepInProof_2 hBoundedDegreeIdentity_2 (submoduleInjective_2 X₁ E')).symm
  have oneLeMulOfOneLeOfOneLe_2 := (eqvRefl.isCentered E subInProof_14).smul (hiN s.subringMembership s.lam)
  have boundRange := (eqvRefl.isCentered D frameFrame.1).smul (hiN s.subringMembership s.lam)
  have submoduleZMod := submoduleMatrix_33 eqvRefl.eqv subInProof_14 (submoduleInjectiveSubmodule _) (hiN s.subringMembership s.lam)
  have mvPolynomialLam := submoduleMatrix_33 eqvRefl.eqv frameFrame.1 (submoduleInjectiveSubmodule _) (hiN s.subringMembership s.lam)
  have f1 := (submoduleMatrix_33 eqvRefl.eqv eInProof (submoduleInjectiveSubmodule _) (hiN s.subringMembership s.lam)).mono (submoduleInjective_2 X₁ E')
  have f2 := (submoduleMatrix_33 eqvRefl.eqv eInProof (submoduleInjectiveSubmodule _) (hiN s.subringMembership s.lam)).mono (submoduleInjective_2 X E')
  have fa := (hS.eqv.aevalEqU (indepInProof_7 (V := fun ω => -(p * lieLeNorm E' ω)) hIndepIff_68 hIndepEqElim_2 (by traceDivisibilityY)).1).mono
    (by traceDivisibilityY : IsDeterminedBy (mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm E' ω)) (pairVariables X₁ E'))
  have fb := (hS.eqv.aevalEqU eqvInProof_51).mono (submoduleInjective X E')
  have traceEqZero := (hS.eqv.aevalEqU hIndepIff_68).mono (submoduleInjective X₁ E')
  have fl : hiN s.subringMembership s.lam • T.G j D ⊞₂ hiN s.subringMembership s.lam • T.G j E' =
      hiN s.subringMembership s.lam • T.G j E ⊞₂ hiN s.subringMembership s.lam • T.G j E' := by
    rw [← boxIdentity, ← boxIdentity,
      ← T.hLe_15 j hj.le D E' (finTwoArrowEquivLinearIndependent frameFrame.1 eInProof (indepInProof_2 frameFrame.2 (submoduleInjective_2 _ _)))]
    congr 3
    funext ω
    simp [hD, mvPolynomialPolynomial_2, zModIdentity_13]
  have k1Impl := distBound_18 (yo (mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm E' ω)) ⊞₂ hiN s.subringMembership s.lam • T.G j D)
    (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j D) (hiN s.subringMembership s.lam • T.G j E')
  rw [distIdentityHyEq frameFrame.2 boundRange mvPolynomialLam fa f1, distIdentityHyEq hIndepIdentity_138 boundRange mvPolynomialLam fb f2, fl] at k1Impl
  have k2Impl := distBound_18 (yo X₁ ⊞₂ hiN s.subringMembership s.lam • T.G j E)
    (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j E) (hiN s.subringMembership s.lam • T.G j E')
  rw [distIdentityHyEq hBoundedDegreeIdentity_2 oneLeMulOfOneLeOfOneLe_2 submoduleZMod traceEqZero f1, distIdentityHyEq hIndepIdentity_114 oneLeMulOfOneLeOfOneLe_2 submoduleZMod fb f2] at k2Impl
  rw [← (distIdentity_3 hBoundedDegreeIdentity_2 oneLeMulOfOneLeOfOneLe_2 submoduleZMod (submoduleMatrixGt fa f1) (submoduleMatrixGt traceEqZero f1)).1, indepIndepGtEq hBoundedDegreeIdentity_2 oneLeMulOfOneLeOfOneLe_2 submoduleZMod fa f1,
    indepIndepGtEq hBoundedDegreeIdentity_2 oneLeMulOfOneLeOfOneLe_2 submoduleZMod traceEqZero f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (k1Impl.trans h1) (k2Impl.trans h2))).trans
    (by linarith)

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
