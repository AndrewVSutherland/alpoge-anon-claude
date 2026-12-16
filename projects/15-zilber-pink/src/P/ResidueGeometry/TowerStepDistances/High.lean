module

public import P.ResidueGeometry.TowerStepDistances.SubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : TowerConstantsImpl W n lam η} {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : DistSubmoduleCondition δ₁ yh fun E => lam.toNNReal • entropyFiltration W E)
    (mapsToIdentity : ∀ E E', IsUniformLocal (pairVariables E E') →
      dist (c • T.G j E' ⊞₂ yh (isHomogeneousMemAlgebraMap E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → IsUniformLocal E' →
      radius (lam.toNNReal • entropyFiltration W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, IsUniformLocal E → radius (polynomialIff (yh E)) ≤ ν) :
    DistSubmoduleCondition (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨subInProof_14, eInProof, hIndepIdentity_13⟩ := indepIff.1 hu
  obtain ⟨E'', hIndepIffIdentity_10, i''⟩ := isRatLeSqrt (ZMod (p ^ n)) hu.1
  have i₁ := indepInProof_12 i'' hIndepIdentity_13
  have hIndepIdentity_129 := indepInProof_2 i'' (submoduleInjective _ _)
  obtain ⟨affineInProof, iL⟩ : IsUniformLocal (isHomogeneousMemAlgebraMap E' E'' p) ∧ Indep (isHomogeneousMemAlgebraMap E' E'' p) (pairVariables E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) eInProof i₁ (by traceDivisibilityY)
  have hIndepIdentity_149 := indepInProof_2 iL (submoduleInjective _ _)
  have i₂ := indepInProof_12 i₁ hIndepIdentity_129
  have i₃ := indepInProof_12 iL hIndepIdentity_129
  obtain ⟨powMemMem, iA⟩ := shift subInProof_14 i₂ (submoduleInjective E' E'')
  obtain ⟨hComapEqHB, iMemRules⟩ := shift subInProof_14 i₃ (submoduleInjective (isHomogeneousMemAlgebraMap E' E'' p) E'')
  have hEIdentity_5 : IsDeterminedBy (pairVariables (isHomogeneousMemAlgebraMap E' E'' p) E'') (pairVariables E' E'') := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    simp [isHomogeneousMemAlgebraMap, e.1, e.2]
  have hIndepIdentity_7 := indepInProof_2 iA hEIdentity_5
  have submoduleValuationSubring := indepInProof_12 (indepInProof_12 hIndepIdentity_7 hIndepIdentity_149) (indepInProof_2 hIndepIdentity_7 (submoduleInjective _ _))
  have arithmeticConstantTuple := indepInProof_12 (indepInProof_12 iMemRules hIndepIdentity_149) (indepInProof_2 iMemRules (submoduleInjective _ _))
  have sBImpl := indepInProof_2 (indepInProof_12 iMemRules hIndepIdentity_149) (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))
  have toNNRealInProof := indepInProof_2 (indepInProof_12 i₃ hIndepIdentity_149) (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))
  have hLamEqLamSubmodule := (matrixCondition (W := W) affineInProof.1).smul lam.toNNReal
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  have realInProof_41 := (eqvRefl.isCentered _ hIndepIffIdentity_10).smul c
  have R1Impl : ∀ A, IsUniformLocal A → Indep (isHomogeneousMemAlgebraMap E' E'' p) (pairVariables E'' A) →
      lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A powMemMem hi =>
    (distIdentity_3 hi hLamEqLamSubmodule (submoduleMatrix_7 (submoduleMatrix_3 affineInProof.1) _) (submoduleMatrix_33 eqvRefl.eqv hIndepIffIdentity_10 (submoduleInjective _ _) c)
      ((hy.aevalEqU powMemMem).mono (submoduleInjective_2 _ _))).2
  have R2Impl : ∀ A, IsUniformLocal A → Indep E'' (pairVariables (isHomogeneousMemAlgebraMap E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E' E'' p)) =
        (lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A powMemMem hi => by
    rw [boxMidIdentityEq (yh A), (distIdentity_3 hi realInProof_41 (submoduleMatrix_33 eqvRefl.eqv hIndepIffIdentity_10 (submoduleInjectiveSubmodule _) c)
      (submoduleMatrix_7 ((submoduleMatrix_3 affineInProof.1).mono (submoduleInjective _ _)) _) ((hy.aevalEqU powMemMem).mono (submoduleInjective_2 _ _))).2,
      boxMidIdentityEq (c • T.G j E'')]
  have line := T.lamInProof_13 j hj c hc E' E'' (finTwoArrowEquivLinearIndependent eInProof hIndepIffIdentity_10 (indepInProof_2 i₁ (submoduleInjective _ _)))
  have fx := submoduleMatrixGt (submoduleMatrix_7 ((submoduleMatrix_3 affineInProof.1).mono (zInProof_2 (submoduleInjective _ _) hEIdentity_5)) lam.toNNReal)
      (submoduleMatrix_33 eqvRefl.eqv hIndepIffIdentity_10 (submoduleInjective_2 _ _) c)
  have casesZero := (polynomialIffMatrixCondition hIndepIdentity_149 hLamEqLamSubmodule (submoduleMatrix_7 (submoduleMatrix_3 affineInProof.1) _)
    (submoduleMatrix_33 eqvRefl.eqv hIndepIffIdentity_10 (submoduleInjectiveSubmodule _) c)).2 realInProof_41
  have existsNumberFieldFinrank : IsPolarToInvariants (projFixedByStabilizer E' (lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.eqvReflInd j hj).isCentered _ eInProof).smul _
  have proj : ∀ A, IsUniformLocal A → Indep (pairVariables E' E'') A →
      dist (projFixedByStabilizer (pairVariables E' A) ((lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A powMemMem hi => by
    have := distLeMul_17 (D := D) (ν := ν) hi (submoduleInjective E' E'') (submoduleInjectiveSubmodule A) fx
      (hy.aevalEqU powMemMem) casesZero existsNumberFieldFinrank
      (hD _ _ affineInProof hIndepIffIdentity_10) (by rw [uIdentity_4 (hy.aevalEqU powMemMem)]; exact hν A powMemMem)
    rwa [line, uIdentity_4 (hy.aevalEqU powMemMem)] at this
  have part : IsDeterminedBy (pairVariables E' E) (pairVariables E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ powMemMem iA.symm
  rw [projMonoEq (by traceDivisibilityY) part] at d₁
  have d₂ := proj E subInProof_14 i₂.symm
  have hδ₂ := dist_nonneg.trans (mapsToIdentity E E'' (finTwoArrowEquivLinearIndependent subInProof_14 hIndepIffIdentity_10 hIndepIdentity_129.symm))
  rw [boxMidIdentityEq (yh _), boxMidIdentityEq (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((distBound_12 (pairVariables E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have hEIdentity_7 : isHomogeneousMemAlgebraMap (fun ω => E ω + E' ω) E'' p = fun ω => E ω + isHomogeneousMemAlgebraMap E' E'' p ω :=
    funext fun ω => by simp only [isHomogeneousMemAlgebraMap]; ring
  have pAImpl := mapsToIdentity _ _ (finTwoArrowEquivLinearIndependent powMemMem hIndepIffIdentity_10 (indepInProof_2 iA (submoduleInjective_2 _ _)))
  rw [hEIdentity_7] at pAImpl
  have lieInProof_16 := up E (isHomogeneousMemAlgebraMap E' E'' p) (finTwoArrowEquivLinearIndependent subInProof_14 affineInProof (indepInProof_2 i₃ (submoduleInjective _ _)))
  rw [← R1Impl _ powMemMem submoduleValuationSubring, ← R2Impl E subInProof_14 toNNRealInProof]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((distBound_17 _ _ _).trans ((dist_comm _ _).trans_le pAImpl))
    (show _ ≤ δ₁ by rw [R1Impl _ hComapEqHB arithmeticConstantTuple, ← R2Impl _ hComapEqHB sBImpl]; exact (distBound_17 _ _ _).trans lieInProof_16)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p) {T : TowerConstantsImpl W n s.lam s.subringMembership} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MixedSampleSpace → ZMod q) → W.M.F} (hS : submoduleInProof_7 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (realInProof_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → IsUniformLocal E' → radius (ρ • T.q j E ⊞₂ s.lamIdentity • entropyFiltration W E') ≤ D)
    (hν : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (submoduleZMod_17 s.lamIdentity ρ yo E)) ≤ ν) :
    DistSubmoduleCondition (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.lamIdentity • T.G (j + 1) E) (submoduleZMod_17 s.lamIdentity ρ yo) := by
  intro A B hu
  simp only [Sc.lamIdentity] at hD hν ⊢
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 hu
  obtain ⟨W', hValuationEqValuationIff, subtypeRange⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨C₀, submoduleInProof_74, iC⟩ := isRatLeSqrt (ZMod (p ^ n)) (hValuationEqValuationIff.1.evalEqZero hu.1)
  have hIndepIdentity_127 : Indep W' B := indepInProof_2 subtypeRange (submoduleInjective_2 _ _)
  have eqvInProof_51 := indepInProof_7 (V := lieLeNorm B) hValuationEqValuationIff hIndepIdentity_127 (by traceDivisibilityY)
  have hEInProof_13 := finTwoArrowEquivLinearIndependent eqvInProof_51.1 hComapEqHB eqvInProof_51.2
  have hIndepIdentity_7 := indepInProof_12 (indepInProof_2 subtypeRange (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))) hHBIdentity.symm
  obtain ⟨uS, algebraMapIdeal⟩ := shift powMemMem hIndepIdentity_7 (submoduleInjective_2 W' B)
  obtain ⟨hShiftZMod_4, hShiftZMod_3⟩ := shift (f := fun ω => ((mvPolynomialPolynomial_2 W' (lieLeNorm B) ω).val - B ω : ZMod (p ^ n))) submoduleInProof_74 iC
    fun ω ω' e => by simp only [pairVariables, Prod.mk.injEq] at e; simp only [mvPolynomialPolynomial_2, lieLeNorm, e.1, e.2.2]
  obtain ⟨mvPolynomialInProof_95, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) submoduleInProof_74
    (indepInProof_2 iC (submoduleInjective _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : MixedSampleSpace → ZMod (p ^ n)}, Indep C' (pairVariables A' (pairVariables W' B)) → Indep A' (pairVariables W' B) →
      Indep (pairVariables A' C') (pairVariables W' B) := fun h h' =>
    indepInProof_3 (h.elimInProof h').1 (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))
  have b₀ := base (indepInProof_2 iC (by traceDivisibilityY)) hIndepIdentity_7
  have b₁ := base (indepInProof_2 hShiftZMod_3 (by traceDivisibilityY)) algebraMapIdeal
  have aevalEqZero := T.hLamGt j hj ρ hρ
  have ofRealIdentity_5 := T.hLtInProof_2 j hj
  have side : ∀ A' C', IsUniformLocal A' → IsUniformLocal C' → Indep A' C' → Indep (pairVariables A' C') (pairVariables W' B) →
      dist (shiftProj W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ submoduleZMod_17 s.lam.toNNReal ρ yo B)
        (projFixedByStabilizer (pairVariables A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • entropyFiltration W fun ω => A' ω + C' ω) ⊞₂
          mvPolynomialEqDet s.lam.toNNReal ρ yo (mvPolynomialPolynomial_2 W' (lieLeNorm B)) B)) ≤
          √(2 * D * ν) := fun A' C' hNegNeZeroIdentity eInProof_7 hIntegrable_3 b => by
    obtain ⟨hShift_8, hShift_10⟩ := shift hNegNeZeroIdentity hIntegrable_3 (submoduleInjectiveSubmodule C')
    have mvPolynomialInProof_5 := addIdentity_17 (eqvSmul ofRealIdentity_5.eqv ρ) s.lam.toNNReal (finTwoArrowEquivLinearIndependent hNegNeZeroIdentity eInProof_7 hIntegrable_3)
    have := distLeMul_17 (D := D) (ν := ν) (indepInProof_2 b (by traceDivisibilityY))
      (submoduleInjective A' C') (submoduleInjective_2 _ B)
      (submoduleMatrixGt (submoduleMatrix_33 ofRealIdentity_5.eqv eInProof_7 (submoduleInjective_2 _ _) ρ) (submoduleMatrix_33 eqvSubmodule hShift_8 (by traceDivisibilityY) _))
      (submoduleMatrix_75 _ ρ hS.eqv hEInProof_13) ((polynomialIffMatrixCondition hShift_10.symm ((ofRealIdentity_5.isCentered _ eInProof_7).smul ρ)
        (submoduleMatrix_33 ofRealIdentity_5.eqv eInProof_7 (submoduleInjectiveSubmodule _) ρ) (submoduleMatrix_33 eqvSubmodule hShift_8 (submoduleInjectiveSubmodule _) _)).2
          ((matrixCondition hShift_8.1).smul _))
      (by have := (aevalEqZero A' hNegNeZeroIdentity).1; rwa [mvPolynomialInProof_5] at this) (hD _ _ eInProof_7 hShift_8)
      (by have := hν B hComapEqHB; rwa [submoduleZModIdentity_10 _ ρ hS.eqv hEInProof_13] at this)
    rw [dist_comm, mvPolynomialInProof_5, submoduleZModIdentity_10 _ ρ hS.eqv hEInProof_13]
    exact this
  have d₀ := side A C₀ powMemMem submoduleInProof_74 (indepInProof_2 iC (by traceDivisibilityY)).symm b₀
  have d₁ := side _ _ uS hShiftZMod_4 (indepInProof_2 hShiftZMod_3 (by traceDivisibilityY)).symm b₁
  rw [projMonoEq (Z := pairVariables (fun ω => A ω + B ω) B) (Z' := pairVariables A B) (by traceDivisibilityY) (fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have zMod_8 : ∀ A' C', IsUniformLocal A' → IsUniformLocal C' → Indep A' C' →
      Indep (pairVariables A' C') (pairVariables W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • entropyFiltration W fun ω => A' ω + C' ω) ⊞₂
          mvPolynomialEqDet s.lam.toNNReal ρ yo (mvPolynomialPolynomial_2 W' (lieLeNorm B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • entropyFiltration W (pairVariables (fun ω => A' ω + C' ω) (mvPolynomialPolynomial_2 W' (lieLeNorm B))) :=
      fun A' C' hNegNeZeroIdentity eInProof_7 hIntegrable_3 b => by
    obtain ⟨hShift_8, hShift_10⟩ := shift hNegNeZeroIdentity hIntegrable_3 (submoduleInjectiveSubmodule C')
    have i := indepInProof_2 (indepInProof_3 b
      (by traceDivisibilityY : IsDeterminedBy (pairVariables C' fun ω => A' ω + C' ω) (pairVariables A' C')))
      (by traceDivisibilityY : IsDeterminedBy (pairVariables W' (mvPolynomialPolynomial_2 W' (lieLeNorm B))) (pairVariables W' B))
    have hW : mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 W' (lieLeNorm B)) (fun ω => -lieLeNorm B ω) = W' :=
      funext fun ω => by simp only [mvPolynomialPolynomial_2]; push_cast; ring
    rw [mvPolynomialEqDet, hW, ← (distIdentity_2 i ((ofRealIdentity_5.isCentered _ eInProof_7).smul ρ) ((matrixCondition hShift_8.1).smul _)
      ((polynomialIffMatrixCondition hShift_10.symm ((ofRealIdentity_5.isCentered _ eInProof_7).smul ρ) (submoduleMatrix_33 ofRealIdentity_5.eqv eInProof_7 (submoduleInjectiveSubmodule _) ρ)
        (submoduleMatrix_33 eqvSubmodule hShift_8 (submoduleInjectiveSubmodule _) _)).2 ((matrixCondition hShift_8.1).smul _))
      (submoduleMatrix_33 ofRealIdentity_5.eqv eInProof_7 (submoduleInjective _ _) ρ) (submoduleMatrix_33 eqvSubmodule hShift_8 (submoduleInjective_2 _ _) _)
      (submoduleMatrix_33 hS.eqv hValuationEqValuationIff (submoduleInjective _ _) ρ) (submoduleMatrix_33 eqvSubmodule eqvInProof_51.1 (submoduleInjective_2 _ _) _)).2.2,
      ← boxIdentity, ← boxIdentity,
      ← (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_2 (indepInProof_3 i (submoduleInjective_2 _ _)) (submoduleInjective_2 _ _))).1]
  have hF : entropyFiltration W (pairVariables (fun ω => A ω + B ω + (C₀ ω + ((mvPolynomialPolynomial_2 W' (lieLeNorm B) ω).val - B ω : ZMod (p ^ n))))
      (mvPolynomialPolynomial_2 W' (lieLeNorm B))) =
      entropyFiltration W (pairVariables (fun ω => A ω + C₀ ω) (mvPolynomialPolynomial_2 W' (lieLeNorm B))) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [pairVariables, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (distBound_12 (pairVariables A B) _ _).trans_eq (congrArg₂ dist
    (zMod_8 _ _ uS hShiftZMod_4 (indepInProof_2 hShiftZMod_3 (by traceDivisibilityY)).symm b₁)
    (zMod_8 A C₀ powMemMem submoduleInProof_74 (indepInProof_2 iC (by traceDivisibilityY)).symm b₀))
  rw [hF] at core
  have finrankEqProd := isOpenMemTarget (by linarith [h.powBoundInProof_9]) h.logBound_27 ofRealIdentity_5.eqv (valuationIffComap.1 (T.diagonalLePow j hj)) hShiftZMod_4 mvPolynomialInProof_95
    ((measureRealMonoSubmoduleLe (B := fun ω => lieLeNorm (mvPolynomialPolynomial_2 W' (lieLeNorm B)) ω ≠ lieLeNorm W' ω + lieLeNorm B ω) fun ω hNeInProof heq => hNeInProof (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [lieLeNorm, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((submoduleZModLePow (V := lieLeNorm B) hValuationEqValuationIff (indepInProof_2 hIndepIdentity_127 (by traceDivisibilityY)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast qBound B ω).trans (realInProof_31.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.powBoundInProof_9]))
          (inv_le_one_of_one_le₀ (by linarith [h.powBoundInProof_9])) (by norm_num)))))
  have kw := h.mulLeOne_3 h.lamBound_17.2
  have constantSizeCInProof : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((distBound_18 _ _ (yo W')).trans finrankEqProd)
    (hS.totalDegreeIffEval W' hValuationEqValuationIff C₀ submoduleInProof_74 (indepInProof_2 iC (submoduleInjective _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (aevalEqZero _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (aevalEqZero A powMemMem).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((distBound_18 _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((distBound_18 _ _ _).trans
      ((RadialMetricAction.distIdentity _ _ _).trans_le (mul_le_mul_of_nonneg_left constantSizeCInProof ρ.coe_nonneg))))) d₀)))
        ((distBound_18 _ _ _).trans g₀)).trans_eq (by ring))

theorem distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : SubmoduleZModIndepLamData T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} {E : MixedSampleSpace → ZMod (p ^ n)}
    (eqvInProof_51 : IsUniformLocal X) (subInProof_14 : IsUniformLocal E) (hi : Indep X (pairVariables E X'))
    (hat : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))) (submoduleZMod_17 s.lamIdentity ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨setoidInProof_20, iY⟩ := indepInProof_7 (V := lieLeNorm X') eqvInProof_51 hi (by traceDivisibilityY)
  have hIndepIdentity_139 := finTwoArrowEquivLinearIndependent setoidInProof_20 subInProof_14 (indepInProof_2 iY (submoduleInjective _ _))
  rw [submoduleZModIdentity_10 s.lamIdentity ρ hS.eqv hIndepIdentity_139, ← resEq iY (submoduleInjective E X') (submoduleMatrix_75 s.lamIdentity ρ hS.eqv hIndepIdentity_139), mvPolynomialEqDet,
    ← resEq hi (submoduleInjective_2 E X') (submoduleMatrixGt (submoduleMatrix_33 hS.eqv eqvInProof_51 (submoduleInjective _ _) ρ)
      (submoduleMatrix_33 eqvSubmodule setoidInProof_20 (by traceDivisibilityY) s.lamIdentity))]
  refine (distBound_12 _ _ _).trans ((distBound_18 _ _ _).trans ?_)
  rw [RadialMetricAction.distIdentity]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X (lieLeNorm X')) (fun ω => -lieLeNorm E ω) =
    mvPolynomialPolynomial_2 X (fun ω => lieLeNorm X' ω - lieLeNorm E ω) from funext fun ω => by simp only [mvPolynomialPolynomial_2]; push_cast; ring]
  have mapsToIdentity := hP.one X (fun ω => lieLeNorm X' ω - lieLeNorm (submoduleInProof_2 (p ^ n) (lieLeNorm X')) ω) eqvInProof_51
    (indepInProof_2 hi (by traceDivisibilityY)) fun ω => by
    have h₁ : (lieLeNorm (submoduleInProof_2 (p ^ n) (lieLeNorm X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBound_3 _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zModIdentity_13]
      simp [submoduleInProof_2]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [qBound_3 X' ω, neZeroSubmoduleLe (submoduleInProof_2 (p ^ n) (lieLeNorm X')) ω, neZeroSubmoduleLe X' ω]
  have finrankEqProd := isOpenMemTarget (by linarith [h.powBoundInProof_9]) hq hS.eqv hS.up
    (indepInProof_7 (V := (fun ω => lieLeNorm X' ω - lieLeNorm (submoduleInProof_2 (p ^ n) (lieLeNorm X')) ω)) eqvInProof_51 hi (by traceDivisibilityY)).1
    (indepInProof_7 (V := (fun ω => lieLeNorm X' ω - lieLeNorm E ω)) eqvInProof_51 hi (by traceDivisibilityY)).1
    ((measureRealMonoSubmoduleLe fun ω hNeInProof heq => hNeInProof (by simp only [mvPolynomialPolynomial_2, lieLeNorm, heq])).trans hat)
  have kw := h.mulLeOne_3 h.lamBound_17.2
  have := dist_triangle (yo X) (yo (mvPolynomialPolynomial_2 X (fun ω => lieLeNorm X' ω - lieLeNorm (submoduleInProof_2 (p ^ n) (lieLeNorm X')) ω)))
    (yo (mvPolynomialPolynomial_2 X (fun ω => lieLeNorm X' ω - lieLeNorm E ω)))
  rw [dist_comm] at mapsToIdentity
  linarith

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
