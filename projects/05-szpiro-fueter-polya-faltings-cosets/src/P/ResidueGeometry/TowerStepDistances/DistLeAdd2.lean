module
public import P.ResidueGeometry.TowerStepDistances.SubmoduleZMod
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData2
public import P.ResidueGeometry.TowerStepDistances.High

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
variable {s : Sc} {C₀ : ℕ} (h : Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData s n C₀ p) {T : TowerConstantsImpl W n s.lam (Arithmetic.ScaleRegime.subringMembership s)} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MixedSampleSpace → ZMod q) → W.M.F} (hS : submoduleInProof_7 T j δ yo) {ρ : ℝ≥0}
include h hS
theorem _root_.Arithmetic.ScaleRegime.lamGtLamIdentity (realInProof_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → IsUniformLocal E' → radius (ρ • T.q j E ⊞₂ s.lamIdentity • entropyFiltration W E') ≤ D)
    (hν : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (submoduleZMod_17 s.lamIdentity ρ yo E)) ≤ ν) :
    DistSubmoduleCondition (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lamIdentity • T.G (j + 1) E) (submoduleZMod_17 s.lamIdentity ρ yo) :=
    fun E' E hu => by
  obtain ⟨eInProof, subInProof_14, hBoundedDegreeIdentity_2⟩ := indepIff.1 hu
  obtain ⟨X, eqvInProof_51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have hIndepIdentity_74 := finTwoArrowEquivLinearIndependent eqvInProof_51 subInProof_14 (indepInProof_2 iX (submoduleInjective_2 _ _))
  obtain ⟨B, hComapEqHB, iMemRules⟩ := isRatLeSqrt (ZMod (p ^ n)) (eInProof.1.evalEqZero hIndepIdentity_74.1)
  have eqvRefl := T.hLtInProof_2 j hj
  have hValuationEqValuationIff := posGt_3 hIndepIdentity_74
  set arithmeticRoth := mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω with hAlgebraMapCoeff
  have fWImpl : IsDeterminedBy arithmeticRoth (pairVariables X E) := by rw [hAlgebraMapCoeff]; traceDivisibilityY
  have step : ∀ {B₁ A : MixedSampleSpace → ZMod (p ^ n)}, IsUniformLocal (pairVariables B₁ A) → Indep (pairVariables B₁ A) (pairVariables X E) →
      dist (projFixedByStabilizer (pairVariables A E) ((ρ • T.q j B₁ ⊞₂ s.lamIdentity • entropyFiltration W fun ω => A ω + B₁ ω) ⊞₂ mvPolynomialEqDet s.lamIdentity ρ yo X E))
        (s.lamIdentity • T.G (j + 1) A ⊞₂ submoduleZMod_17 s.lamIdentity ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.lamIdentity • entropyFiltration W fun ω => A ω + B₁ ω) ⊞₂ mvPolynomialEqDet s.lamIdentity ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo arithmeticRoth) ⊞₂ s.lamIdentity • entropyFiltration W (pairVariables (fun ω => A ω + B₁ ω) X) := fun {B₁ A} hProdIdentity_3 mvPolynomialInProof_1032 => by
    obtain ⟨hIndepIff_23, powMemMem, i₁⟩ := indepIff.1 hProdIdentity_3
    obtain ⟨uS, algebraMapIdeal⟩ := shift powMemMem i₁.symm (submoduleInjectiveSubmodule B₁)
    have instValuationSubringMax := (eqvRefl.isCentered _ hIndepIff_23).smul ρ
    have hLamEqLamSubmodule := (matrixCondition (W := W) uS.1).smul s.lamIdentity
    have algebraMapIdentity_5 : IsFixedByStabilizer (pairVariables B₁ A) (ρ • T.q j B₁) := submoduleMatrix_33 eqvRefl.eqv hIndepIff_23 (submoduleInjective _ _) ρ
    have submoduleZMod_2 : IsFixedByStabilizer (pairVariables B₁ A) (s.lamIdentity • entropyFiltration W fun ω => A ω + B₁ ω) := submoduleMatrix_33 eqvSubmodule uS (by traceDivisibilityY) _
    have casesZero := (polynomialIffMatrixCondition algebraMapIdeal.symm instValuationSubringMax (submoduleMatrix_33 eqvRefl.eqv hIndepIff_23 (submoduleInjectiveSubmodule _) ρ) (submoduleMatrix_7 (submoduleMatrix_3 uS.1) s.lamIdentity)).2 hLamEqLamSubmodule
    constructor
    · have e := addIdentity_17 (eqvSmul eqvRefl.eqv ρ) s.lamIdentity (finTwoArrowEquivLinearIndependent powMemMem hIndepIff_23 i₁.symm)
      obtain ⟨n₄, rationalInProof_4⟩ := T.hLamGt j hj ρ hρ A powMemMem
      have e' := submoduleZModIdentity_10 s.lamIdentity ρ hS.eqv hIndepIdentity_74
      have := distLeMul_17 mvPolynomialInProof_1032 (submoduleInjective_2 _ _) (submoduleInjective_2 _ _) (submoduleMatrixGt algebraMapIdentity_5 submoduleZMod_2) (submoduleMatrix_75 s.lamIdentity ρ hS.eqv hIndepIdentity_74) casesZero (e ▸ n₄)
        (hD _ _ hIndepIff_23 uS) (e' ▸ hν E subInProof_14)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((distBound_18 _ _ _).trans (Real.le_sqrt_of_sq_le rationalInProof_4)))
    · rw [mvPolynomialEqDet, ← (distIdentity_2 mvPolynomialInProof_1032 instValuationSubringMax hLamEqLamSubmodule casesZero algebraMapIdentity_5 submoduleZMod_2 (submoduleMatrix_33 hS.eqv hValuationEqValuationIff fWImpl ρ)
        (submoduleMatrix_33 eqvSubmodule eqvInProof_51 (submoduleInjective _ _) _)).2.2, (entropyFiltration_pair_and_orthogonal_of_indep (mvPolynomialInProof_1032.mono (by traceDivisibilityY) (submoduleInjective _ _))).1, boxIdentity,
        boxIdentity]
  have i₀ : Indep (pairVariables B E') (pairVariables X E) := (iMemRules.elimInProof (iX.elimInProof hBoundedDegreeIdentity_2).2).1
  have u₀ := finTwoArrowEquivLinearIndependent hComapEqHB eInProof (indepInProof_2 iMemRules (submoduleInjective _ _))
  obtain ⟨u₁, i₁⟩ : IsUniformLocal (pairVariables (fun ω => B ω + (submoduleInProof_2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pairVariables (fun ω => B ω + (submoduleInProof_2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) (pairVariables X E) :=
    shift (f := fun ω => (submoduleInProof_2 _ (lieLeNorm X) ω - E ω, E ω)) u₀ i₀ (by traceDivisibilityY)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_eq_proof_type : entropyFiltration W (pairVariables (fun ω => (E' ω + E ω) + (B ω + (submoduleInProof_2 _ (lieLeNorm X) ω - E ω))) X) =
      entropyFiltration W (pairVariables (fun ω => E' ω + B ω) X) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pairVariables, Prod.mk.injEq, submoduleInProof_2, lieLeNorm] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : IsDeterminedBy (pairVariables E' E) (pairVariables (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have hIndepIdentity_53 : Indep B arithmeticRoth := indepInProof_2 iMemRules (zInProof_2 fWImpl (submoduleInjective_2 _ _))
  have totalDegreeIffEval := hS.totalDegreeIffEval arithmeticRoth hValuationEqValuationIff B hComapEqHB hIndepIdentity_53
  have wrap := (submoduleZModLePow eqvInProof_51 (V := fun ω => -lieLeNorm E ω) (indepInProof_2 iX (by traceDivisibilityY)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using qBound E ω).trans realInProof_31
  have dq := isOpenMemTarget h.powBoundLamLe h.logBound_27 eqvRefl.eqv (valuationIffComap.1 (T.diagonalLePow j hj)) (indepIff.1 u₁).1
    (shift (f := fun ω => ((arithmeticRoth ω).val : ZMod (p ^ n))) hComapEqHB hIndepIdentity_53 (by traceDivisibilityY)).1
    ((measureRealMonoSubmoduleLe fun ω hNeInProof hw => hNeInProof (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zModIdentity_13] at this
      rw [submoduleInProof_2, sub_eq_add_neg, ← this, lieLeNorm, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.ncardCard 3, h.ncardCard 4])))
  have existsMatrixFull : dist (ρ • (T.q j (fun ω => B ω + (submoduleInProof_2 _ (lieLeNorm X) ω - E ω)) ⊞₂ yo arithmeticRoth) ⊞₂
      s.lamIdentity • entropyFiltration W (pairVariables (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo arithmeticRoth) ⊞₂ s.lamIdentity • entropyFiltration W (pairVariables (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (distBound_18 _ _ _).trans ?_
    rw [RadialMetricAction.distIdentity]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((distBound_18 _ _ _).trans dq) totalDegreeIffEval).trans ?_)) ρ.coe_nonneg
    linarith [h.mulLeOne_3 h.lamBound_17.2]
  rw [b₀] at a₀
  rw [b₁, statement_eq_proof_type, projMonoEq (Z' := pairVariables E' E) (by traceDivisibilityY) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((distBound_12 _ _ _).trans existsMatrixFull)) a₀).trans_eq (by ring))
theorem _root_.Arithmetic.ScaleRegime.distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : SubmoduleZModIndepLamData T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} {E : MixedSampleSpace → ZMod (p ^ n)}
    (eqvInProof_51 : IsUniformLocal X) (subInProof_14 : IsUniformLocal E) (hi : Indep X (pairVariables E X')) (hat : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))) (submoduleZMod_17 s.lamIdentity ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indepInProof_7 (V := lieLeNorm X') eqvInProof_51 hi (by traceDivisibilityY)
  have hIndepIdentity_49 := finTwoArrowEquivLinearIndependent hValuationEqValuationIff subInProof_14 (indepInProof_2 subtypeRange (submoduleInjective _ _))
  have xMembership_2 : IsDeterminedBy X (pairVariables (mvPolynomialPolynomial_2 X (lieLeNorm X')) X') := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, mvPolynomialPolynomial_2, lieLeNorm] at e
    simpa [e.2] using e.1
  rw [submoduleZModIdentity_10 s.lamIdentity ρ hS.eqv hIndepIdentity_49, ← resEq subtypeRange (submoduleInjective _ _) (submoduleMatrix_75 s.lamIdentity ρ hS.eqv hIndepIdentity_49),
    ← resEq subtypeRange (submoduleInjective_2 _ _) (submoduleMatrixGt (submoduleMatrix_33 hS.eqv eqvInProof_51 xMembership_2 ρ) (submoduleMatrix_33 eqvSubmodule hValuationEqValuationIff (submoduleInjective _ _) _))]
  refine (distBound_12 _ _ _).trans ((distBound_18 _ _ _).trans ?_)
  rw [RadialMetricAction.distIdentity]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : MixedSampleSpace → ℤ := fun ω => if E ω = submoduleInProof_2 _ (lieLeNorm X') ω then lieLeNorm X' ω - lieLeNorm E ω else 0 with hV
  have fVImpl : IsDeterminedBy V (pairVariables E X') := by rw [hV]; traceDivisibilityY
  have one := hP.one X V eqvInProof_51 (indepInProof_2 hi fVImpl) fun ω => by
    have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBound_3 E ω
    have h₂ := qBound_3 X' ω
    have h₃ := neZeroSubmoduleLe E ω
    have h₄ := neZeroSubmoduleLe X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zModIdentity_13, e, submoduleInProof_2, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := isOpenMemTarget h.powBoundLamLe hq hS.eqv hS.up (indepInProof_7 eqvInProof_51 hi fVImpl).1 (posGt_3 hIndepIdentity_49)
    ((measureRealMonoSubmoduleLe fun ω hNeInProof e => hNeInProof (by simp only [mvPolynomialPolynomial_2, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X (lieLeNorm X')) fun ω => -lieLeNorm E ω)) (yo (mvPolynomialPolynomial_2 X V)),
    h.mulLeOne_3 h.lamBound_17.2]
end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
