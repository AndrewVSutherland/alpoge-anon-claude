module

public import P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

section Defs
variable {K : Type} [Field K] {W : GaussianGeometry K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (MixedSampleSpace → ZMod q) → W.M.F)

def mvPolynomialEqDet (X : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod P) : W.M.F := ρ • yo (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) ⊞₂ l • entropyFiltration W X
open Classical in
def submoduleZMod_17 (E : MixedSampleSpace → ZMod P) : W.M.F :=
  if h : ∃ X : MixedSampleSpace → ZMod q, IsUniformLocal (pairVariables X E) then projFixedByStabilizer E (mvPolynomialEqDet l ρ yo h.choose E) else 0

private theorem indepGt_26 {Δ : Type} {X : MixedSampleSpace → ZMod q} {A : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X A)
    (f : Δ → ℤ) : IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => f (A ω)) ∧ Indep (mvPolynomialPolynomial_2 X fun ω => f (A ω)) A :=
  hi.mvPolynomialDvdAeval hX fun c => Equiv.addRight (f c : ZMod q)

private theorem indepGt_29 {m : ℕ} (E : MixedSampleSpace → ZMod m) : IsDeterminedBy (fun ω => -lieLeNorm E ω) E :=
  fun ω ω' e => by simp only [lieLeNorm]; rw [e]

omit [NeZero q] in
private theorem injGt {Δ : Type} {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} {V : MixedSampleSpace → ℤ} (hV : IsDeterminedBy V Z) :
    IsDeterminedBy (mvPolynomialPolynomial_2 X V) (pairVariables X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [mvPolynomialPolynomial_2, h₁, hV ω ω' h₂]

private theorem addGt_112 {Δ Θ : Type} [AddCommGroup Θ] (Z : MixedSampleSpace → Δ) (G : MixedSampleSpace → Θ) (c : Δ → Θ) :
    IsDeterminedBy (pairVariables Z fun ω => G ω + c (Z ω)) (pairVariables Z G) ∧
      IsDeterminedBy (pairVariables Z G) (pairVariables Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [pairVariables, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [pairVariables, h₁, h₂]

private theorem existsAdjoinRange {X : MixedSampleSpace → ZMod q} {E E' S : MixedSampleSpace → ZMod P} (hX : IsUniformLocal X)
    (hi : Indep X (pairVariables E E'))
    (hS : IsUniformLocal S ∧ Indep S E') (hf : IsDeterminedBy S (pairVariables E E')) : IsUniformLocal (pairVariables X S) ∧ Indep E' (pairVariables X S) :=
  ⟨indepIff.2 ⟨hX, hS.1, hi.mono (submoduleInjectiveSubmodule X) hf⟩,
    (Indep.elimInProof (hi.mono (submoduleInjectiveSubmodule X) (zInProof (submoduleInjective_2 E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : MixedSampleSpace → ZMod q} {E : MixedSampleSpace → ZMod P}
theorem posGt_3 (hu : IsUniformLocal (pairVariables X E)) : IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) :=
  (indepGt_26 (ExportDependsOnTheory.submoduleSubmoduleHA hu) (indepIff.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem submoduleMatrixGtSubmoduleZMod (hu : IsUniformLocal (pairVariables X E)) :
    IsFixedByStabilizer (pairVariables X E) (ρ • yo (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω)) ∧ IsFixedByStabilizer (pairVariables X E) (l • entropyFiltration W X) :=
  ⟨submoduleMatrix_33 hy (posGt_3 hu) (injGt (indepGt_29 E)) ρ,
    submoduleMatrix_7 ((submoduleMatrix_3 (ExportDependsOnTheory.submoduleSubmoduleHA hu).1).mono (submoduleInjective X E)) l⟩

theorem locIdentity_28 (hu : IsUniformLocal (pairVariables X E)) (g : mixedRenamingGroup) :
    g • mvPolynomialEqDet l ρ yo X E = mvPolynomialEqDet l ρ yo (moveVar g X) (moveVar g E) := by
  rw [mvPolynomialEqDet, mvPolynomialEqDet, isometrySmulLipschitzWithEq, smul_comm g ρ, hy g _ (posGt_3 hu), smul_comm g l,
    locIdentity g (ExportDependsOnTheory.submoduleSubmoduleHA hu).1]
  rfl

theorem submoduleMatrix_75 (hu : IsUniformLocal (pairVariables X E)) : IsFixedByStabilizer (pairVariables X E) (mvPolynomialEqDet l ρ yo X E) :=
  submoduleMatrixGt (submoduleMatrixGtSubmoduleZMod l ρ hy hu).1 (submoduleMatrixGtSubmoduleZMod l ρ hy hu).2

theorem submoduleZModIdentity_10 (hu : IsUniformLocal (pairVariables X E)) : submoduleZMod_17 l ρ yo E = projFixedByStabilizer E (mvPolynomialEqDet l ρ yo X E) := by
  have ex : ∃ X' : MixedSampleSpace → ZMod q, IsUniformLocal (pairVariables X' E) := ⟨X, hu⟩
  rw [submoduleZMod_17, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : moveVar g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc projFixedByStabilizer E (mvPolynomialEqDet l ρ yo ex.choose E) = projFixedByStabilizer E (g • mvPolynomialEqDet l ρ yo X E) := by
        rw [locIdentity_28 l ρ hy hu g, hE,
          show moveVar g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • projFixedByStabilizer E (mvPolynomialEqDet l ρ yo X E) := by rw [locIdentity_3, hE]
    _ = projFixedByStabilizer E (mvPolynomialEqDet l ρ yo X E) := submoduleMatrix_11 E _ g hE

theorem eqvSubmoduleZMod : Eqv (submoduleZMod_17 l ρ yo : (MixedSampleSpace → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isRatLeSqrt (ZMod q) hE.1
  have hu : IsUniformLocal (pairVariables X E) := indepIff.2 ⟨hX, hE, hi⟩
  rw [submoduleZModIdentity_10 l ρ hy hu, locIdentity_3, locIdentity_28 l ρ hy hu g]
  exact (submoduleZModIdentity_10 l ρ hy (X := moveVar g X) (E := moveVar g E) (hu.locInProof g)).symm

theorem submoduleZModIdentity_29 [W.IsDense] {Γ : Type} {Z : MixedSampleSpace → Γ} (hu : IsUniformLocal (pairVariables X E))
    (hi : Indep Z (pairVariables X E)) {a : W.M.F}
    (hN : IsPolarToInvariants a) (ha : IsFixedByStabilizer Z a) : a ⊞₂ submoduleZMod_17 l ρ yo E = projFixedByStabilizer (pairVariables Z E) (a ⊞₂ mvPolynomialEqDet l ρ yo X E) := by
  rw [submoduleZModIdentity_10 l ρ hy hu, distBoundUIdentityEq hi (submoduleInjective_2 X E) hN ha (submoduleMatrix_75 l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstantsImpl W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : SubmoduleZModIndepLamData T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem valueNonneg_149 (E : MixedSampleSpace → ZMod (p ^ n)) (ω : MixedSampleSpace) :
    (0 : ℝ) ≤ lieLeNorm E ω ∧ (lieLeNorm E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [lieLeNorm, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem derivIdealSheafIterate_pow_le : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem injInProof_4 (E E' : MixedSampleSpace → ZMod (p ^ n)) (s : ℤ) : IsDeterminedBy (isHomogeneousMemAlgebraMap E E' s) (pairVariables E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [isHomogeneousMemAlgebraMap, h₁, h₂]

omit [Fact p.Prime] in
private theorem indepInProof_30 (s : ℤ) {E E' : MixedSampleSpace → ZMod (p ^ n)} (hu : IsUniformLocal (pairVariables E E')) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) (hi : Indep X (pairVariables E E')) :
    IsUniformLocal (pairVariables X (isHomogeneousMemAlgebraMap E E' s)) ∧ Indep E' (pairVariables X (isHomogeneousMemAlgebraMap E E' s)) :=
  existsAdjoinRange (S := isHomogeneousMemAlgebraMap E E' s) hX hi ((indepIff.1 hu).2.2.mvPolynomialDvdAeval (ExportDependsOnTheory.submoduleSubmoduleHA hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (injInProof_4 E E' s)

include hy in
private theorem distBound_299 (s : ℤ) {E E' : MixedSampleSpace → ZMod (p ^ n)} {X X' : MixedSampleSpace → ZMod q}
    (h₁ : IsUniformLocal (pairVariables X (isHomogeneousMemAlgebraMap E E' s)) ∧ Indep E' (pairVariables X (isHomogeneousMemAlgebraMap E E' s)))
    (h₂ : IsUniformLocal (pairVariables X' E) ∧ Indep E' (pairVariables X' E)) {a : W.M.F} (hN : IsPolarToInvariants a) (ha : IsFixedByStabilizer E' a) :
    dist (a ⊞₂ submoduleZMod_17 l ρ yo (isHomogeneousMemAlgebraMap E E' s)) (a ⊞₂ submoduleZMod_17 l ρ yo E) ≤
      dist (a ⊞₂ mvPolynomialEqDet l ρ yo X (isHomogeneousMemAlgebraMap E E' s)) (a ⊞₂ mvPolynomialEqDet l ρ yo X' E) := by
  have h := addGt_112 E' E fun e => (s : ZMod (p ^ n)) * e
  rw [submoduleZModIdentity_29 l ρ hy h₁.1 h₁.2 hN ha, submoduleZModIdentity_29 l ρ hy h₂.1 h₂.2 hN ha,
    projMonoEq (Z := pairVariables E' (isHomogeneousMemAlgebraMap E E' s)) h.1 h.2]
  exact distBound_12 _ _ _

include hj hP hm

omit [W.IsDense] in
theorem distBound_253 {Δ : Type} {X : MixedSampleSpace → ZMod q} {A : MixedSampleSpace → Δ} {V : MixedSampleSpace → ℤ} {E : MixedSampleSpace → ZMod (p ^ n)}
    (hX : IsUniformLocal X) (hi : Indep X A) (hV : IsDeterminedBy V A) (hE : IsDeterminedBy E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvPolynomialPolynomial_2 X fun ω => V ω - lieLeNorm E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (submoduleInjectiveSubmodule X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - lieLeNorm E ω = V ω' - lieLeNorm E ω'
    rw [hV ω ω' e, lieLeNorm, lieLeNorm, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - lieLeNorm E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, lieLeNorm, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := valueNonneg_149 E ω
    have := size ω
    have := derivIdealSheafIterate_pow_le (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem distBound_264 {s : ℕ} (hs : s ≤ p) {E E' : MixedSampleSpace → ZMod (p ^ n)} {Y : MixedSampleSpace → ZMod q}
    (hY : IsUniformLocal Y) (hi : Indep Y (pairVariables E E')) :
    dist (yo (mvPolynomialPolynomial_2 Y fun ω => (lieLeNorm E ω + s * lieLeNorm E' ω) - lieLeNorm (isHomogeneousMemAlgebraMap E E' s) ω)) (yo Y) ≤ δ := by
  refine distBound_253 hj hP hm hY hi (fun ω ω' e => ?_) (injInProof_4 E E' s) (fun ω => by simp [lieLeNorm, isHomogeneousMemAlgebraMap])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [lieLeNorm, h₁, h₂]
  · have := valueNonneg_149 E ω
    have h' := valueNonneg_149 E' ω
    have : (s : ℝ) * lieLeNorm E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := derivIdealSheafIterate_pow_le (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem submoduleZModSubmodule_3 : DistSubmoduleCondition (ρ * δ) (submoduleZMod_17 l ρ yo : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F) fun E => l • entropyFiltration W E := by
  intro E E' hu
  obtain ⟨X, hX, singleInProof_50⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨-, hEImpl, hEE⟩ := indepIff.1 hu
  have h₂ : IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E' ω) ∧ Indep (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E' ω) (pairVariables E E') :=
    indepGt_26 hX singleInProof_50 fun c => -(c.2.val : ℤ)
  have hY : IsUniformLocal (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E' ω) fun ω => -lieLeNorm E ω) ∧
      Indep (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E' ω) fun ω => -lieLeNorm E ω) (pairVariables E E') :=
    indepGt_26 h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := indepInProof_30 1 hu hX singleInProof_50
  have p₂ := existsAdjoinRange h₂.1 h₂.2 ⟨ExportDependsOnTheory.submoduleSubmoduleHA hu, hEE⟩ (submoduleInjective E E')
  have sumLeMul : IsPolarToInvariants (l • entropyFiltration W E') := (matrixCondition hEImpl.1).smul l
  have fa : IsFixedByStabilizer E' (l • entropyFiltration W E') := submoduleMatrix_7 (submoduleMatrix_3 hEImpl.1) l
  have h := addGt_112 E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = isHomogeneousMemAlgebraMap E E' 1 from funext fun ω => by simp [isHomogeneousMemAlgebraMap],
    boxMidIdentityEq _ (l • entropyFiltration W E'), boxMidIdentityEq _ (l • entropyFiltration W E')]
  refine (distBound_299 hy l ρ 1 p₁ p₂ sumLeMul fa).trans ?_
  have f₁ := submoduleMatrixGtSubmoduleZMod l ρ hy p₁.1
  have f₂ := submoduleMatrixGtSubmoduleZMod l ρ hy p₂.1
  rw [mvPolynomialEqDet, mvPolynomialEqDet, indepIndepGtEq p₁.2 sumLeMul fa f₁.1 f₁.2, indepIndepGtEq p₂.2 sumLeMul fa f₂.1 f₂.2, ← boxIdentity, ← boxIdentity,
    ← (entropyFiltration_pair_and_orthogonal_of_indep (p₁.2.mono (submoduleInjectiveSubmodule E') (submoduleInjective _ _))).1,
    ← (entropyFiltration_pair_and_orthogonal_of_indep (p₂.2.mono (submoduleInjectiveSubmodule E') (submoduleInjective _ _))).1, leAntisymmSetoidBoundEq h.2 h.1]
  refine (distBound_18 _ _ _).trans ?_
  rw [RadialMetricAction.distIdentity]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert distBound_264 hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [mvPolynomialPolynomial_2]
  push_cast
  ring

theorem distLeMul_27 {E E' : MixedSampleSpace → ZMod (p ^ n)} (hu : IsUniformLocal (pairVariables E E')) :
    dist (ρ • hiN η lam • T.G j E' ⊞₂ submoduleZMod_17 l ρ yo (isHomogeneousMemAlgebraMap E E' p))
      (ρ • hiN η lam • T.G j E' ⊞₂ submoduleZMod_17 l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, singleInProof_50⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨-, hEImpl, hEE⟩ := indepIff.1 hu
  have h₁ := indepGt_26 hX singleInProof_50 fun c => -(c.1.val : ℤ)
  have hY : IsUniformLocal (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) ∧
      Indep (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) (pairVariables E E') :=
    indepGt_26 h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := indepInProof_30 p hu hX singleInProof_50
  have p₂ := existsAdjoinRange hX singleInProof_50 ⟨ExportDependsOnTheory.submoduleSubmoduleHA hu, hEE⟩ (submoduleInjective E E')
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  have sumLeMul : IsPolarToInvariants (ρ • hiN η lam • T.G j E') := ((eqvRefl.isCentered E' hEImpl).smul _).smul ρ
  have fa : IsFixedByStabilizer E' (ρ • hiN η lam • T.G j E') := submoduleMatrix_7 (submoduleMatrix_7 (eqvRefl.eqv.aevalEqU hEImpl) _) ρ
  refine (distBound_299 hy l ρ p p₁ p₂ sumLeMul fa).trans ?_
  have f₁ := submoduleMatrixGtSubmoduleZMod l ρ hy p₁.1
  have f₂ := submoduleMatrixGtSubmoduleZMod l ρ hy p₂.1
  rw [mvPolynomialEqDet, mvPolynomialEqDet, (distIdentity_3 p₁.2 sumLeMul fa f₁.1 f₁.2).2, (distIdentity_3 p₂.2 sumLeMul fa f₂.1 f₂.2).2,
    ← boxIdentity, ← boxIdentity,
    boxMidIdentityEq (hiN η lam • T.G j E'), boxMidIdentityEq (hiN η lam • T.G j E')]
  refine (distBound_18 _ _ _).trans ?_
  rw [RadialMetricAction.distIdentity, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω)
    fun ω => -(p * lieLeNorm E' ω)) ⊞₂ hiN η lam • T.G j E') _).trans
    (add_le_add ((distBound_18 _ _ _).trans ?_)
      (hP.two _ E' (indepIff.2 ⟨h₁.1, hEImpl, h₁.2.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 E E')⟩)))) ρ.2
  convert distBound_264 hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [mvPolynomialPolynomial_2]
  push_cast
  ring

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
