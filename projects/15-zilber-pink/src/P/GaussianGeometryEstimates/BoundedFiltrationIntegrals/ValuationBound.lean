module
public import P.GaussianGeometryEstimates.Ultralimits.FilterLab
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.Zeta
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction NatCastModDivLtOfLtMulTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def isHomogeneousDvdCastRingHom (ζ : BotStepLinesCases W n) (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def valuationBound_7 (ζ : BotStepLinesCases W n) (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem zetaIdentity_4 (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) :
    isHomogeneousDvdCastRingHom ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (topLevelWeight n ![2, 1]) := rfl

private theorem valuationBoundEqZeta (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    valuationBound_7 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [valuationBoundEqSzpiroCount, e, szpiroCountIdentity, h.add _ _ _ hE, szpiroCountEqZeta h hE, zetaEqSzpiroCount h hE]

private theorem valuationBoundEqMul_3 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    RadialMetricAction.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← RadialMetricAction.matrixEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem evalIdentityOnePoint_2 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    let hP := evalIdentity_7 p (onePoint_2 _) (isHomogeneousDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RadialMetricAction.radius hP ^ 2 := by
  intro hP
  have hZeta_2 : ResidueGeometry.IsUniformLocal (ResidueGeometry.pairVariables (E 0) (E 1)) :=
    ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE (finTwoArrowEquiv _)
  have three := evalIdentityOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [zetaIdentity_2 h hZeta_2, ← zetaIdentity_4] at three
  have sup := matrixBound hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← valuationBoundEqZeta h hE] at sup
  have le : RadialMetricAction.radius hP ^ 2 ≤ RadialMetricAction.conePairing hP (valuationBound_7 ζ E) := by
    rw [RadialMetricAction.matrixIdentity hP, RadialMetricAction.matrixIdentity hP] at sup
    exact three.trans sup
  rw [RadialMetricAction.integrableOnEqIoi, valuationBoundEqMul_3 h hE]
  linarith

private def submoduleInProof_480 (q l₁ l₂ : ℕ) : Fin 3 → MixedSampleSpace → ℕ := ![sigmaInProof q l₁, fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω, sigmaInProof q l₂]

private theorem submoduleSigma {q l₁ l₂ : ℕ} (v : Fin 3) :
    ResidueGeometry.IsDeterminedBy (submoduleInProof_480 q l₁ l₂ v) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submoduleInProof_480, e₁, e₂]

private theorem locSigma (q l₁ l₂ : ℕ) : ResidueGeometry.Loc (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) := ⟨_, dependsOnInProof⟩

omit [NeZero p] in
private theorem labSigmaEqLab_2 {q l₁ l₂ : ℕ} :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) := rfl

private def shift (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MixedSampleSpace) : ZMod (p ^ n) :=
  E α ω + ![(sigmaInProof q l₁ ω : ZMod (p ^ n)), sigmaInProof q l₂ ω] α

omit [Fact p.Prime] in
private theorem addGt_121 {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) (v : Fin 3) :
    IsUniformLocal (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      ResidueGeometry.IsDeterminedBy (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := ResidueGeometry.iffCardSubmoduleIndep.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(ResidueGeometry.indepIff.1 (NatCastModDivLtOfLtMulTheory.addGt_2 (NatCastModDivLtOfLtMulTheory.coordGt_2.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem shiftGt {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : IsUniformLocal fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) :
    (IsUniformLocal fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) :=
  hi.mvPolynomialDvdAeval hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem logBound_8 {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : IsUniformLocal fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) :
    ∃ g : subgroupEquiv, (∀ α, moveVar g (E α) = shift E q l₁ l₂ α) ∧
      moveVar g (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) = ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := ResidueGeometry.locIdentity_5 hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem matrixEqMul_44 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) :
    RadialMetricAction.conePairing (zeta ζ (E 0)) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) = 2 * (n * κ) := by
  have e := matrixIdentity_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) (locSigma q l₁ l₂))
    (topLevelWeight n (Pi.single 0 1)) (topLevelWeight n ![2, 1])
  rw [RadialMetricAction.boxEqTop, RadialMetricAction.matrixEqZero_2, add_zero, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at e
  rw [labSigmaEqLab_2,
    valuationBoundEqSzpiroCount (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem matrixLeMul_8 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {Δ : Type} {A : MixedSampleSpace → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ} (hA : IsUniformLocal A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables A Z)) (c : ℝ≥0) :
    RadialMetricAction.conePairing (zeta ζ fun ω => A ω + E 0 ω) (valuationBound_7 ζ E ⊞₂ lab W c (ResidueGeometry.pairVariables A Z)) ≤ c * (n * κ₁) := by
  have u0 : IsUniformLocal (E 0) := (ResidueGeometry.iffCardSubmoduleIndep.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (ResidueGeometry.ExportDependsOnTheory.submoduleInjective A Z)).symm
  have mvPolynomialDvdAeval := zetaIdentity_2 h (ResidueGeometry.indepIff.2 ⟨hA, u0, i0⟩)
  have hLocIdentity_59 : ResidueGeometry.Loc (ResidueGeometry.pairVariables A Z) := hA.1.evalEqZero hAZ.2.1
  have specInProof := zetaInProof_3 h hA (ResidueGeometry.ExportDependsOnTheory.submoduleInjective A Z)
  have fL := lab_7 (W := W) c hLocIdentity_59
  have both := matrixIdentity_287 h hE hi specInProof fL (topLevelWeight n (Pi.single 0 1)) (topLevelWeight n ![2, 1])
  have one := matrixIdentity_287 h hE hi (topBot_9 _) fL (topLevelWeight n (Pi.single 0 1)) (topLevelWeight n ![2, 1])
  rw [szpiroCountEqZeta h hE, ← valuationBoundEqSzpiroCount (ζ := ζ) E, matrixEqMul_31 h hA hAZ] at both
  rw [szpiroCountEqZeta h hE, ← valuationBoundEqSzpiroCount (ζ := ζ) E, RadialMetricAction.boxEqTop, RadialMetricAction.matrixEqZero_2, add_zero] at one
  have sup := RadialMetricAction.matrixBound (valuationBound_7 ζ E ⊞₂ lab W c (ResidueGeometry.pairVariables A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [mvPolynomialDvdAeval, RadialMetricAction.boxMidIdentityEq (zeta ζ A), RadialMetricAction.matrixIdentity _ (zeta ζ (E 0) ⊞₂ _), both,
    RadialMetricAction.matrixIdentity _ (zeta ζ (E 0)), one, RadialMetricAction.matrixIdentity] at sup
  linarith

omit [NeZero p] in
private theorem distLeLog_16 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (z v ⊞₂ filterInProof_4 W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have powNeZero : ∀ v, dist (z v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (z v ⊞₂ filterInProof_4 W l q l₁ l₂ v) ≤
      dist (lab W l (submoduleInProof_480 q l₁ l₂ v)) (lab W l (submoduleInProof_226 q l₁ l₂ v)) := fun v => by
    rw [filterEqLab]
    simpa using RadialMetricAction.distBound (z v) (lab W l (submoduleInProof_480 q l₁ l₂ v)) (z v) (lab W l (submoduleInProof_226 q l₁ l₂ v))
  have hLocEqLocSigma : ResidueGeometry.Loc (fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) := (locSigma q l₁ l₂).rootSharpMordellConjecture (submoduleSigma 1)
  have hLocIdentity_44 : ResidueGeometry.Loc fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q := hLocEqLocSigma.comp (· % q)
  have pairInProof_27 : ResidueGeometry.H (ResidueGeometry.pairVariables (fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q) =
      ResidueGeometry.H (fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) :=
    le_antisymm (ResidueGeometry.logIdentityCardBoundLe hLocEqLocSigma fun _ _ e => by simp only [ResidueGeometry.pairVariables, e])
      (ResidueGeometry.logIdentityCardBoundLe (hLocEqLocSigma.evalEqZero hLocIdentity_44) (ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _))
  have carry := NatCastModDivLtOfLtMulTheory.subLeLog_3 hLocEqLocSigma (q := q) fun ω => by
    have := NatCastModDivLtOfLtMulTheory.sigmaLtQ hq l₁ ω; have := NatCastModDivLtOfLtMulTheory.sigmaLtQ hq l₂ ω; omega
  have mid : dist (lab W l fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) (lab W l fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (distBound_73 W l hLocEqLocSigma hLocIdentity_44).trans ?_
    rw [pairInProof_27, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := powNeZero 0
  have e1 := powNeZero 1
  have e2 := powNeZero 2
  simp only [submoduleInProof_480, submoduleInProof_226, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem labIdentity_21 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) {g : subgroupEquiv}
    (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) = ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) (v : Fin 3) :
    g • (isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) = isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := addGt_121 hE v
  have aIdentity_50 : moveVar g (submoduleInProof_480 q l₁ l₂ v) = submoduleInProof_480 q l₁ l₂ v := funext fun ω =>
    submoduleSigma v _ _ (congrFun hW ω)
  have hLocEqLocSigma := (locSigma q l₁ l₂).rootSharpMordellConjecture (submoduleSigma (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (submoduleInProof_480 q l₁ l₂ v) := hi.mono hf (submoduleSigma v)
  have existsMatrixFull : moveVar g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (submoduleInProof_480 q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [moveVar, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [submoduleInProof_480, a0, a1]
    ring
  have toSubmoduleInProof : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [ResidueGeometry.isometrySmulLipschitzWithEq, zetaIdentity_4, labEqZIdentity W g l hLocEqLocSigma, aIdentity_50, toSubmoduleInProof, zetaIdentity h hu g, existsMatrixFull]
  exact zetaIdentity_3 h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem distLeLog_9 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) {δ : ℝ}
    (hδ : dist (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ filterInProof_4 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ δ) :
    dist (valuationBound_7 ζ (shift E q l₁ l₂) ⊞₂ labSigma W l q l₁ l₂) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := logBound_8 hE hi
  have isOpenMemTarget : dist (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have evalBoundInProof := (distBound_22 W.mass p injectiveOnePoint (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v))
      (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ filterInProof_4 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (distLeLog_16 hq (isHomogeneousDvdCastRingHom ζ E))
    linarith [dist_triangle
      (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ filterInProof_4 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)]
  have hEvalIdentityIdentity : g • evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [evalIdentityIdentity_7 p W g injectiveOnePoint]
    congr 1
    funext v
    exact labIdentity_21 h hE hi hg hW v
  have hValuationBoundIdentity_6 : g • (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) = valuationBound_7 ζ (shift E q l₁ l₂) ⊞₂ labSigma W l q l₁ l₂ := by
    rw [ResidueGeometry.isometrySmulLipschitzWithEq, valuationBoundEqSzpiroCount (ζ := ζ) E, h.zMod_5 E _ g hE,
      show (fun α => moveVar g (E α)) = shift E q l₁ l₂ from funext hg,
      ← valuationBoundEqSzpiroCount (ζ := ζ) (shift E q l₁ l₂), labSigmaEqLab_2,
      labEqZIdentity W g _ (locSigma q l₁ l₂), hW]
  rw [← hValuationBoundIdentity_6]
  have triImpl := dist_triangle (g • (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂))
    (g • evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
  rw [_root_.dist_smul, hEvalIdentityIdentity] at triImpl
  linarith [dist_comm (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
    (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem rangeLeCard_3 {Z : MixedSampleSpace → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem binEntropyBound_9 {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [NatCastModDivLtOfLtMulTheory.powLeBinEntropy h0 h hε' ha hab]

private theorem matrixLeBinEntropy (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RadialMetricAction.conePairing (zeta ζ (shift E q l₁ l₂ 0)) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have qPos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have padicNormPLtOne : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have hPowEqDivLeIff_2 : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ qPos]; push_cast; linarith
  obtain ⟨Y, hYDvdQ, hA, hAZ, hSubmoduleDistinct, hpr⟩ := NatCastModDivLtOfLtMulTheory.flatLeCard (N := p ^ n) hq hl hN hi
  have smoothHypersurfacesEffectiveFormGt_3 := hpr.trans hPowEqDivLeIff_2
  have hLocSigmaIdentity := locSigma q l₁ l₂
  have locInProof_4 : ResidueGeometry.Loc (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)) := hSubmoduleDistinct.2.1
  have hi' : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (fun ω => (Y ω : ZMod (p ^ n)))
      (ResidueGeometry.pairVariables (fun ω => Y ω / p ^ n) (sigmaInProof q l₂))) :=
    hSubmoduleDistinct.mono (ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := matrixLeMul_8 h hE hA hAZ hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : IsUniformLocal (E 0) := (ResidueGeometry.iffCardSubmoduleIndep.1 hE).1 0
  have us : IsUniformLocal (shift E q l₁ l₂ 0) := (ResidueGeometry.iffCardSubmoduleIndep.1 (shiftGt hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _)).symm
  have hZModIdentity_28 : IsUniformLocal fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (ResidueGeometry.indepIff.1 (NatCastModDivLtOfLtMulTheory.addGt_2 (ResidueGeometry.indepIff.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (distLeMul_36 h us hZModIdentity_28).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((sigmaInProof q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have continuousOnFderivOfIsOpenLeRfl : ResidueGeometry.Loc fun ω => ((sigmaInProof q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (hLocSigmaIdentity.evalEqZero locInProof_4).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have sumInProof : (ResidueGeometry.eventProbability fun ω => ((sigmaInProof q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (NatCastModDivLtOfLtMulTheory.measureRealMonoSubmoduleLe fun ω hNeInProof heq => hNeInProof (by rw [heq, sub_self])).trans smoothHypersurfacesEffectiveFormGt_3
    rw [e]
    refine (ResidueGeometry.binEntropyBound_2 continuousOnFderivOfIsOpenLeRfl 0).trans (binEntropyBound_9 (NatCastModDivLtOfLtMulTheory.valueNonneg_6 _) sumInProof hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have hZeta := valuationBoundEqMul_3 h hE
  have hOnePointDistinct_2 : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (RadialMetricAction.radius (valuationBound_7 ζ E))]
  have existsNumberFieldFinrank := (labSigmaEqLog W l hq hl).1
  have hSqSqrtIdentity := Real.sq_sqrt hOnePointDistinct_2
  have sq := Real.sq_sqrt padicNormPLtOne
  have instProperSpaceMatrix : RadialMetricAction.radius (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have triImpl : RadialMetricAction.radius (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ RadialMetricAction.radius (valuationBound_7 ζ E) + RadialMetricAction.radius (labSigma W l q l₁ l₂) := by
      have := RadialMetricAction.distBound (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
      rwa [RadialMetricAction.boxEqTop] at this
    have a : RadialMetricAction.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 ?_
      rw [hZeta, mul_pow, hSqSqrtIdentity]
      linarith
    have b : RadialMetricAction.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 ?_
      rw [existsNumberFieldFinrank, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne
      linarith
    linarith
  have hLabGtZMod : lab W (3 / 2 * l) (ResidueGeometry.pairVariables (fun ω => (Y ω : ZMod (p ^ n)))
      (ResidueGeometry.pairVariables (fun ω => Y ω / p ^ n) (sigmaInProof q l₂))) = lab W (3 / 2 * l) (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)) := by
    unfold lab
    refine congrArg _ (ResidueGeometry.leAntisymmSetoidBoundEq (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [ResidueGeometry.pairVariables, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have hSigmaIdentity_4 : (ResidueGeometry.eventProbability fun ω => ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂) ω ≠ ResidueGeometry.pairVariables Y (sigmaInProof q l₂) ω) ≤ ε :=
    (NatCastModDivLtOfLtMulTheory.measureRealMonoSubmoduleLe fun ω hNeInProof heq => hNeInProof (by simp [ResidueGeometry.pairVariables, heq])).trans smoothHypersurfacesEffectiveFormGt_3
  have hSigmaIdentity_3 : (ResidueGeometry.eventProbability fun ω => ResidueGeometry.pairVariables Y (sigmaInProof q l₂) ω ≠ ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂) ω) ≤ ε :=
    (NatCastModDivLtOfLtMulTheory.measureRealMonoSubmoduleLe fun ω hNeInProof heq => hNeInProof (by simp [ResidueGeometry.pairVariables, heq])).trans smoothHypersurfacesEffectiveFormGt_3
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul qPos.ne' qPos.ne']
    linarith
  have hFinrankEqBy_19 : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have artinLSeriesCutOutInWeight := rangeLeCard_3 (Z := ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) fun ω =>
    ⟨NatCastModDivLtOfLtMulTheory.sigmaLtQ hq l₁ ω, NatCastModDivLtOfLtMulTheory.sigmaLtQ hq l₂ ω⟩
  have cardInProof_8 := rangeLeCard_3 (Z := ResidueGeometry.pairVariables Y (sigmaInProof q l₂)) fun ω => ⟨hYDvdQ ω, NatCastModDivLtOfLtMulTheory.sigmaLtQ hq l₂ ω⟩
  have swap : ResidueGeometry.H (ResidueGeometry.pairVariables (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) (ResidueGeometry.pairVariables Y (sigmaInProof q l₂))) =
      ResidueGeometry.H (ResidueGeometry.pairVariables (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) :=
    le_antisymm (ResidueGeometry.logIdentityCardBoundLe (locInProof_4.evalEqZero hLocSigmaIdentity) fun _ _ e => by
        simp only [ResidueGeometry.pairVariables] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (ResidueGeometry.logIdentityCardBoundLe (hLocSigmaIdentity.evalEqZero locInProof_4) fun _ _ e => by
        simp only [ResidueGeometry.pairVariables] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (ResidueGeometry.subLeBinEntropy hLocSigmaIdentity locInProof_4 artinLSeriesCutOutInWeight).trans (binEntropyBound_9 (NatCastModDivLtOfLtMulTheory.valueNonneg_6 _) hSigmaIdentity_4 hε' hFinrankEqBy_19 lq)
  have t₂ := (ResidueGeometry.subLeBinEntropy locInProof_4 hLocSigmaIdentity cardInProof_8).trans (binEntropyBound_9 (NatCastModDivLtOfLtMulTheory.valueNonneg_6 _) hSigmaIdentity_3 hε' hFinrankEqBy_19 lq)
  rw [← swap] at t₂
  have derivationSubmodule : dist (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
      (valuationBound_7 ζ E ⊞₂ lab W (3 / 2 * l) (ResidueGeometry.pairVariables (fun ω => (Y ω : ZMod (p ^ n)))
      (ResidueGeometry.pairVariables (fun ω => Y ω / p ^ n) (sigmaInProof q l₂)))) ≤ 3 * l * √B := by
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add, hLabGtZMod, labSigmaEqLab_2]
    refine (distBound_73 W _ hLocSigmaIdentity locInProof_4).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := RadialMetricAction.matrixLeDist_3 (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) 0
  have q₂ := RadialMetricAction.matrixLeDist_3 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
    (valuationBound_7 ζ E ⊞₂ lab W (3 / 2 * l) (ResidueGeometry.pairVariables (fun ω => (Y ω : ZMod (p ^ n)))
      (ResidueGeometry.pairVariables (fun ω => Y ω / p ^ n) (sigmaInProof q l₂))))
  simp only [RadialMetricAction.matrixEqZero, RadialMetricAction.matrixEqZero_2, sub_zero, add_zero] at q₁ q₂
  have casesZero : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := zetaEqMul_2 h hZModIdentity_28
  rw [casesZero] at q₂
  have m₁ := mul_le_mul d₁ instProperSpaceMatrix (RadialMetricAction.valueNonneg _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left derivationSubmodule (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) 0 = RadialMetricAction.radius (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : RadialMetricAction.conePairing (zeta ζ (shift E q l₁ l₂ 0)) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem mulLeLog_6 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ filterInProof_4 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := shiftGt hE hi
  have lower := matrixEqMul_44 h hs his
  have upper := matrixLeBinEntropy h hE hq hl hi hε hε'
  have four := distLeLog_9 h hE hq hi hδ
  have distBound_4 := RadialMetricAction.matrixLeDist_3 (zeta ζ (shift E q l₁ l₂ 0)) 0 (valuationBound_7 ζ (shift E q l₁ l₂) ⊞₂ labSigma W l q l₁ l₂)
    (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
  simp only [RadialMetricAction.matrixEqZero_2, sub_zero, add_zero] at distBound_4
  have casesZero : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := zetaEqMul_2 h ((ResidueGeometry.iffCardSubmoduleIndep.1 hs).1 0)
  rw [casesZero] at distBound_4
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end ArithmeticProofFramework.Ultralimits
