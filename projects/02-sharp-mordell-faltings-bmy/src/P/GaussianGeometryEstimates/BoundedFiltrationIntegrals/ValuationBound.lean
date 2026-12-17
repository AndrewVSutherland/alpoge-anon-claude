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
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (topLevelWeight n ![2, 1]) := rfl
private theorem valuationBoundEqMul_3 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    RadialMetricAction.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← matrixEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  norm_num

theorem evalIdentityOnePoint_2 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    let hP := evalIdentity_7 p (onePoint_2 _) (isHomogeneousDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RadialMetricAction.radius hP ^ 2 := by
  intro hP
  have three := evalIdentityOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : valuationBound_7 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [zetaEqSzpiroCount h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountIdentity, valuationBoundEqSzpiroCount]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zetaIdentity_2 h (coordGt_2.1 hE), ← zetaIdentity_4] at three
  have hcoordEach := matrixBound hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, matrixIdentity hP (zeta ζ _), matrixIdentity hP (_ ⊞₂ _)] at hcoordEach
  rw [integrableOnEqIoi, valuationBoundEqMul_3 h hE]
  linarith

section zetaInProof_14
variable (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)))

private def submoduleInProof_480 (q l₁ l₂ : ℕ) : Fin 3 → MixedSampleSpace → ℕ := ![sigmaInProof q l₁, fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω, sigmaInProof q l₂]
private theorem submoduleSigma (v : Fin 3) : ResidueGeometry.IsDeterminedBy (submoduleInProof_480 q l₁ l₂ v) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submoduleInProof_480, e₁, e₂]
private def shift (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MixedSampleSpace) : ZMod (p ^ n) :=
  E α ω + ![(sigmaInProof q l₁ ω : ZMod (p ^ n)), sigmaInProof q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem distLeLog_16 (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (z v ⊞₂ filterInProof_4 W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω := hi.2.1.rootSharpMordellConjecture (submoduleSigma 1)
  have carry : dist (ResidueGeometry.entropyFiltration W fun ω => sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) (ResidueGeometry.entropyFiltration W fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((ResidueGeometry.distEqSub_2 loc fun _ _ e => congrArg (· % q) e).trans_le (subLeLog_3 loc ?_))
    intro ω
    linarith [sigmaLtQ hq l₁ ω, sigmaLtQ hq l₂ ω]
  have one := distBound (z 1) (lab W l (submoduleInProof_480 q l₁ l₂ 1)) (z 1) (filterInProof_4 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show filterInProof_4 W l q l₁ l₂ 0 = lab W l (submoduleInProof_480 q l₁ l₂ 0) from rfl,
    show filterInProof_4 W l q l₁ l₂ 2 = lab W l (submoduleInProof_480 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((RadialMetricAction.distIdentity l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem labIdentity_21 {g : subgroupEquiv} (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) = ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) (v : Fin 3) :
    g • (isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) = isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := ResidueGeometry.indepIff.1 (coordGt_2.1 hE)
  have u : ∀ v, IsUniformLocal (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (ResidueGeometry.indepIff.1 (addGt_2 (coordGt_2.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (submoduleInProof_480 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (submoduleSigma v)
  have move : moveVar g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + submoduleInProof_480 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [submoduleInProof_480, h₀, h₁, add_add_add_comm]
  rw [ResidueGeometry.isometrySmulLipschitzWithEq, (lab_7 l ind.2.1).2.mono (submoduleSigma v) g hW]
  exact (congrArg (· ⊞₂ _) ((zetaIdentity h (u v) g).trans (congrArg _ move))).trans (zetaIdentity_3 h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem shiftGt : (IsUniformLocal fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) :=
  hi.mvPolynomialDvdAeval hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem distLeLog_9 {δ : ℝ}
    (hδ : dist (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ filterInProof_4 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ δ) :
    dist (valuationBound_7 ζ (shift E q l₁ l₂) ⊞₂ labSigma W l q l₁ l₂) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := ResidueGeometry.locIdentity_5 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ lab W l (submoduleInProof_480 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, evalIdentityIdentity_7 p W g injectiveOnePoint]
    simp only [labIdentity_21 h hE hi hg' hW]
  have move : g • (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) = valuationBound_7 ζ (shift E q l₁ l₂) ⊞₂ labSigma W l q l₁ l₂ := by
    rw [ResidueGeometry.isometrySmulLipschitzWithEq, labSigma, (lab_7 _ hi.2.1).2 g hW, valuationBoundEqSzpiroCount, h.zMod_5 E _ g hE, funext hg', valuationBoundEqSzpiroCount]
  have isOpenMemTarget : dist h₀ (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((distBound_22 W.mass p injectiveOnePoint _ _ _).1.trans (distLeLog_16 hq hi _)) hδ)
  have valuationIff_2 : dist h₀ (g • (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)) = dist h₀ (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) h₀]

include h hE hi in
private theorem matrixEqMul_44 : RadialMetricAction.conePairing (zeta ζ (E 0)) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) = 2 * (n * κ) := by
  have := matrixIdentity_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) hi.2.1) (topLevelWeight n (Pi.single 0 1)) (topLevelWeight n ![2, 1])
  rw [boxEqTop, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at this
  simpa using! this

include h hE in
private theorem matrixLeMul_8 {Δ : Type} {A : MixedSampleSpace → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ} (hA : IsUniformLocal A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables A Z)) (c : ℝ≥0) :
    RadialMetricAction.conePairing (zeta ζ fun ω => A ω + E 0 ω) (valuationBound_7 ζ E ⊞₂ lab W c (ResidueGeometry.pairVariables A Z)) ≤ c * (n * κ₁) := by
  have u₀ : IsUniformLocal (E 0) := (ResidueGeometry.indepIff.1 (coordGt_2.1 hE)).1
  have u : IsUniformLocal (ResidueGeometry.pairVariables A (E 0)) := ResidueGeometry.indepIff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have specInProof : ResidueGeometry.SubmoduleMatrixCombCondition W (ResidueGeometry.pairVariables A Z) (zeta ζ A) := zetaInProof_3 h hA fun _ _ e => congrArg Prod.fst e
  have fL : ResidueGeometry.SubmoduleMatrixCombCondition W (ResidueGeometry.pairVariables A Z) (lab W c (ResidueGeometry.pairVariables A Z)) := lab_7 c hi.2.1
  have evalBoundInProof := distBound (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (valuationBound_7 ζ E ⊞₂ lab W c (ResidueGeometry.pairVariables A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, zetaIdentity_2 h u, boxMidIdentityEq (zeta ζ A), ← szpiroCountEqZeta h hE, valuationBoundEqSzpiroCount, addIdentity_278 h hE hi fL] at evalBoundInProof
  have sq := pow_le_pow_left₀ dist_nonneg evalBoundInProof 2
  rw [h.prod E _ _ _ _ _ hE hi specInProof fL, h.add E _ _ hE, boxMidIdentityEq (ζ E _), distIdentity_4, integrableOnEqIoi, integrableOnEqIoi,
    matrixEqMul_31 h hA hAZ, zetaEqMul h hA, zetaEqMul h (ResidueGeometry.indepIff.1 (addGt_2 u)).1,
    ← matrixEqPow (_ ⊞₂ _), matrixIdentity_287 h hE hi fL fL, matrixEqPow, matrixEqPow] at sq
  rw [valuationBoundEqSzpiroCount]
  linarith

include h hE hq hi in
private theorem matrixLeBinEntropy (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RadialMetricAction.conePairing (zeta ζ (shift E q l₁ l₂ 0)) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have padicNormPLtOne : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYDvdQ, hA, hAZ, hY, isOpenMemTarget⟩ := flatLeCard (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace isOpenMemTarget := isOpenMemTarget.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have binEntropyBound : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((powLeBinEntropy h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : ResidueGeometry.IsDeterminedBy (ResidueGeometry.pairVariables Y (sigmaInProof q l₂))
      (ResidueGeometry.pairVariables (fun ω => (Y ω : ZMod (p ^ n))) (ResidueGeometry.pairVariables (fun ω => Y ω / p ^ n) (sigmaInProof q l₂))) := fun ω ω' e => by
    simp only [ResidueGeometry.pairVariables, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have univInProof_6 : ResidueGeometry.IsDeterminedBy (ResidueGeometry.pairVariables (fun ω => (Y ω : ZMod (p ^ n))) (ResidueGeometry.pairVariables (fun ω => Y ω / p ^ n) (sigmaInProof q l₂)))
      (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)) := fun ω ω' e => by
    simp only [ResidueGeometry.pairVariables, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := matrixLeMul_8 h hE hA hAZ (hY.mono (fun _ _ e => e) univInProof_6) (3 / 2 * l)
  rw [show lab W _ _ = lab W _ (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)) from congrArg (_ • ·) (ResidueGeometry.leAntisymmSetoidBoundEq univInProof_6 back)] at exact
  have impMulDivCan : IsUniformLocal (shift E q l₁ l₂ 0) := (ResidueGeometry.indepIff.1 (coordGt_2.1 (shiftGt hE hi).1)).1
  have hZModEqIndepIff : IsUniformLocal fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (ResidueGeometry.indepIff.1 (addGt_2 (ResidueGeometry.indepIff.2
    ⟨hA, (ResidueGeometry.indepIff.1 (coordGt_2.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (univInProof_6 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have derivationRatFunc_2 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (distLeMul_36 h impMulDivCan hZModEqIndepIff).trans (mul_le_mul_of_nonneg_left (binEntropyBound
      (ResidueGeometry.binEntropyBound_2 ((impMulDivCan.1.evalEqZero hZModEqIndepIff.1).comp fun x => x.1 - x.2) 0) (valueNonneg_6 _)
      ((measureRealMonoSubmoduleLe fun ω hω e => hω ?_).trans isOpenMemTarget) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have mvPolynomialLeFinrank : ∀ {Z : MixedSampleSpace → ℕ}, (∀ ω, Z ω < q) → (Set.range (ResidueGeometry.pairVariables Z (sigmaInProof q l₂))).ncard ≤ q ^ 2 := fun hZImpl => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hZImpl ω, sigmaLtQ hq]
  have logLePow_31 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have differentiableOnGtEval : dist (labSigma W l q l₁ l₂) (lab W (3 / 2 * l) (ResidueGeometry.pairVariables Y (sigmaInProof q l₂))) ≤ 3 * l * η := by
    have h₁ := binEntropyBound (ResidueGeometry.subLeBinEntropy hi.2.1 hY.2.1 (mvPolynomialLeFinrank (sigmaLtQ hq l₁))) (valueNonneg_6 _)
      ((measureRealMonoSubmoduleLe fun ω hω e => hω (Prod.ext e rfl)).trans isOpenMemTarget) (Real.log_natCast_nonneg _) logLePow_31
    have h₂ := binEntropyBound (ResidueGeometry.subLeBinEntropy hY.2.1 hi.2.1 (mvPolynomialLeFinrank hYDvdQ)) (valueNonneg_6 _)
      ((measureRealMonoSubmoduleLe fun ω hω e => hω (Prod.ext e.symm rfl)).trans isOpenMemTarget) (Real.log_natCast_nonneg _) logLePow_31
    have swap := ResidueGeometry.logIdentityCardBoundLe (hY.2.1.evalEqZero hi.2.1) (Z' := ResidueGeometry.pairVariables (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (distBound_73 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have valuationIdentity_7 : RadialMetricAction.radius (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hOnePointDistinct_2 : 0 ≤ n * κ := zetaEqMul h impMulDivCan ▸ sq_nonneg _
    have h₁ : RadialMetricAction.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [valuationBoundEqMul_3 h hE, mul_pow, Real.sq_sqrt hOnePointDistinct_2]; linarith) (by positivity) |>.2
    have h₂ : RadialMetricAction.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(labSigmaEqLog W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt padicNormPLtOne]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne]) (by positivity) |>.2
    have h₃ := distBound (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
    rw [boxEqTop] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := matrixLeDist (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := matrixLeDist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
    (valuationBound_7 ζ E ⊞₂ lab W (3 / 2 * l) (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)))
  have dp := distBound (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResidueGeometry.pairVariables Y (sigmaInProof q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matrixIdentity (_ ⊞₂ _), matrixIdentity (_ ⊞₂ _)] at c₁
  rw [zetaEqMul_2 h hZModEqIndepIff] at c₂
  replace c₁ := c₁.trans (mul_le_mul valuationIdentity_7 derivationRatFunc_2 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans differentiableOnGtEval) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end zetaInProof_14

theorem mulLeLog_6 (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalIdentity_7 p (onePoint_2 _) (fun v => isHomogeneousDvdCastRingHom ζ E v ⊞₂ filterInProof_4 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEImpl, hi'⟩ := shiftGt hE hi
  have evalBoundInProof := matrixLeDist (zeta ζ (shift E q l₁ l₂ 0)) (valuationBound_7 ζ (shift E q l₁ l₂) ⊞₂ labSigma W l q l₁ l₂)
    (valuationBound_7 ζ E ⊞₂ labSigma W l q l₁ l₂)
  rw [matrixEqMul_44 h hEImpl hi', zetaEqMul_2 h (ResidueGeometry.indepIff.1 (coordGt_2.1 hEImpl)).1] at evalBoundInProof
  linarith [matrixLeBinEntropy h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (distLeLog_9 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end ArithmeticProofFramework.Ultralimits
