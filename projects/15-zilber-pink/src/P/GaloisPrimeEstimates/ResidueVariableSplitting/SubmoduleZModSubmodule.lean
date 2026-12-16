module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisReductionEstimates.UniformModularVariables.ResIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.PiCommSMulCommClassTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane

def submoduleZMod_80 {σ : Type} {P n : ℕ} (submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P) (α : σ) : MixedSampleSpace → Fin n → ZMod P :=
  fun ω k => submoduleInProof_3 ω k α

def submoduleZModSubmodule_2 (w : PairMemDomUpperData) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, MixedSampleSpace → ZMod (q α)) (submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ⊞₂
    entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)


theorem submoduleMatrix_143 {Y : Type} [MulAction (↥mixedRenamingGroup) Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
    [IsIsometricSMul (↥mixedRenamingGroup) Y] [SMulCommClass (↥mixedRenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : Y}
    (hx : ResidueGeometry.IsFixedByStabilizer Z x) (hy : ResidueGeometry.IsFixedByStabilizer Z y) : ResidueGeometry.IsFixedByStabilizer Z (x ⊞₂ y) := by
  intro g hg
  rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem submoduleMatrix_145 {Y : Type} [MulAction (↥mixedRenamingGroup) Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
    [IsIsometricSMul (↥mixedRenamingGroup) Y] [SMulCommClass (↥mixedRenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {x : Y} (c : ℝ≥0)
    (hx : ResidueGeometry.IsFixedByStabilizer Z x) : ResidueGeometry.IsFixedByStabilizer Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem compApply {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem extIffInProof_4 {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem extIffInProof_5 {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem hswapGt {σ : Type} {Γ : σ → Type} (Z : ∀ α, MixedSampleSpace → Γ α) (α : σ) :
    IsDeterminedBy (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem spanIdentity_125 {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • boxSum s u = boxSum s fun i => c • u i := by
  unfold boxSum
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, boxIdentity, ih]

theorem submoduleZModGt_14 {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (hW : IsUniformLocal submoduleInProof_3) : IsUniformLocal fun ω α => submoduleZMod_80 submoduleInProof_3 α ω := by
  have := hW.comp (uniqueApplySymmApply (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem valueEqZero_365 {K : Type} [Field K] (W : GaussianGeometry K) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    (entropyFiltration W Z).firstMoment = 0 := (W.normIdentity (setoidKer h)).1

variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem zMod_8 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P]
    {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) :
    (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)) ⊞₂ entropyFiltration w.A.toGaussianGeometry submoduleInProof_3 =
      boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3) := by
  classical
  obtain ⟨algebraicClosureInProof_18, hWt, hI⟩ := indepIff.mp indepInProof_38
  obtain ⟨hHyx_2, hXI⟩ := iffCardSubmoduleIndep.mp algebraicClosureInProof_18
  have hB := submoduleGt_12 indepInProof_38
  have logInProof_160 : ∀ α, Loc (X α) := hXI.1
  have hfVImpl : ∀ α, IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (X α)) (X α) := fun α =>
    compApply (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hBoundaryEqCanonicalHeights : ∀ α, Loc (submoduleZMod_21 (Ω α) (v α) (X α)) := fun α =>
    (logInProof_160 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have ratFunc_84 : MutuallyIndependent fun α => submoduleZMod_21 (Ω α) (v α) (X α) :=
    locLocGt hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨hEvalIdentity_5, dependsOnInProof_14⟩ := iffCardSubmoduleIndep.mp (submoduleZModGt_14 hWt)
  have hFV : entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω) =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)) := by
    rw [← yIdentity w.A.toGaussianGeometry ratFunc_84 hBoundaryEqCanonicalHeights]
    simp only [normLeBoundedContinuousFunction, Pi.one_apply, one_smul]
  have hFW : entropyFiltration w.A.toGaussianGeometry submoduleInProof_3 = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α) := by
    have h := yIdentity w.A.toGaussianGeometry dependsOnInProof_14 dependsOnInProof_14.1
    simp only [normLeBoundedContinuousFunction, Pi.one_apply, one_smul] at h
    rw [h]
    refine leAntisymmSetoidBoundEq ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [hFV, hFW, spanIdentity_125]
  have hSubgroupAbcAndLogarithmic : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) (S α (X α)) := fun α => (hS α).aevalEqU (hHyx_2 α)
  have hFixingSubgroup : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) :=
    fun α => submoduleMatrix_145 _ ((submoduleMatrix_3 (hBoundaryEqCanonicalHeights α)).mono (hfVImpl α))
  have h1 := (distIdentity_26 w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
    (fun α => ⟨hSubgroupAbcAndLogarithmic α, hS0 α _ (hHyx_2 α)⟩)
    (fun α => ⟨hFixingSubgroup α, by rw [L2Filtration.mulIdentity_2, valueEqZero_365 _ (hBoundaryEqCanonicalHeights α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (distIdentity_26 w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
    (x' := fun α => entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α))
    (fun α => ⟨(submoduleMatrix_143 (hSubgroupAbcAndLogarithmic α) (hFixingSubgroup α)).mono (extIffInProof_4 _ _), by
      rw [L2Filtration.addIdentity, hS0 α _ (hHyx_2 α), L2Filtration.mulIdentity_2, valueEqZero_365 _ (hBoundaryEqCanonicalHeights α)]; simp⟩)
    (fun α => ⟨(submoduleMatrix_3 (dependsOnInProof_14.1 α)).mono (extIffInProof_5 _ _), valueEqZero_365 _ (dependsOnInProof_14.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem spanEqLog (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)} {P n : ℕ} [NeZero P]
    {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) :
    radius (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)) ^ 2 = ∑ α, (radius (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨algebraicClosureInProof_18, hWt, hI⟩ := indepIff.mp indepInProof_38
  obtain ⟨hHyx_2, hXI⟩ := iffCardSubmoduleIndep.mp algebraicClosureInProof_18
  have hB := submoduleGt_12 indepInProof_38
  have logInProof_160 : ∀ α, Loc (X α) := hXI.1
  have hfVImpl : ∀ α, IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (X α)) (X α) := fun α =>
    compApply (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hBoundaryEqCanonicalHeights : ∀ α, Loc (submoduleZMod_21 (Ω α) (v α) (X α)) := fun α =>
    (logInProof_160 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨hEvalIdentity_5, dependsOnInProof_14⟩ := iffCardSubmoduleIndep.mp (submoduleZModGt_14 hWt)
  have hfW : ∀ α, IsDeterminedBy (submoduleZMod_80 submoduleInProof_3 α) submoduleInProof_3 := fun α ω ω' h => by
    funext k
    simp only [submoduleZMod_80, h]
  have hIndepEqMono_2 : ∀ α, Indep (X α) (submoduleZMod_80 submoduleInProof_3 α) := fun α => hI.mono (hswapGt X α) (hfW α)
  have hSubgroupAbcAndLogarithmic : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) (S α (X α)) := fun α => (hS α).aevalEqU (hHyx_2 α)
  have hFixingSubgroup : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) :=
    fun α => submoduleMatrix_145 _ ((submoduleMatrix_3 (hBoundaryEqCanonicalHeights α)).mono (hfVImpl α))
  have hAddBound_18 : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α)) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) ∧
      (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α).firstMoment = 0 := fun α =>
    ⟨submoduleMatrix_143 ((submoduleMatrix_143 (hSubgroupAbcAndLogarithmic α) (hFixingSubgroup α)).mono (extIffInProof_4 _ _))
      ((submoduleMatrix_3 (dependsOnInProof_14.1 α)).mono (extIffInProof_5 _ _)), by
      unfold submoduleZModSubmodule_2
      rw [L2Filtration.addIdentity, L2Filtration.addIdentity, hS0 α _ (hHyx_2 α), L2Filtration.mulIdentity_2, valueEqZero_365 _ (hBoundaryEqCanonicalHeights α),
        valueEqZero_365 _ (dependsOnInProof_14.1 α)]
      simp⟩
  have h := (distIdentity_26 w.A hB hAddBound_18 hAddBound_18).2.1
  rw [← matrixEqPow, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [matrixEqPow]
  unfold submoduleZModSubmodule_2
  have h0 := (matrixIdentity_19 (W := w.A.toGaussianGeometry) (hIndepEqMono_2 α) (submoduleMatrix_143 (hSubgroupAbcAndLogarithmic α) (hFixingSubgroup α))).2
  have e1 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [radius_sq_entropyFiltration_eq_entropy (hBoundaryEqCanonicalHeights α), IsUniformLocal.H (zMod_54 (hq α) (hHyx_2 α)), ZMod.card]
  have e2 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) ^ 2 = n * Real.log P := by
    rw [radius_sq_entropyFiltration_eq_entropy (dependsOnInProof_14.1 α), IsUniformLocal.H (hEvalIdentity_5 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [powEqMatrix, powEqMatrix, h0, valuationIdentity_3, matrixIdentity_2]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem distLeCard_16 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod (P : ℕ)} (indepInProof_38 : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (hLe_55 : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : MixedSampleSpace → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvPolynomialPolynomial_2 (X α) (κ ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ σ₀)
    (k : Fin n) (g : ↥mixedRenamingGroup) (hg : (∀ α, moveVar g (X α) = mvPolynomialPolynomial_2 (X α) fun ω => ((submoduleInProof_3 ω k α).val : ℤ)) ∧ moveVar g submoduleInProof_3 = submoduleInProof_3) :
    dist (g • boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)) (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * binEntropyBound (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨algebraicClosureInProof_18, hWt, hI⟩ := indepIff.mp indepInProof_38
  obtain ⟨hHyx_2, hXI⟩ := iffCardSubmoduleIndep.mp algebraicClosureInProof_18
  have hB := submoduleGt_12 indepInProof_38
  have logInProof_160 : ∀ α, Loc (X α) := hXI.1
  have hfVImpl : ∀ α, IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (X α)) (X α) := fun α =>
    compApply (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hBoundaryEqCanonicalHeights : ∀ α, Loc (submoduleZMod_21 (Ω α) (v α) (X α)) := fun α =>
    (logInProof_160 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨hEvalIdentity_5, dependsOnInProof_14⟩ := iffCardSubmoduleIndep.mp (submoduleZModGt_14 hWt)
  have hfW : ∀ α, IsDeterminedBy (submoduleZMod_80 submoduleInProof_3 α) submoduleInProof_3 := fun α ω ω' h => by
    funext k
    simp only [submoduleZMod_80, h]
  have hIndepEqMono_2 : ∀ α, Indep (X α) (submoduleZMod_80 submoduleInProof_3 α) := fun α => hI.mono (hswapGt X α) (hfW α)
  have hSubgroupAbcAndLogarithmic : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) (S α (X α)) := fun α => (hS α).aevalEqU (hHyx_2 α)
  have hFixingSubgroup : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) :=
    fun α => submoduleMatrix_145 _ ((submoduleMatrix_3 (hBoundaryEqCanonicalHeights α)).mono (hfVImpl α))
  have hAddBound_18 : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α)) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) ∧
      (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α).firstMoment = 0 := fun α =>
    ⟨submoduleMatrix_143 ((submoduleMatrix_143 (hSubgroupAbcAndLogarithmic α) (hFixingSubgroup α)).mono (extIffInProof_4 _ _))
      ((submoduleMatrix_3 (dependsOnInProof_14.1 α)).mono (extIffInProof_5 _ _)), by
      unfold submoduleZModSubmodule_2
      rw [L2Filtration.addIdentity, L2Filtration.addIdentity, hS0 α _ (hHyx_2 α), L2Filtration.mulIdentity_2, valueEqZero_365 _ (hBoundaryEqCanonicalHeights α),
        valueEqZero_365 _ (dependsOnInProof_14.1 α)]
      simp⟩
  set arithmeticRoth : σ → MixedSampleSpace → ℤ := fun α ω => ((submoduleInProof_3 ω k α).val : ℤ) with hAlgebraMapCoeff
  set c : ℝ := σ₀ + n * (2 * binEntropyBound (2 * τ) T) with hc
  have hgW : ∀ α, moveVar g (submoduleZMod_80 submoduleInProof_3 α) = submoduleZMod_80 submoduleInProof_3 α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [moveVar, submoduleZMod_80, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have polynomialInProof_118 : ∀ α, Indep (X α) (arithmeticRoth α) := fun α =>
    (hIndepEqMono_2 α).mono (fun _ _ h => h) (compApply (submoduleZMod_80 submoduleInProof_3 α) fun c => ((c k).val : ℤ))
  have hBGtIdentity_6 : ∀ α, IsUniformLocal (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) := fun α =>
    (Indep.mvPolynomialDvdAeval (hHyx_2 α) (hIndepEqMono_2 α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have hSubmoduleZModIdentity_13 : ∀ α, IsDeterminedBy (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [mvPolynomialPolynomial_2, arithmeticRoth] at h1 h2 ⊢
    rw [h1, show submoduleInProof_3 ω k α = submoduleInProof_3 ω' k α from congrFun h2 k]
  have hHgVIdentity : ∀ α, IsDeterminedBy (submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) := fun α =>
    compApply _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hZModGt_3 : ∀ α, Loc (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have hLocIdentity_10 : ∀ α, Loc (submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))) := fun α =>
    (hZModGt_3 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α = (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) ⊞₂
      (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)) := fun α => by
    unfold submoduleZModSubmodule_2
    have h := (distIdentity_3 (W := w.A.toGaussianGeometry) (hIndepEqMono_2 α).symm (matrixCondition (dependsOnInProof_14.1 α)) (submoduleMatrix_3 (dependsOnInProof_14.1 α))
      (hSubgroupAbcAndLogarithmic α) (hFixingSubgroup α)).2
    rw [boxMidIdentityEq, h, boxMidIdentityEq (entropyFiltration _ _)]
  have hSubmoduleEqSubmoduleZMod : ∀ α, g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α = (S α (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) ⊞₂
      (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))) := fun α => by
    have hValuationPolynomial : moveVar g (submoduleZMod_21 (Ω α) (v α) (X α)) = submoduleZMod_21 (Ω α) (v α) (moveVar g (X α)) := rfl
    rw [hswap, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm, locIdentity g (dependsOnInProof_14.1 α), locIdentity g (hBoundaryEqCanonicalHeights α), hgW, hS α g (X α) (hHyx_2 α), hValuationPolynomial,
      hg.1 α]
  have hLinearMapKer_2 : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (X α) (submoduleZMod_80 submoduleInProof_3 α)) (g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) ∧
      (g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α).firstMoment = 0 := fun α => by
    rw [hSubmoduleEqSubmoduleZMod]
    refine ⟨submoduleMatrix_143 (submoduleMatrix_143 (((hS α).aevalEqU (hBGtIdentity_6 α)).mono (hSubmoduleZModIdentity_13 α))
      ((submoduleMatrix_3 (dependsOnInProof_14.1 α)).mono (extIffInProof_5 _ _))) (submoduleMatrix_145 _ (((submoduleMatrix_3 (hLocIdentity_10 α)).mono (hHgVIdentity α)).mono
      (hSubmoduleZModIdentity_13 α))), ?_⟩
    rw [L2Filtration.addIdentity, L2Filtration.addIdentity, hS0 α _ (hBGtIdentity_6 α), L2Filtration.mulIdentity_2, valueEqZero_365 _ (hLocIdentity_10 α),
      valueEqZero_365 _ (dependsOnInProof_14.1 α)]
    simp
  have honeImpl : ∀ α, dist (g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) ≤ c := fun α => by
    rw [hSubmoduleEqSubmoduleZMod, hswap]
    have h1 : dist (S α (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α))
        (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (submoduleZMod_80 submoduleInProof_3 α) (fun c => ((c k).val : ℤ)) (hIndepEqMono_2 α) (dependsOnInProof_14.1 α)
        (le_of_eq (by rw [IsUniformLocal.H (hEvalIdentity_5 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : eventProbability (fun ω => submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) ω ≠ submoduleZMod_21 (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (zModBound_9 (hq α) (hHyx_2 α) (polynomialInProof_118 α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [arithmeticRoth, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have mvPowerSeriesPderiv : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have polynomialAeval_26 : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ mvPowerSeriesPderiv
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have hv0Impl : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have inlInProof_57 : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have hT0Impl : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have hLogEqLogNatCastNonneg : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log hv0Impl polynomialAeval_26) (hT α)
    have h2 : dist (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))))
        (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ≤ 2 * binEntropyBound τ T :=
      distLeMul_3 w.A.toGaussianGeometry (hLocIdentity_10 α) (hBoundaryEqCanonicalHeights α) hpr (by linarith) hLogEqLogNatCastNonneg
    have hmono : binEntropyBound τ T ≤ binEntropyBound (2 * τ) T := by
      unfold binEntropyBound
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨inlInProof_57, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α))
          (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_80 submoduleInProof_3 α)) +
          dist ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (mvPolynomialPolynomial_2 (X α) (arithmeticRoth α))))
            ((n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) := distBound _ _ _ _
      _ ≤ c := by
        rw [RadialMetricAction.distIdentity, NNReal.coe_natCast]
        have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * binEntropyBound τ T ≤ 2 * binEntropyBound (2 * τ) T)) hn0Impl
        linarith
  have hd := (distIdentity_26 w.A hB hLinearMapKer_2 hAddBound_18).1
  rw [spanIdentity_2]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (boxSum Finset.univ fun α => g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (boxSum Finset.univ fun α => g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (honeImpl α₀)
    have hsq : dist (boxSum Finset.univ fun α => g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) (boxSum Finset.univ (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) (submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (honeImpl α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end ZeroFreeHalfPlane.PiCommSMulCommClassTheory
