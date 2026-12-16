module

public import P.RationalPointApproximation.FamilyResidueBounds.DistLePow
public import P.GaussianGeometryEstimates.Ultralimits.OnePointComm
public import P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
public import P.RationalPointApproximation.FamilyResidueBounds.Matrix
import P.RationalPointApproximation.FamilyResidueBounds.NatDegreeIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.Ultralimits
open RadialMetricAction

def sigmaInProof (q l : ℕ) : MixedSampleSpace → ℕ := fun ω => ω (ResidueGeometry.coordIndex q l)
def filterInProof_4 {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaInProof q l₁), lab W l fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q, lab W l (sigmaInProof q l₂)]
def labSigma {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))

def submoduleInProof_226 (q l₁ l₂ : ℕ) : Fin 3 → MixedSampleSpace → ℕ := ![sigmaInProof q l₁, fun ω => (sigmaInProof q l₁ ω + sigmaInProof q l₂ ω) % q, sigmaInProof q l₂]
def filterLab (q l₁ l₂ : ℕ) : Finset MixedAlphabetIndex := {ResidueGeometry.coordIndex q l₁, ResidueGeometry.coordIndex q l₂}
section NameSpanChartKindData
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem filterEqLab {K : Type} [Field K] (W : GaussianGeometry K) (v : Fin 3) :
    filterInProof_4 W l q l₁ l₂ v = lab W l (submoduleInProof_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem dependsOnInProof : DependsOn (ResidueGeometry.pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂)) (filterLab q l₁ l₂ : Set MixedAlphabetIndex) :=
  fun _ _ h => by
    simp [filterLab] at h
    simp [ResidueGeometry.pairVariables, sigmaInProof, h]
theorem dependsOnSubmodule_3 (v : Fin 3) : DependsOn (submoduleInProof_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MixedAlphabetIndex) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnInProof h)
    fin_cases v <;> simp [submoduleInProof_226, h₁, h₂]
theorem resEqFilter {A : ArithmeticGaussianGeometry} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFiltration P (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v) = filterInProof_4 (A.res P) l q l₁ l₂ v := by
  simp only [filterEqLab]
  exact labIdentity_8 P ⟨_, dependsOnSubmodule_3 v⟩
theorem resEqLabSigma {A : ArithmeticGaussianGeometry} (P : Nat.Primes) :
    A.reduceFiltration P (labSigma A.toGaussianGeometry l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ :=
  labIdentity_8 P ⟨_, dependsOnInProof⟩
private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaInProof q a = fun ω => (ResidueGeometry.coordVar q a ω).val := by
  funext ω
  simp only [sigmaInProof, ResidueGeometry.coordVar, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem coordInProof_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    IsUniformLocal (ResidueGeometry.pairVariables (ResidueGeometry.coordVar q l₁) (ResidueGeometry.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt (ResidueGeometry.coordGt hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem submoduleZMod_19 [NeZero q] {U V : MixedSampleSpace → ZMod q} (h : IsUniformLocal (ResidueGeometry.pairVariables U V))
    (v : Fin 3) :
    IsUniformLocal (![U, U + V, V] v) ∧ ResidueGeometry.IsDeterminedBy (![U, U + V, V] v) (ResidueGeometry.pairVariables U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := ResidueGeometry.indepIff.1 h
    fin_cases v
    exacts [hU, PerfectRingCoprimeTwoLeftTheory.addGt_2 h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : GaussianGeometry K)
private theorem labIdentity_11 {Γ Δ : Type} (Z : MixedSampleSpace → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (fun s => l • W.F (PartitionPath.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem existsFinCasesExacts {U V : MixedSampleSpace → ZMod q} (v : Fin 3) :
    ![lab W l U, lab W l (U + V), lab W l V] v = lab W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterInProof_4 W l q l₁ l₂ =
    ![lab W l (ResidueGeometry.coordVar q l₁), lab W l (ResidueGeometry.coordVar q l₁ + ResidueGeometry.coordVar q l₂),
      lab W l (ResidueGeometry.coordVar q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (lab W l) ?_).trans (labIdentity_11 W _ (ZMod.val_injective q))
    funext ω
    simp [sigmaEqCoord hq, ZMod.val_add]
private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ =
      lab W (3 / 2 * l) (ResidueGeometry.pairVariables (ResidueGeometry.coordVar q l₁) (ResidueGeometry.coordVar q l₂)) := by
  refine Eq.trans ?_ (labIdentity_11 W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  rfl
end NameSpanChartKindData

theorem labSigmaEqLog {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    RadialMetricAction.radius (labSigma W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, RadialMetricAction.radius (filterInProof_4 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      RadialMetricAction.conePairing (filterInProof_4 W l q l₁ l₂ v) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := coordInProof_6 hq h
  rw [labSigmaEqLab W hq, filterEqLab_2 W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [labEqPow W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := submoduleZMod_19 h2 v
  rw [existsFinCasesExacts, labEqPow W _ u.1, RadialMetricAction.matrixIdentity, matrixEqMul_26 W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem distLeLog_3 {K : Type} [Field K] (W : GaussianGeometry K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (matrixInProof_12 ρ (filterInProof_4 W l q l₁ l₂ v)) (filterInProof_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (submoduleZMod_19 (coordInProof_6 hq h) v).1
  rw [filterEqLab_2 W hq, existsFinCasesExacts, dist_comm]
  simpa [u.H] using distLePow_11 W l u.1 hρ
theorem evalIdentityLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : GaussianGeometry K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    RadialMetricAction.radius (evalIdentity_7 2 (onePoint_2 K) (filterInProof_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeftTheory.evalIdentityEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeftTheory.triLeLog W l (by omega) ho (coordInProof_6 (by omega) h)
theorem massLeLog {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C} (hA : d.NumberFieldAlgebraMapCondition C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) (fun v => matrixInProof_12 ρ (filterInProof_4 A.toGaussianGeometry l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (massBound hA (fun v => by simp only [filterEqLab]; exact lab_5 hA ⟨_, dependsOnSubmodule_3 v⟩)
    (fun v => supportMonomialMatrix ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (evalIdentity_7 2 (onePoint_2 _) (filterInProof_4 (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (evalIdentityLeLog _ l hq ho h _)))
    ((distBound_22 (A.res ⟨2, Nat.prime_two⟩).mass 2 injectiveOnePoint _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((resEqMatrix_2 _ _).trans
        (congrArg (matrixInProof_12 ρ) (resEqFilter _ v)))).trans_le (distLeLog_3 _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
