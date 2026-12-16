import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.GaussianGeometryMethod.UltralimitSequences.ComapEqValuation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem zIdentity_14 (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) : finrankIdentity dep (0 : ι → uniformOnInProof) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [finrankIdentity]

def matrixDep_16 (s : Finset (FamElimInrDepNilData dep)) (y : ι → uniformOnInProof) (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) : matrixInProof_2 dep → submoduleProjectiveVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y (FamElimInrDepNilData.submatrixIdentity β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem emptyEqZ (y : ι → uniformOnInProof) (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) : matrixDep_16 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrixDep_16]

theorem univEqFinrankIdentity_2 (y : ι → uniformOnInProof) (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) : matrixDep_16 Finset.univ y Z = finrankIdentity dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrixDep_16, finrankIdentity]

theorem insertIdentity_6 {s : Finset (FamElimInrDepNilData dep)} {β : FamElimInrDepNilData dep} (hβ : β ∉ s) (y : ι → uniformOnInProof) (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) :
    matrixDep_16 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y (FamElimInrDepNilData.submatrixIdentity β)) (matrixDep_16 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, hγ, hβ]
    · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, hγ]
  · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]

theorem finrankIdentityDep_3 {P : (matrixInProof_2 dep → submoduleProjectiveVarieties) → Prop} {y : ι → uniformOnInProof} {Z : matrixInProof_2 dep → submoduleProjectiveVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y (FamElimInrDepNilData.submatrixIdentity β)) V)) : P (finrankIdentity dep y Z) := by
  rw [← univEqFinrankIdentity_2]
  induction (Finset.univ : Finset (FamElimInrDepNilData dep)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertIdentity_6 hβ y Z ▸ step _ β ih

def matrixDep_7 {A : Type} [CommRing A] (y : ι → A) : (matrixInProof_2 dep → A) →+ (matrixInProof_2 dep → A) where
  toFun := finrankIdentity dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [finrankIdentity]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [finrankIdentity, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjectiveDep {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (matrixDep_7 (dep := dep) y) := fun v =>
  ⟨finrankIdentity dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixDep_7, finrankIdentity]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem nStrictBound_2 (hd : ∀ l, dep l ≤ n) (β : FamElimInrDepNilData dep) : FamElimInrDepNilData.matrixDep β < n := lt_of_lt_of_le β.2 (hd _)

def arithmeticInProof_12 (hd : ∀ l, dep l ≤ n) (β : FamElimInrDepNilData dep) : Fin n := ⟨FamElimInrDepNilData.matrixDep β, nStrictBound_2 hd β⟩

def arithmeticInProof_216 (s t : FamElimInrDepNilData dep → ℝ≥0) (α : matrixInProof_2 dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem depInProof_40 (hd : ∀ l, dep l ≤ n) (s t : FamElimInrDepNilData dep → ℝ≥0) :
    wt dep (n := n) s t = elimInProof_19 (fun α => arithmeticInProof_12 hd α.1) (arithmeticInProof_216 s t) := by
  funext q
  simp [wt, elimInProof_19, elimInProof_7, arithmeticInProof_12, arithmeticInProof_216, Fin.ext_iff]

theorem depEqElim (hd : ∀ l, dep l ≤ n) (s t : FamElimInrDepNilData dep → ℝ≥0) (β : FamElimInrDepNilData dep) (j : Fin n) :
    wt dep s t ((β, false), j) = elimInProof_7 (arithmeticInProof_12 hd β) (s β) j := by
  simp [depInProof_40 hd, elimInProof_19, arithmeticInProof_216]

theorem depEqElim_2 (hd : ∀ l, dep l ≤ n) (s t : FamElimInrDepNilData dep → ℝ≥0) (β : FamElimInrDepNilData dep) (j : Fin n) :
    wt dep s t ((β, true), j) = elimInProof_7 (arithmeticInProof_12 hd β) (t β) j := by
  simp [depInProof_40 hd, elimInProof_19, arithmeticInProof_216]

theorem depInProof_22 (s s' t t' : FamElimInrDepNilData dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem depInProof_36 (ξ : ℝ≥0) (s t : FamElimInrDepNilData dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem depInProof_38 (hd : ∀ l, dep l ≤ n) {s t : FamElimInrDepNilData dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hd, elimInProof_7] using congrFun h ((β, false), arithmeticInProof_12 hd β)
  · simpa [depEqElim_2 hd, elimInProof_7] using congrFun h ((β, true), arithmeticInProof_12 hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def depInProof_95 (ϖ : ι) (h1 : dep ϖ = 1) : FamElimInrDepNilData dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem depIff_9 {ϖ : ι} (h1 : dep ϖ = 1) {β : FamElimInrDepNilData dep} : FamElimInrDepNilData.submatrixIdentity β = ϖ ↔ β = depInProof_95 ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : FamElimInrDepNilData dep => b.1.1) e

theorem singleEqInr (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : FamElimInrDepNilData dep → ℝ≥0}
    (hs : ∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (depInProof_95 ϖ h1, false) then elimInProof_7 (arithmeticInProof_12 hd (depInProof_95 ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = depInProof_95 ϖ h1 <;> simp [depEqElim hd, hs, depIff_9 h1, hβ, elimInProof_7]
  · simp [wt]

end Weights

theorem valuationLtR {R : UltrafilterFilterAtTopUniformOnData} {X : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X R.logInProof_17) {u : uniformOnInProof} (hu : R.FilterExpCondition_2 u)
    (h0 : R.logHeightLeFinrank_2 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.MatrixDerivationCondition (u • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowInProof_2 h.finitePlaceEqFinrank _ ?_
  filter_upwards [PrimePowerModules.FramesWeightsTheory.expBound_21 (PrimePowerModules.FramesWeightsTheory.tendstoGtLog_4 hu) (h0.trans_lt hε),
    UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJImpl

end Arithmetic.G
