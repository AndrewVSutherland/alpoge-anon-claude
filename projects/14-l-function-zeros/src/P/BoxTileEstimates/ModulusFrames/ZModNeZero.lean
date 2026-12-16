module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
import P.BoxTileEstimates.ModulusFrames.InjEqPropext

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' submoduleInProof_35 : σ → ℕ)

abbrev MatrixDimDimData : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (submoduleInProof_35 k.1.1)

abbrev finrankIdentityLowRange : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def onePointSubfield_5 (p : MatrixDimDimData N ch q submoduleInProof_35 × finrankIdentityLowRange N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

abbrev DependsOnMeasureCondition : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (submoduleInProof_35 k.1.1) × ZMod (q' k.1.1)

def zModSubmodule_4 (x : (MatrixDimDimData N ch q submoduleInProof_35 × finrankIdentityLowRange N ch q q') × DependsOnMeasureCondition N ch q' submoduleInProof_35) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def submoduleZMod_83 : (MatrixDimDimData N ch q submoduleInProof_35 × finrankIdentityLowRange N ch q q') × DependsOnMeasureCondition N ch q' submoduleInProof_35 ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) where
  toFun := zModSubmodule_4 N ch q q' submoduleInProof_35
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [zModSubmodule_4, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [zModSubmodule_4, h]

def pre {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35)
    (Z : MixedSampleSpace → finrankIdentityLowRange N ch q q') : w.A.M.F :=
  y.Y (fun o => onePointSubfield_5 N ch q q' submoduleInProof_35 (C o, Z o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C

theorem zModIdentity_25 (w : PairMemDomUpperData) (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35) (Z : MixedSampleSpace → finrankIdentityLowRange N ch q q') (h : IsUniformLocal (pairVariables C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
      (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)),
      IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k = submoduleZMod_41 ch X₁ E X' k ω) ∧
      entropyFiltration w.A.toGaussianGeometry C = w.spanUniv_15 ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (DependsOnMeasureCondition N ch q' submoduleInProof_35) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (DependsOnMeasureCondition N ch q' submoduleInProof_35) h.1
  have hT : IsUniformLocal fun ω => zModSubmodule_4 N ch q q' submoduleInProof_35 ((C ω, Z ω), F ω) :=
    ExportDependsOnTheory.submoduleIndep (indepIff.2 ⟨h, hF, hind.symm⟩) (submoduleZMod_83 N ch q q' submoduleInProof_35)
  set T : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) :=
    fun k ω => zModSubmodule_4 N ch q q' submoduleInProof_35 ((C ω, Z ω), F ω) k with hTdef
  have overIndep_2 : MutuallyIndependent T := (iffCardSubmoduleIndep.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : MutuallyIndependent fun k => g k ∘ T k := ZeroFreeHalfPlane.locLocGt overIndep_2 g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [onePointSubfield_5, submoduleZMod_41, T, zModSubmodule_4, hk]
  · obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hV
      (x := fun k => entropyFiltration w.A.toGaussianGeometry (g k ∘ T k)) fun k => ⟨matrixCondition (hL k), submoduleMatrix_3 (hL k)⟩
    have pairInProof_27 : ∀ k, k.1 ∈ ch → pairVariables (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have hfunImpl : (fun k : σ × Fin N =>
        if k.1 ∈ ch then entropyFiltration w.A.toGaussianGeometry (pairVariables (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => entropyFiltration w.A.toGaussianGeometry (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, pairInProof_27 k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (submoduleInProof_35 k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, valueEqZero_20]
    unfold PairMemDomUpperData.spanUniv_15
    rw [AddLeftCancelDivLtDivOfLtOfDvdTheory.spanIdentity_63 spanInProof_19 (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [pairInProof_27 k hk]; exact hmem k,
      hfunImpl, ZeroFreeHalfPlane.spanIdentity_11 w.A hV hL]
    refine ArithmeticProofFramework.ResidueGeometry.leAntisymmSetoidBoundEq ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, zModSubmodule_4, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, zModSubmodule_4, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, zModSubmodule_4, hk]
  · intro k hk ω
    simp [T, zModSubmodule_4, hk]

end ArtinLSeries.SqrtFrameTheory
