module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeasurableSetIocIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem spanIdentity_90 (A : ArithmeticGaussianGeometry) {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k}
    (hX : MutuallyIndependent submoduleExpIdentity_31) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k)) (t : List ι) :
    boxSum Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => boxSum Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using spanEqZero_3 (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (submoduleMatrix_19 A (submoduleExpIdentity_31 k)).zero
      | cons b t ih' => exact (submoduleMatrix_19 A (submoduleExpIdentity_31 k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (distIdentity_18 A hX (fun k => hu a k) hmem).2]

private theorem spanIdentity_170 (A : ArithmeticGaussianGeometry) {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k}
    (hX : MutuallyIndependent submoduleExpIdentity_31) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k)) :
    boxSum Finset.univ (fun k => boxSum Finset.univ fun l => u l k) =
      boxSum Finset.univ fun l => boxSum Finset.univ (u l) := by
  exact spanIdentity_90 A hX u hu _

theorem spanIdentity_102 {sc sc' : UltrafilterTendstoAtTopRepData} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (scInProof_8 : ∀ α l, w.AtTopMeasureCondition sc' (q α) (b α l)) (c : ℝ≥0)
    (hJImpl : ∀ α (V : MixedSampleSpace → ZMod (q α)), (J α).Y V = boxSum Finset.univ fun l => c • (scInProof_8 α l).Y V)
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (hX : IsUniformLocal (fun ω k => X k ω)) :
    w.spanUniv_7 N J X = boxSum Finset.univ fun l => c • w.spanUniv_7 N (fun α => scInProof_8 α l) X := by
  obtain ⟨hU, hI⟩ := iffCardSubmoduleIndep.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (scInProof_8 k.1 l).Y (X k) ∈ submoduleMatrix_14 w.A (X k) := fun l k =>
    (submoduleMatrix_19 w.A (X k)).smul c _ ⟨(scInProof_8 k.1 l).fix _ (hU k), (scInProof_8 k.1 l).mean _ (hU k)⟩
  have e1 : w.spanUniv_7 N J X = boxSum Finset.univ fun k : σ × Fin N => boxSum Finset.univ fun l => c • (scInProof_8 k.1 l).Y (X k) :=
    spanIdentity fun k _ => hJImpl k.1 (X k)
  rw [e1, spanIdentity_170 w.A hI (fun l k => c • (scInProof_8 k.1 l).Y (X k)) hmem]
  refine spanIdentity fun l _ => ?_
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_7 ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_2
  rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]

theorem distIdentity_148 {sc sc' : UltrafilterTendstoAtTopRepData} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (J' : ∀ α, w.AtTopMeasureCondition sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1))
    (hX : IsUniformLocal (fun ω k => X k ω)) :
    dist (w.spanUniv_7 N J X) (w.spanUniv_7 N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := iffCardSubmoduleIndep.1 hX
  exact distIdentity_25 w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end ArtinLSeries.MeasurableSetIocIndicatorTheory

end
