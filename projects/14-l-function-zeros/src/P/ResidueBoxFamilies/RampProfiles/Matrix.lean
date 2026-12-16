module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.RangeFactorizationToNatEqMaxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.ProjectiveLineCones

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def matrixInProof_789 {G : Type} {κ r : ℕ} (𝓔 : Finset (matrixInProof_2 κ r → ℤ)) (N : ℕ) (γ : G → CoeffEvalCondition 𝓔 N) : ArtinLSeriesCarrier_2 G κ r → ℤ :=
  fun α => matrixInProof_47 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem cardLeIcc {κ r : ℕ} (𝓔 : Finset (matrixInProof_2 κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) (hb : ∀ x α, |matrixInProof_47 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (CoeffEvalCondition 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (matrixInProof_2 κ r) := by
  have hsub : Finset.univ.image (matrixInProof_47 𝓔 N) ⊆
      Fintype.piFinset fun _ : matrixInProof_2 κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem locGt_7 {Γ Δ : Type} {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem submoduleMatrix_187 {Γ Δ : Type} {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) :
    IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry (f ∘ X)) := by
  intro g hg
  refine submoduleMatrix_3 (locGt_7 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem submoduleMatrixMembership_9 {Γ Δ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) :
    entropyFiltration w.A.toGaussianGeometry (f ∘ X) ∈ submoduleMatrix_14 w.A X := by
  refine ⟨submoduleMatrix_187 hX f, ?_⟩
  have e : entropyFiltration w.A.toGaussianGeometry (f ∘ X) = entropyFiltration w.A.toGaussianGeometry (Set.rangeFactorization f ∘ X) :=
    leAntisymmSetoidBoundEq (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact valueEqZero_63 _ (locGt_7 hX _)

theorem foldrMemSubmoduleMatrix {Γ ι : Type} (Z : MixedSampleSpace → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ submoduleMatrix_14 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ submoduleMatrix_14 w.A Z := by
  induction l with
  | nil => exact (submoduleMatrix_19 w.A Z).zero
  | cons i l ih => exact (submoduleMatrix_19 w.A Z).box _ (hu i) _ ih

theorem spanIdentity_90 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ submoduleMatrix_14 w.A (Z k)) :
    boxSum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => boxSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, RadialMetricAction.boxEqTop]
  | cons i l ih =>
    show boxSum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      boxSum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => boxSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((distIdentity_18 w.A hZImpl (fun k => hu k i)
      fun k => foldrMemSubmoduleMatrix (Z k) l (u k) fun j => hu k j).2).symm

theorem matrixFam_2 {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (matrixInProof_2 κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (matrixInProof_47 𝓔 N)) (v : SpecAlgebraicClosureCarrier) (ρ : ℝ≥0) :
    CondSuccCondition (ShiftedCoefficientFamilies.famInProof_19 (w := w) r v ρ (matrixInProof_789 (G := G) 𝓔 N))
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound ρ id (famInProof (w := w) r v (matrixInProof_47 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨hGDivisibility, hI⟩ := (iffCardSubmoduleIndep (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (hGDivisibility g).1
  have mulLeAdd : ∀ i, entropyFiltration w.A.toGaussianGeometry (fun o => artinLSeriesFilter_3 v i (matrixInProof_789 (G := G) 𝓔 N (X o))) =
      boxSum Finset.univ fun g => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (spanIdentity_11 w.A (locLocGt hI fun _ x => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N x)) fun g => locGt_7 (hL g) _).symm
    refine leAntisymmSetoidBoundEq ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have hMonoIdentity_9 : entropyFiltration w.A.toGaussianGeometry (fun o => matrixInProof_789 (G := G) 𝓔 N (X o)) =
      boxSum Finset.univ fun g => entropyFiltration w.A.toGaussianGeometry fun o => id (X o g) := by
    have e : entropyFiltration w.A.toGaussianGeometry (fun o => matrixInProof_789 (G := G) 𝓔 N (X o)) = entropyFiltration w.A.toGaussianGeometry X := by
      refine leAntisymmSetoidBoundEq ?_ ?_
      · intro o o' e
        exact congrArg (matrixInProof_789 (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (spanIdentity_11 w.A hI hL).symm
  have hmem : ∀ g i, (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g))) ∈
      submoduleMatrix_14 w.A (fun o => X o g) := fun g i => submoduleMatrixMembership_9 (hL g) (fun x => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N x))
  have hA : ∀ g, (boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g))) ∈
      submoduleMatrix_14 w.A (fun o => X o g) := fun g => foldrMemSubmoduleMatrix _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • entropyFiltration w.A.toGaussianGeometry fun o => id (X o g)) ∈ submoduleMatrix_14 w.A (fun o => X o g) :=
    fun g => (submoduleMatrix_19 w.A _).smul ρ _ (submoduleMatrixMembership_9 (hL g) id)
  have e1 : (boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_789 (G := G) 𝓔 N (X o))) =
      boxSum Finset.univ fun g => boxSum (Finset.range r) fun i =>
        entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g)) := by
    rw [show (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_789 (G := G) 𝓔 N (X o))) =
      fun i => boxSum Finset.univ fun g => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g)) from funext mulLeAdd]
    exact (spanIdentity_90 hI (Finset.range r).toList
      (fun g i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • entropyFiltration w.A.toGaussianGeometry (fun o => matrixInProof_789 (G := G) 𝓔 N (X o)) =
      boxSum Finset.univ fun g => ρ • entropyFiltration w.A.toGaussianGeometry fun o => id (X o g) := by
    rw [hMonoIdentity_9, ZeroFreeHalfPlane.spanIdentity_3]
  show (boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_789 (G := G) 𝓔 N (X o))) ⊞₂
      ρ • entropyFiltration w.A.toGaussianGeometry (fun o => matrixInProof_789 (G := G) 𝓔 N (X o)) =
    boxSum Finset.univ fun g => (boxSum (Finset.range r) fun i =>
      entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o g))) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => id (X o g)
  rw [e1, e2]
  exact (distIdentity_18 w.A hI hA hB).2

theorem zMod_124 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (matrixInProof_2 κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    (hB : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (realInProof_54 : (q' : ℝ) ≤ q) (logInProof_150 : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (ArtinLSeriesCarrier_2 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : FamImpl w (Box fun _ : ArtinLSeriesCarrier_2 G κ r => q)) :
    Le (zMod_51 (G := G) 𝓔 N) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ₀ : ℝ≥0) id (famInProof (w := w) r v (matrixInProof_47 𝓔 N))) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hscImpl.1
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hOneLeIffNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have hLogLePow_14 : (Fintype.card (ArtinLSeriesCarrier_2 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have supportInProof_11 : ∀ (γ : G → CoeffEvalCondition 𝓔 N) (α : ArtinLSeriesCarrier_2 G κ r), (|matrixInProof_789 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((matrixInProof_789 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|matrixInProof_789 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have hLogEqLogNatCastNonneg_5 : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) realInProof_54).trans logInProof_150
  have hqqImpl : Real.log (∏ _α : ArtinLSeriesCarrier_2 G κ r, (q : ℝ)) + Real.log (∏ _α : ArtinLSeriesCarrier_2 G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left logInProof_150 (Nat.cast_nonneg (Fintype.card (ArtinLSeriesCarrier_2 G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left hLogEqLogNatCastNonneg_5 (Nat.cast_nonneg (Fintype.card (ArtinLSeriesCarrier_2 G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |matrixInProof_47 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((matrixInProof_47 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |matrixInProof_47 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ coefficientNormInProof)
        linarith
  have hcard := cardLeIcc 𝓔 N b hinj hb
  have hCardIdentity_178 : (Fintype.card (ArtinLSeriesCarrier_2 G κ r) : ℝ) = (Fintype.card (matrixInProof_2 κ r) * Fintype.card G : ℕ) := by
    simp only [ArtinLSeriesCarrier_2, matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hLogIdentity_5 : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → CoeffEvalCondition 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have hpowImpl : ((Fintype.card (CoeffEvalCondition 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (matrixInProof_2 κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (matrixInProof_2 κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (matrixInProof_2 κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (CoeffEvalCondition 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg hT0Impl _
    · calc Real.log ((Fintype.card (CoeffEvalCondition 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (matrixInProof_2 κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) hpowImpl
        _ = ((Fintype.card (matrixInProof_2 κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (ArtinLSeriesCarrier_2 G κ r) : ℝ) * (2 * Θ) := by
            rw [hCardIdentity_178]
            exact mul_le_mul_of_nonneg_left hLogIdentity_5 (Nat.cast_nonneg _)
        _ ≤ _ := hLogLePow_14
  have hnm : (Fintype.card (ArtinLSeriesCarrier_2 G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have hLe := ShiftedCoefficientFamilies.zModGt_36 (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → CoeffEvalCondition 𝓔 N) hscImpl v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (matrixInProof_789 𝓔 N) supportInProof_11 hqqImpl hΓ hnm
  have h2 := actInProof_2 hLe (matrixFam_2 (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end ArtinLSeries.CoefficientNets.RangeFactorizationToNatEqMaxTheory
