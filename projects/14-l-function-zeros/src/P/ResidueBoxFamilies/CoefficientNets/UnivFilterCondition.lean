module

public import P.ResidueBoxFamilies.CoefficientNets.RangeWittVector
public import P.ResidueBoxFamilies.CoefficientNets.DifferentialEqAevalAeval
public import P.ResidueBoxFamilies.CoefficientNets.DistLeMul
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.YChooseEqZeroOfLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory
  ArtinLSeries.ShiftedCoefficientFamilies.InjectiveIffBijectiveBijectiveTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section CondSuccCondition

variable {Γ : Type} [Fintype Γ]

theorem leAntisymmTransEq_3 {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) : CondSuccCondition y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem valuationStrictBound_3 {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e) (h' : CondSuccCondition y' y'' e') :
    CondSuccCondition y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem leAntisymmTransEq_2 {y y' : FamImpl w Γ} (h : ∀ X, IsUniformLocal X → y.Y X = y'.Y X) : CondSuccCondition y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem succAddZero {t t' : ℕ → FamImpl w Γ} (h : ∀ i, CondSuccCondition (t i) (t' i) 0) (n : ℕ) :
    CondSuccCondition (differentialEqAevalAeval t n) (differentialEqAevalAeval t' n) 0 := by
  induction n with
  | zero => exact leAntisymmTransEq_2 fun _ _ => rfl
  | succ n ih =>
    have := CondSuccCondition.add ih (h n)
    rw [add_zero] at this
    exact this

end CondSuccCondition

theorem leAntisymmSetoidBoundEq {Γ Δ Δ' : Type} (X : MixedSampleSpace → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => f' (X o)) := by
  unfold entropyFiltration
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem aevalIdentityEqZ {m : ℕ} (Z : Fin (m + 1) → ℤ) : aevalIdentity_6 (0 : ℤ) Z = Z := by
  funext i
  simp only [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section EtaleCoordinates

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem zModGtFam (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {carrierInProof : Type} (ψ : Γ → carrierInProof) (g : carrierInProof → ι → ℤ) (hg : ∀ γ j, polynomialIdentityGt_2 v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (isSymmInProof_32 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        rangeWittVector v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        rangeWittVector v T p.1 p.2).card) ≤ H) :
    Le (zMod_175 v T) (famInProof_11 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (famInProof_11 1 ψ : FamImpl w Γ) (2 * toFunToLex τ H) := by
  refine ⟨bijectiveGtZMod_7 v T, fun A X modInProof => ?_⟩
  simp only [famInProof_13, one_smul]
  exact ArtinLSeries.CoefficientNets.NatCastCardFilterExpectEqSumDivTheory.distLeMul_37 (bijectiveGtZMod_7 v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (rangeWittVector v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [zMod_175, zMod_23, rangeWittVector, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) isSymmInProof_32 hτ hH A X modInProof

def UnivFilterCondition_5 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        rangeWittVector v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        rangeWittVector v T p.1 p.2).card) ≤ H

theorem zModGt_92 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, artinLSeriesFilter_3 v i x = g i (h i x)) {τ H : ℝ} (hR : UnivFilterCondition_5 v T q q' τ H) :
    Le (zMod_175 v T)
      (differentialEqAevalAeval (fun i => famInProof_11 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_37 i p.2) r)
      (differentialEqAevalAeval (fun i => famInProof_11 1 fun γ => h i (T γ)) r : FamImpl w Γ) (r * (2 * toFunToLex τ H)) := by
  have := actMemRange (bijectiveGtZMod_7 v T) r fun i _ =>
    zModGtFam (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem zModGtFam_2 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : UnivFilterCondition_5 v T q q' τ H) :
    Le (zMod_175 v T) (famInProof_11 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (famInProof_11 ρ₀ T : FamImpl w Γ) (ρ₀ * (2 * toFunToLex τ H)) := by
  have h1 := actSmul (zModGtFam (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => polynomialIdentityGt_2 v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := actInProof_2 (actInProof_3 h1 (leAntisymmTransEq_2 (y' := famInProof_11 ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [FamImpl.smul, famInProof_13, one_smul]))
    (leAntisymmTransEq_2 (y' := famInProof_11 ρ₀ T) fun X _ => by simp only [FamImpl.smul, famInProof_13, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem zModIffLift (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    zMod_37 i A = zMod_37 i B ↔ artinLSeriesFilter_3 (some 0) i (lift A) = artinLSeriesFilter_3 (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), artinLSeriesFilter_3 (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change aevalIdentity_6 (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [aevalIdentityEqZ]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem famZMod_17 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, artinLSeriesFilter_3 v i x = g i (h i x))
    {τ H : ℝ} (hR : UnivFilterCondition_5 v T q q' τ H) :
    Le (zMod_175 v T) (famZMod_10 (q' := q') v ρ₀ Y)
      (add (differentialEqAevalAeval (fun i => famInProof_11 1 fun γ => h i (T γ)) r) (famInProof_11 ρ₀ T) : FamImpl w Γ)
      ((r + ρ₀) * (2 * toFunToLex τ H)) := by
  have mulLeAdd : ∀ i, CondSuccCondition (w := w)
      (famInProof_11 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_37 i p.2)
      (famInProof_11 1 fun p => artinLSeriesFilter_3 (some 0) i (lift p.2)) 0 := fun i => leAntisymmTransEq_2 fun X _ => by
    simp only [famInProof_13]
    rw [leAntisymmSetoidBoundEq X _ _ fun a a' => zModIffLift i a.2 a'.2]
  have hC := valuationStrictBound_3 (succAddZero mulLeAdd r)
    (leAntisymmTransEq_3 (famInProof_16 r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have hL1Impl := CondSuccCondition.add (leAntisymmTransEq_2 (y := famZMod_22 (q' := q') v Y) fun _ _ => rfl)
    (CondSuccCondition.add hC (leAntisymmTransEq_2 (y := famInProof_11 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : CondSuccCondition (add (famZMod_22 (q' := q') v Y) (add (famInProof r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (famInProof_11 ρ₀ fun p => p.2)))
      (famZMod_10 v ρ₀ Y) 0 := leAntisymmTransEq_2 fun X _ => by
    simp only [add, FamImpl.famInProof_4, famZMod_22, FamImpl.comapSubmodule, algebraMapIdentity, famZMod_10, zModLift, famInProof, spanRange_16, famInProof_13]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact leAntisymmSetoidBoundEq X _ _ fun a a' => (zModIffLift i a.2 a'.2).symm
  have hR2Impl : CondSuccCondition (add (aevalIff : FamImpl w Γ) (add (differentialEqAevalAeval (fun i => famInProof_11 1 fun γ => h i (T γ)) r) (famInProof_11 ρ₀ T)))
      (add (differentialEqAevalAeval (fun i => famInProof_11 1 fun γ => h i (T γ)) r) (famInProof_11 ρ₀ T)) 0 :=
    leAntisymmTransEq_2 fun X _ => by simp [add, FamImpl.famInProof_4, aevalIff]
  have hle := eNNRealBound (zModFamZMod_2 v T Y) (eNNRealBound (zModGt_92 v T h g hg hR) (zModGtFam_2 v T ρ₀ hR))
  have := actInProof_2 (actInProof_3 hle (valuationStrictBound_3 hL1Impl hL2)) hR2Impl
  exact actInProof this (le_of_eq (by ring))

end EtaleCoordinates

end ArtinLSeries.ShiftedCoefficientFamilies.YChooseEqZeroOfLtTheory
