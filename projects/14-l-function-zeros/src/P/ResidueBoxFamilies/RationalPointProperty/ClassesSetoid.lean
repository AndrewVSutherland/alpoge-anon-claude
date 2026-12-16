module

public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsElimInrSetoid
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.ClassesPropDecidableTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def filterPropDecidable (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem iffArtinLSeriesBase (f : Γ → β) (a b : Γ) : filterPropDecidable f a = filterPropDecidable f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ filterPropDecidable f a := by simp [filterPropDecidable]
    rw [h] at ha
    simpa [filterPropDecidable] using ha
  · intro h
    ext y
    simp [filterPropDecidable, h]

end Classes

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem setoidKerGt_2 {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : MixedSampleSpace → Γ) :
    entropyFiltration w.A.toGaussianGeometry (fun o => filterPropDecidable f (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => filterPropDecidable f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => iffArtinLSeriesBase f (X a) (X b)
  unfold entropyFiltration
  rw [hk]

theorem spanLeCard_3 {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 _ _).trans (add_le_add le_rfl ih)

theorem powIdentityDistLe {Θ : Type} {Z : MixedSampleSpace → Θ} (hZImpl : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    radius (entropyFiltration w.A.toGaussianGeometry Z) ≤ σ := by
  have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hZImpl
  have h0 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section SubmoduleConditionMatrixCondition

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def artinLSeriesBase (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  filterPropDecidable fun x => artinLSeriesFilter_3 v i (T x)

theorem leTransEq (v : SpecAlgebraicClosureCarrier) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : artinLSeriesFilter_3 v j x = artinLSeriesFilter_3 v j y) : artinLSeriesFilter_3 v i x = artinLSeriesFilter_3 v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem locGt_18 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : MixedSampleSpace → Γ} (hX : Loc X) :
    Loc fun o => artinLSeriesBase v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show artinLSeriesBase v T i (X x) = artinLSeriesBase v T i (X y)
  rw [hI hxy]

theorem powBoundInProof_1358 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    H (fun o => artinLSeriesBase v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => artinLSeriesBase v T i (X o)) ≤ H X :=
    logIdentityCardBoundLe hX.1 fun ω ω' h => by simp only [h]
  rw [IsUniformLocal.H hX] at h1
  exact h1.trans hH

def famInProof_23 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → FamImpl w Γ
  | 0 => FamilyOperations.aevalIff
  | k + 1 => distDistBound 1 (artinLSeriesBase v T k) (famInProof_23 v T k)

theorem famInProof_45 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (k : ℕ) :
    (famInProof_23 (w := w) v T k).Y X =
      boxSum (Finset.range k) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesBase v T i (X o) := by
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory.existsElimInrSetoid (w := w) X hX (artinLSeriesBase v T) (by
    intro i j hij a b hab
    simp only [artinLSeriesBase, iffArtinLSeriesBase] at hab ⊢
    exact leTransEq v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, IndepIsDenseTheory.spanEqZero]
  | succ k ih =>
    rw [IndepIsDenseTheory.spanIdentity_22 spanInProof_19 (fun i _ => hmem i), ← ih]
    show (famInProof_23 (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => artinLSeriesBase v T k (X o)) = _
    rw [one_smul]

theorem famInProof_40 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) :
    (famInProof (w := w) m v T).Y X =
      boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesBase v T i (X o) := by
  show spanRange_16 (w := w) v T X = _
  unfold spanRange_16
  congr 1
  funext i
  exact (setoidKerGt_2 (w := w) (fun x => artinLSeriesFilter_3 v i (T x)) X).symm

theorem rationalPointFam_5 {S S₁ δ σ : ℝ} (hr : ElimBoundHRData S S₁ δ) (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (hb0Impl : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (hkbImpl : k * b ≤ S / 10 ^ 9) :
    RationalPointInProof (famInProof_23 (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.aevalIff w.bGt, by simp [famInProof_23, FamilyOperations.aevalIff]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have hPowEqMulAssoc : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at hkbImpl ⊢; nlinarith) hkbImpl
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.hPowBound_6
      simp only [NNReal.coe_one]
      linarith
    have step := rationalPointLog hr 1 h1 (artinLSeriesBase v T k) hσ hPowIdentity_12 (powBoundInProof_1358 v T k hH) hk' hPowEqMulAssoc (ih hk' hPowEqMulAssoc)
    refine rationalPoint step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem logBound_395 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    ElimBoundHRData S S₁ δ → ∀ (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    RationalPointInProof (famInProof (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      submoduleInProof_46 (famInProof (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ hPowIdentity_12 hH hR hD
  have hS₁ := hr.hPowBound_6
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.hLe_9
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div hValueNonneg).mpr (le_trans hr.hOneBound hσ))
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
  have hb0Impl : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogBound_40
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have charZeroSubEqZero : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have hA0Impl : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := rationalPointFam_5 (w := w) hr v T hσ hPowIdentity_12 hH rfl rfl ha0 hb0Impl m (charZeroSubEqZero.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [famInProof_40, ← famInProof_45 (w := w) v T X hX m]
    refine rationalPoint hacc charZeroSubEqZero hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : MixedSampleSpace → Γ, IsUniformLocal X
    · obtain ⟨X, hX⟩ := hex
      rw [submoduleIdentity_5 _ X hX, famInProof_40]
      calc radius (boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesBase v T i (X o))
          ≤ ∑ i ∈ Finset.range m, radius (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesBase v T i (X o)) :=
            spanLeCard_3 _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            powIdentityDistLe (locGt_18 v T i hX.1) (by linarith) (powBoundInProof_1358 v T i hH X hX)
        _ = m * σ := by simp
    · unfold submoduleInProof_46
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end SubmoduleConditionMatrixCondition

end ArtinLSeries.Base.ClassesPropDecidableTheory
