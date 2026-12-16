module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.ValRevRangeMonoTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem addIdentity_811 (v : SpecAlgebraicClosureCarrier) (Z Z' : Fin (m + 1) → ℤ) : revAevalIdentity v (Z + Z') = revAevalIdentity v Z + revAevalIdentity v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (matrixInProof_53 m s) Z Z'

private theorem subIdentity_280 (v : SpecAlgebraicClosureCarrier) (Z Z' : Fin (m + 1) → ℤ) : revAevalIdentity v (Z - Z') = revAevalIdentity v Z - revAevalIdentity v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (matrixInProof_53 m s) Z Z'

private theorem matrixMulVecSmulEq (v : SpecAlgebraicClosureCarrier) (c : ℤ) (Z : Fin (m + 1) → ℤ) : revAevalIdentity v (c • Z) = c • revAevalIdentity v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (matrixInProof_53 m s) c Z

theorem addIdentity_275 (v : SpecAlgebraicClosureCarrier) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    artinLSeriesFilter_3 v i (x + y) = artinLSeriesFilter_3 v i x + artinLSeriesFilter_3 v i y := by
  funext p
  exact congrFun (addIdentity_811 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem subIdentity_96 (v : SpecAlgebraicClosureCarrier) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    artinLSeriesFilter_3 v i (x - y) = artinLSeriesFilter_3 v i x - artinLSeriesFilter_3 v i y := by
  funext p
  exact congrFun (subIdentity_280 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem artinLSeriesEq_14 (v : SpecAlgebraicClosureCarrier) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    artinLSeriesFilter_3 v i (c • x) = c • artinLSeriesFilter_3 v i x := by
  funext p
  exact congrFun (matrixMulVecSmulEq v c (fun l => x (p.1, l))) p.2

private theorem ltSuccOfLeGt (s : ℤ) (injRingHom : k ≤ m) (D : matrixInProof_2 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    revAevalIdentity (some s) (fun j => matrixInProof_206 (m := m) k D (φ, j)) l =
      revAevalIdentity (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : revAevalIdentity (some s) (fun j => matrixInProof_206 (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [revAevalIdentity, aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53, matrixInProof_206, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : revAevalIdentity (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [revAevalIdentity, aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem leTransLtSuccOfLe (s : ℤ) {i : ℕ} (hi : i ≤ k) (injRingHom : k ≤ m) {D D' : matrixInProof_2 κ k → ℤ}
    (h : artinLSeriesFilter_3 (some s) i D = artinLSeriesFilter_3 (some s) i D') :
    artinLSeriesFilter_3 (some s) i (matrixInProof_206 (m := m) k D) = artinLSeriesFilter_3 (some s) i (matrixInProof_206 (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [artinLSeriesFilter_3] at e ⊢
  rw [ltSuccOfLeGt s injRingHom D p.1 p.2 hl, ltSuccOfLeGt s injRingHom D' p.1 p.2 hl]
  exact e

private theorem ltSuccOfLeValRevGt (D : matrixInProof_2 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    revAevalIdentity none (fun j => matrixInProof_206 (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [revAevalIdentity, Function.comp, matrixInProof_206, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem zeroApplyReduceDIte {i : ℕ} (hi : i + k < m) (D : matrixInProof_2 κ k → ℤ) :
    artinLSeriesFilter_3 none i (matrixInProof_206 (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [artinLSeriesFilter_3, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [ltSuccOfLeValRevGt]
  simp only [hk, ↓reduceDIte]

theorem reduceDIteSim {i : ℕ} (hi : m ≤ i + k) (injRingHom : k ≤ m) {D D' : matrixInProof_2 κ k → ℤ}
    (h : artinLSeriesFilter_3 none (i + k - m) D = artinLSeriesFilter_3 none (i + k - m) D') :
    artinLSeriesFilter_3 none i (matrixInProof_206 (m := m) k D) = artinLSeriesFilter_3 none i (matrixInProof_206 (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [artinLSeriesFilter_3]
  rw [ltSuccOfLeValRevGt, ltSuccOfLeValRevGt]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [artinLSeriesFilter_3, revAevalIdentity, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end ArtinLSeries.CoefficientNets.ValRevRangeMonoTheory
