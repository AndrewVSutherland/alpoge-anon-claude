module
public import P.SmallPlaneModels.SectionLatticeNorms.Points
public import P.SmallPlaneModels.SectionLatticeNorms.NormLeMax

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem coeffLeAdd_12 {D n : ℕ} {u : K} (hu : η.AddSubmonoidTotalDegreeCondition D u) (hn : η.transcendentalEqFinrank ≤ n) :
    ∃ (z : Fin η.transcendentalEqFinrank → ℂ) (a₀ : Fin η.transcendentalEqFinrank), η.univSup v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.transcendentalEqFinrank → ∀ M : ℝ, (∀ i, v ((η.aevalIdentityTrace (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.univSupEqNorm (v := v) (B := B) u
  have hmem := hφ₀
  simp only [pointsImpl, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, hMulLeAdd, hHrange_7⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := rangeEqEval η v.embedding (transcendentalInProof_12 j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ hHrange_7
  have hpts : ∀ a, φ a ∈ η.pointsImpl v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 hMulLeAdd) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact normLeUnivSup (hpts a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.aevalIdentityTrace (u ^ (j + 1))).map v.embedding).eval (existsIdealMvPolynomial j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have hdegImpl : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine evalLeAdd ((natDegree_map_le).trans (hb.natDegreeLeD_2.trans hdegImpl)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem univSupLeMax {D n : ℕ} {u : K} (hu : η.AddSubmonoidTotalDegreeCondition D u) (hn : η.transcendentalEqFinrank ≤ n) {A : ℝ}
    (h : ∀ j, j < η.transcendentalEqFinrank → ∀ i, v ((η.aevalIdentityTrace (u ^ (j + 1))).coeff i) ≤ A) :
    η.univSup v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := coeffLeAdd_12 (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.valuePos_52 0)
  rw [hsup]
  refine (normLeMax_7 z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem univSupLePow {D n : ℕ} {u : K} (hu : η.AddSubmonoidTotalDegreeCondition D u) (hn : η.transcendentalEqFinrank ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.transcendentalEqFinrank → ∀ i, v ((η.aevalIdentityTrace (u ^ (j + 1))).coeff i) ≤ δ * η.univSup v B u ^ j) :
    η.univSup v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := coeffLeAdd_12 (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.valuePos_52 0).trans (by simp))
  rw [hsup]
  refine (normLeCard_7 z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.transcendentalEqFinrank := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end Arithmetic.CurveReduction
