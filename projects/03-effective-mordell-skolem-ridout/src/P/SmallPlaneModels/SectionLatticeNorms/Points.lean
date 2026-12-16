module
public import P.SmallPlaneModels.SectionLatticeNorms.DetLogIff
public import P.SmallPlaneModels.SectionLatticeNorms.RangeLagrange

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def pointsImpl : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.detLogIff v.embedding (existsIdealMvPolynomial j)

variable (η v B) in
def univSup (u : K) : ℝ := ⨆ φ : η.pointsImpl v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem algebraMapEqEmbedding_4 {φ : K →+* ℂ} (hφ : φ ∈ η.pointsImpl v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = existsIdealMvPolynomial j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem algebraMapIdentity_296 {φ : K →+* ℂ} (hφ : φ ∈ η.pointsImpl v B) (c : F) : ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (algebraMapEqEmbedding_4 hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem embeddingSubsetPoints {j : ℕ} (hj : j ≤ B) : η.detLogIff v.embedding (existsIdealMvPolynomial j) ⊆ η.pointsImpl v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem aevalIdentity_178 {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem embeddingEqCoeff (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem aevalIdentity_119 : (η.pointsImpl v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := rangeEqEval η v.embedding (transcendentalInProof_12 j)
  exact hφ ▸ Set.finite_range φ

theorem pointsInProof_12 : (η.pointsImpl v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := rangeEqEval η v.embedding (transcendentalInProof_12 0)
  have : Nonempty (Fin η.transcendentalEqFinrank) := ⟨⟨0, η.valuePos_52⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (embeddingSubsetPoints (Nat.zero_le B))

theorem normLeUnivSup {φ : K →+* ℂ} (hφ : φ ∈ η.pointsImpl v B) (u : K) : ‖φ u‖ ≤ η.univSup v B u := by
  have := (aevalIdentity_119 (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.pointsImpl v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem univSupEqNorm (u : K) : ∃ φ ∈ η.pointsImpl v B, η.univSup v B u = ‖φ u‖ := by
  have := (aevalIdentity_119 (η := η) (v := v) (B := B)).to_subtype
  have := (pointsInProof_12 (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.pointsImpl v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem univSupNonneg (u : K) : 0 ≤ η.univSup v B u := by
  obtain ⟨φ, -, h⟩ := η.univSupEqNorm (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem univSupBound_5 (u w : K) : η.univSup v B (u + w) ≤ η.univSup v B u + η.univSup v B w := by
  obtain ⟨φ, hφ, h⟩ := η.univSupEqNorm (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (normLeUnivSup hφ u) (normLeUnivSup hφ w))

omit [NumberField F] in
theorem univSupIdentity (c : F) (u : K) : η.univSup v B (c • u) = v c * η.univSup v B u := by
  have h : ∀ φ : η.pointsImpl v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, algebraMapIdentity_296 φ.2]
  simp only [univSup, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem univSupBound_3 (u w : K) : η.univSup v B (u * w) ≤ η.univSup v B u * η.univSup v B w := by
  obtain ⟨φ, hφ, h⟩ := η.univSupEqNorm (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (normLeUnivSup hφ u) (normLeUnivSup hφ w) (norm_nonneg _) (univSupNonneg u)

theorem univSupBound_2 {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.univSup v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.univSup v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.univSupEqNorm (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (univSupBound_3 _ _).trans (mul_le_mul_of_nonneg_left ih (univSupNonneg _))

theorem univSupIdentity_2 (u : K) (j : ℕ) : η.univSup v B (u ^ j) = η.univSup v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.univSupEqNorm (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (normLeUnivSup hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.univSupEqNorm (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact normLeUnivSup hφ _

theorem univSupLeAdd_2 {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.univSup v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.univSupEqNorm (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := algebraMapEqEmbedding_4 hφ
  rw [he, aevalIdentity_178 hσ hT]
  exact evalLeAdd ((natDegree_map_le).trans hQ) (fun i ↦ (embeddingEqCoeff Q i).trans_le (h i)) j

theorem AddSubmonoidTotalDegreeCondition.coeffLeRangeLagrange {u : K} (hu : η.AddSubmonoidTotalDegreeCondition B u) (i : ℕ) :
    v ((η.aevalIdentityTrace u).coeff i) ≤ rangeLagrange B * η.transcendentalEqFinrank * η.univSup v B u := by
  rw [mul_assoc, ← embeddingEqCoeff]
  refine coeffLeRangeLagrange_2 ((natDegree_map_le).trans hu.natDegreeLeD_2) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := rangeEqEval η v.embedding (transcendentalInProof_12 j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.transcendentalEqFinrank, η.univSup v B u :=
        Finset.sum_le_sum fun a _ ↦ normLeUnivSup (embeddingSubsetPoints hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.transcendentalEqFinrank * η.univSup v B u := by simp

theorem AddSubmonoidTotalDegreeCondition.rangeMonomialLeRangeLagrange {D : ℕ} {u : K} (hu : η.AddSubmonoidTotalDegreeCondition D u) (hD : η.transcendentalEqFinrank * D ≤ B) (i j : ℕ) :
    v (((η.rangeMonomial u).coeff j).coeff i) ≤
      rangeLagrange B * 2 ^ η.transcendentalEqFinrank * max 1 (η.univSup v B u) ^ η.transcendentalEqFinrank := by
  rw [mul_assoc, ← embeddingEqCoeff]
  have hdegImpl : (((η.rangeMonomial u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.rangeMonomialLeMul j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine coeffLeRangeLagrange_2 hdegImpl (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := rangeEqEval η v.embedding (transcendentalInProof_12 k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.univSup v B u) := fun a ↦
    (normLeUnivSup (embeddingSubsetPoints hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (prodLeMultiset _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end Arithmetic.CurveReduction
