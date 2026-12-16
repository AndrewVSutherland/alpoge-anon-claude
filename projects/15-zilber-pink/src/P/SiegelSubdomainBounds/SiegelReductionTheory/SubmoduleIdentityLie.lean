import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
set_option autoImplicit false

namespace SiegelModularVarieties
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma toRIdentity_5 (A B : matrixSymplecticGroup g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma toRIdentity_4 (A B : matrixSymplecticGroup g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma toRIdentity_12 (A : matrixSymplecticGroup g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma toRIdentity_7 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma toREqSingle (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma mEqZero_10 (M : matrixSymplecticGroup g ℝ) (h : ∀ C : matrixSymplecticGroup g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [toREqSingle, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma mEqZero_5 (M : matrixSymplecticGroup g ℚ) (h : ∀ C : matrixSymplecticGroup g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma traceIdentity_68 {R : Type} [CommRing R] (A B X : matrixSymplecticGroup g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma traceIdentity_96 {R : Type} [CommRing R] (A B : matrixSymplecticGroup g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma submoduleIffToR_2 (𝔩 : Lie g) (T : Set (matrixSymplecticGroup g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : matrixSymplecticGroup g ℝ) :
    Y ∈ submoduleInProof_2 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have hsetImpl : (𝔩 : Set (matrixSymplecticGroup g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ submoduleInProof_81 (𝔩 : Set (matrixSymplecticGroup g ℚ)) ↔ _
  rw [hsetImpl]
  exact (analyticAtValuationSubring g).2.1 T Y

private lemma traceIff_2 (𝔩 : Lie g) :
    ∃ T : Set (matrixSymplecticGroup g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((analyticAtValuationSubring g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma submoduleIdentity_208 (𝒮 : Set (Lie g)) : submoduleInProof_2 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, submoduleInProof_2 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => traceIff_2 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, hLowIff, hB⟩ => h 𝔥 hLowIff B hB, fun h 𝔥 hLowIff B hB => h B ⟨𝔥, hLowIff, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, submoduleIffToR_2 _ _ h, submoduleIffToR_2 _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 hLowIff B hB => h B ⟨𝔥, hLowIff, hB⟩, fun h B ⟨𝔥, hLowIff, hB⟩ => h 𝔥 hLowIff B hB⟩

private def lieInProof_85 (g : ℕ) : Lie g where
  carrier := {A | SubringIsHomogeneousOneData A}
  zero_mem' := by simp [SubringIsHomogeneousOneData]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, SubringIsHomogeneousOneData] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, SubringIsHomogeneousOneData] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, SubringIsHomogeneousOneData, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma lieIff_7 (A : matrixSymplecticGroup g ℚ) : A ∈ lieInProof_85 g ↔ SubringIsHomogeneousOneData A := Iff.rfl

private lemma lieIffRange (A : matrixSymplecticGroup g ℚ) : A ∈ lieInProof_85 g ↔
    ∀ C ∈ Set.range fun B : matrixSymplecticGroup g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [lieIff_7, SubringIsHomogeneousOneData, Set.forall_mem_range]
  simp only [traceIdentity_96]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], mEqZero_5 _⟩

private lemma submoduleIff_74 (Y : matrixSymplecticGroup g ℝ) : Y ∈ submoduleInProof_2 (lieInProof_85 g) ↔ SubringIsHomogeneousOneData Y := by
  rw [submoduleIffToR_2 _ _ lieIffRange, Set.forall_mem_range, SubringIsHomogeneousOneData]
  simp only [toRIdentity_4, toRIdentity_2, toRIdentity_12, toRIdentity_7, traceIdentity_96]
  exact ⟨mEqZero_10 _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma submoduleIffToR_4 (𝔩 : Lie g) (Y : matrixSymplecticGroup g ℝ) :
    Y ∈ submoduleInProof_2 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ submoduleInProof_2 𝔩 := by
  obtain ⟨T, hT⟩ := traceIff_2 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [traceIdentity_68]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← traceIdentity_68]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [submoduleIffToR_2 _ _ hN]
  simp only [submoduleIffToR_2 _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← traceIdentity_68, ← toRIdentity_2, ← toRIdentity_2, ← toRIdentity_5]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [toRIdentity_5, toRIdentity_2, toRIdentity_2, traceIdentity_68]
    exact h A hA B hB

private lemma submoduleIffToR_3 (T : Set (matrixSymplecticGroup g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ submoduleInProof_2 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
  let 𝔷 : Lie g :=
    { carrier := {A | ∀ B ∈ T, A * B = B * A}
      zero_mem' := by simp
      add_mem' := by
        intro A A' hA hA' B hB
        rw [Matrix.add_mul, Matrix.mul_add, hA B hB, hA' B hB]
      smul_mem' := by
        intro c A hA B hB
        rw [Matrix.smul_mul, Matrix.mul_smul, hA B hB]
      lie_mem' := by
        intro A A' hA hA' B hB
        simp only [Ring.lie_def]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA' B hB, ← Matrix.mul_assoc, hA B hB,
          Matrix.mul_assoc A' A B, hA B hB, ← Matrix.mul_assoc, hA' B hB, Matrix.mul_assoc,
          Matrix.mul_assoc] }
  have hmem : ∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A := fun A => Iff.rfl
  have htrImpl : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : matrixSymplecticGroup g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [traceIdentity_68, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact mEqZero_5 _ fun C => by
        rw [← traceIdentity_68]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [submoduleIffToR_2 _ _ htrImpl]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact mEqZero_10 _ fun C => by
      rw [← traceIdentity_68, ← toRIdentity_2, ← toRIdentity_2, ← toRIdentity_5]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [toRIdentity_5, toRIdentity_2, toRIdentity_2, traceIdentity_68, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem submoduleIdentityLie : ModelSequenceOfBlowupsCondition := by
  intro g
  refine ⟨submoduleIdentity_208, ⟨lieInProof_85 g, lieIff_7, submoduleIff_74⟩,
    submoduleIffToR_4, submoduleIffToR_3, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | ofRealIdentity τ ∈ submoduleInProof_2 𝔥}, ofRealIdentity τ ∈ submoduleInProof_2 𝔥 := fun 𝔥 h => h
  have hmt : ofRealIdentity τ ∈ submoduleInProof_2 (subDep τ) := by
    show ofRealIdentity τ ∈ submoduleInProof_2 (sInf {𝔥 : Lie g | ofRealIdentity τ ∈ submoduleInProof_2 𝔥})
    rw [submoduleIdentity_208]
    simpa only [Submodule.mem_iInf] using hcx
  have hspImpl : ofRealIdentity τ ∈ submoduleInProof_2 (lieInProof_85 g) :=
    (submoduleIff_74 _).2 ((coefficientNormInProof_2 g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (lieIff_7 A).1
    ((sInf_le (show lieInProof_85 g ∈ {𝔥 : Lie g | ofRealIdentity τ ∈ submoduleInProof_2 𝔥} from hspImpl) : subDep τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end SiegelModularVarieties
