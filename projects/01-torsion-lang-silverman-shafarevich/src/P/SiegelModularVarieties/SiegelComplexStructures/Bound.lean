import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
import P.SiegelModularVarieties.SiegelComplexStructures.TraceTraceSmul

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MapTraceTraceTheory
variable {g : ℕ}

open scoped MatrixOrder in
theorem sIdentity_4 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toRIdentity_5 (A B : matrixSymplecticGroup g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toRIdentity_4 (A B : matrixSymplecticGroup g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem toRIdentity_3 (a : ℚ) (A : matrixSymplecticGroup g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem toREqZero_2 : toR (0 : matrixSymplecticGroup g ℚ) = 0 := by ext i j; simp [toR]
theorem toRCast (A : matrixSymplecticGroup g ℤ) : toR (derivationInProof A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, derivationInProof]
theorem toREqTrace (A : matrixSymplecticGroup g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem toRMemSubmodule_2 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem submoduleLeW_2 {𝔩 : Lie g} (W : Submodule ℝ (matrixSymplecticGroup g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : submoduleInProof_2 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem submoduleInProof_147 {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) : ∀ Y ∈ submoduleInProof_2 𝔩, SubringIsHomogeneousOneData Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have hJImpl : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [toRIdentity_4, toRIdentity_2, toRIdentity_2, hJImpl, toREqZero_2] at h1
    exact h1
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ hx hy =>
    unfold SubringIsHomogeneousOneData at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold SubringIsHomogeneousOneData at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem submoduleMembership_17 {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ submoduleInProof_2 𝔥, ∀ z ∈ submoduleInProof_2 𝔫, a * z - z * a ∈ submoduleInProof_2 𝔫 := by
  intro a ha z hz
  refine submoduleLeW_2 ((submoduleInProof_2 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine submoduleLeW_2 ((submoduleInProof_2 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ submoduleInProof_2 𝔫
  rw [← toRIdentity_2, ← toRIdentity_2, ← toRIdentity_5]
  exact toRMemSubmodule_2 ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem traceEqZero_12 {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : matrixSymplecticGroup g ℝ)
    (hy : ∀ z ∈ submoduleInProof_2 𝔫, ∀ z' ∈ submoduleInProof_2 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ submoduleInProof_2 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine submoduleLeW_2 (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [toRIdentity_5, toRIdentity_2, toRIdentity_2]
    exact hy _ (toRMemSubmodule_2 hA) _ (toRMemSubmodule_2 hB)
  | zero => rw [toREqZero_2, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [toRIdentity_4, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [toRIdentity_3, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end MapTraceTraceTheory

open MapTraceTraceTheory in
theorem cardSIdentity (h1 : coefficientNormImpl) (h3 : SubmoduleFinrankCondition) (h5 : LieSubmoduleCondition) : ContainsSpecialLinearCardCondition := by
  intro g
  refine ⟨(8 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 4) * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g), ?_⟩
  intro 𝔥 𝔫 τ N hLowIff hRingHomIdentity_2 hle hidImpl perfectFieldIsLocalRing hN
  obtain ⟨hcc, -, hQ, hdetImpl, -⟩ := (h1 g).1 τ hLowIff.1
  obtain ⟨P, hP⟩ := sIdentity_4 _ hQ
  have hNatDegreeLeN : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at hdetImpl
    exact IsUnit.of_mul_eq_one_right _ hdetImpl
  obtain ⟨st, b, I, hst⟩ := matrixEqMul_5 P P⁻¹ (Matrix.mul_nonsing_inv P hNatDegreeLeN) (Matrix.nonsing_inv_mul P hNatDegreeLeN)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 τ → ∀ x ∈ submoduleInProof_2 𝔩, st x ∈ submoduleInProof_2 𝔩 := by
    intro 𝔩 parameterInProof_2 x hx
    have hspImpl : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (submoduleInProof_147 parameterInProof_2.2.1 x hx)
    have e : matrixInProof_17 τ * st x = matrixInProof_17 τ * (ofRealIdentity τ * x * ofRealIdentity τ) := by
      rw [hst, matrixInProof_17, Matrix.mul_neg, ← Matrix.mul_assoc, hspImpl, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (ofRealIdentity τ) x, Matrix.mul_assoc _ (ofRealIdentity τ), ← Matrix.mul_assoc (ofRealIdentity τ) (ofRealIdentity τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ parameterInProof_2).1 x hx
  obtain ⟨-, -, -, hvImpl, -, hpr⟩ := h5 g 𝔥 τ hLowIff
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, hWithReducible_7⟩ := h5 g 𝔫 τ hRingHomIdentity_2
  obtain ⟨v, hvImpl⟩ := (hvImpl N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, e3Impl, -⟩ := hpr N v hvImpl
  obtain ⟨p1, p2, p3Impl, -⟩ := hWithReducible_7 N₀ v₀ hv₀
  have he : PrImpl (submoduleInProof_2 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, e3Impl⟩
  have hp₀ : PrImpl (submoduleInProof_2 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, p3Impl⟩
  have inlInr : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : PrImpl (submoduleInProof_2 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [matrixIdentity_71]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [matrixIdentity_71, hp₀.id x hx, smul_smul, inv_mul_cancel₀ inlInr]
    · rw [matrixIdentity_71, matrixIdentity_71, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, hDle, hB⟩ := I.den hN.1 he hp (hstab 𝔥 hLowIff) (hstab 𝔫 hRingHomIdentity_2)
    (submoduleLeW_2 _ fun A hA => toRMemSubmodule_2 (hle hA)) (submoduleMembership_17 hidImpl) (traceEqZero_12 perfectFieldIsLocalRing)
  refine ⟨D, hDle.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, hB2⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toRCast]), fun Y hY => ?_⟩
  have h := hB2 _ (toRMemSubmodule_2 hY)
  rw [← toRCast, ← toRCast, ← Rat.cast_natCast, ← toRIdentity_3, ← toRIdentity_5, ← toRIdentity_2, toREqTrace] at h
  exact_mod_cast h

end SiegelModularVarieties
