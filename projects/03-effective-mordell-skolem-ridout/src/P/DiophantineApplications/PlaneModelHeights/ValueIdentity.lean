module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.Constants

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace EvalEvalAlgebraMapSelfTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

section MatrixSpanCondition
variable {L F : Type} [Field L] [Field F] (z : PointImpl L F)

lemma pointEq_2 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

lemma mulIdentity_805 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [pointEq_2 z (mul_mem ha hb), pointEq_2 z ha, pointEq_2 z hb, ← map_mul]
  rfl

lemma addIdentity_750 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [pointEq_2 z (add_mem ha hb), pointEq_2 z ha, pointEq_2 z hb, ← map_add]
  rfl

lemma subIdentity_158 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [pointEq_2 z (sub_mem ha hb), pointEq_2 z ha, pointEq_2 z hb, ← map_sub]
  rfl

lemma valueEqZero_1162 : z.val 0 = 0 := by
  rw [pointEq_2 z (zero_mem z.A)]
  exact map_zero z.φ

lemma oneIdentity_222 : z.val 1 = 1 := by
  rw [pointEq_2 z (one_mem z.A)]
  exact map_one z.φ

lemma sumIdentity_394 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_1162, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_750 z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma aNeZero_5 {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, valueEqZero_1162])

lemma mulIdentityMulInvCancelEq {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← mulIdentity_805 z ha hi, mul_inv_cancel₀ (aNeZero_5 z h0), oneIdentity_222]
  exact eq_inv_of_mul_eq_one_right h1
lemma powIdentity_339 {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [oneIdentity_222]
  | succ n ih => rw [pow_succ, mulIdentity_805 z (pow_mem ha n) ha, ih, pow_succ]
end MatrixSpanCondition

section BinaryPolynomialAevalCondition
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : pointsImpl F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = valueImpl O f)
include hφ

lemma valueIdentity_9 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    valueImpl O (a * b) = valueImpl O a * valueImpl O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma valueIdentity_65 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    valueImpl O (a + b) = valueImpl O a + valueImpl O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma valueIdentity_35 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    valueImpl O (a - b) = valueImpl O a - valueImpl O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma valueEqZero_550 : valueImpl O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma valueEqOne_4 : valueImpl O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma valueIdentity_23 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valueImpl O (∑ i ∈ s, f i) = ∑ i ∈ s, valueImpl O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_550 hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, valueIdentity_65 hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma aNeZero_6 {a : K} (h : valueImpl O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, valueEqZero_550 hφ])

lemma valueIdentity_8 {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : valueImpl O a ≠ 0) :
    valueImpl O a⁻¹ = (valueImpl O a)⁻¹ := by
  have h1 : valueImpl O a * valueImpl O a⁻¹ = 1 := by
    rw [← valueIdentity_9 hφ ha hi, mul_inv_cancel₀ (aNeZero_6 hφ h0), valueEqOne_4 hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma evalEvalEqZero_2 (hc : ∀ c : F, valueImpl O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (valueImpl O a) (valueImpl O b) = 0 := by
  let ι : F →+* O.1 :=
    { toFun := fun c => ⟨algebraMap F K c, O.2.1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c d => Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c d) }
  let h₁ : F[X] →+* O.1 := eval₂RingHom ι ⟨a, ha⟩
  have hK : O.1.subtype.comp h₁ = (aeval a : F[X] →ₐ[F] K).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp [h₁, ι]
    · simp [h₁]
  have hF : φ.comp h₁ = (aeval (valueImpl O a) : F[X] →ₐ[F] F).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hφ]
      exact hc c
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      exact hφ _
  have h0 : G.eval₂ h₁ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G h₁ O.1.subtype ⟨b, hb⟩
    rw [hK] at this
    simpa using this.trans h
  have := hom_eval₂ G h₁ φ ⟨b, hb⟩
  rw [h0, map_zero, hF, hφ] at this
  rw [InjectiveConstrOfLinearIndependentTheory.evalEvalEqEval]
  exact this.symm
lemma valueIdentity_34 {a : K} (ha : a ∈ O.1) (n : ℕ) : valueImpl O (a ^ n) = valueImpl O a ^ n := by
  induction n with
  | zero => simp [valueEqOne_4 hφ]
  | succ n ih => rw [pow_succ, valueIdentity_9 hφ (pow_mem ha n) ha, ih, pow_succ]
end BinaryPolynomialAevalCondition

end EvalEvalAlgebraMapSelfTheory
end Corollaries.Curves
