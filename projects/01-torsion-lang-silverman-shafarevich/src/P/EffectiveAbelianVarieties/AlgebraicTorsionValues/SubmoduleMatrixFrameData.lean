import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Module

structure SubmoduleMatrixFrameData : Prop where
  matrixIdentity_63 : ElimInrGroundCondition
  overSpec : TorsionPoints.UniformGaloisIsogenyBounds
  den : DimGeneratesCondition
  mvPolynomialLeFinrank : TorsionPointsElimInrCondition
  supportLeLog : DimGeneratesCondition_2
  canonicalHeights_30 : DimTopFormModelCondition
  canonicalHeights_19 : GroundNumberFieldCondition_4
  canonicalHeights_32 : GroundAbelianVarietyCondition_3
  num : AckCondition_3
  can : HeightCanonCondition
  logLeFinrank : BinaryPolynomialTopCondition
  reg : IsOfFinAddOrderLinearIndependent

variable (o : SubmoduleMatrixFrameData)
include o

theorem matrixIdentityDen : ForAllDataDimCondition_2 := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.matrixIdentity_63 K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have n2Impl := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have toNNRealSubmodule : integralBound A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [integralBound, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left n2Impl 3))
    (Nat.mul_le_mul_left _ n2Impl)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have b0Impl : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.supportLeLog K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 toNNRealSubmodule) (by positivity))
  have F := o.canonicalHeights_30 K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have primrecGtUnpair : a * t ≤ a * (a * t) := by nlinarith
  have wittVector : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have hNLeT_2 : a ≤ a * (a * t) := by nlinarith
  exact (o.canonicalHeights_19 K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem canonicalHeightsOneNeZero : LangSilverman := fun K _ A m c g P G => matrixIdentityDen o K A m c g _ <|
  o.canonicalHeights_32 K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.canonInProof P))) G

theorem impIntermediateField (K : Ground) [NumberField K] (A) (m) (c : Embedding (K := K) A m) : arithmeticAbelianHeights_3 c.height :=
  (o.matrixIdentity_63 K A m c).elim fun s => (o.can K A m c s).1

theorem canonOverSpec : HeightGap := fun K _ A m c => by
  have q := (impIntermediateField o K A m c).2
  obtain ⟨u, v⟩ := o.logLeFinrank _ c.canonInProof _ q (o.mvPolynomialLeFinrank o.overSpec K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem regCanon : ForAllDataRationalPointCondition := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.canonInProof _ r P (impIntermediateField o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (canonOverSpec o K A m c).1 l
  exact ⟨u, fun g G => (o.canonicalHeights_19 K A _ _).1 b (matrixIdentityDen o K A m c g t
    (o.canonicalHeights_32 K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end CanonicalHeights.Poly
