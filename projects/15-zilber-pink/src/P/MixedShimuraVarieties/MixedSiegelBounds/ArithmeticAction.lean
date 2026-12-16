import P.MixedShimuraVarieties.MixedSiegelBounds.WithReducibleToRows
import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ProjectiveVarietiesImpl
open Matrix Complex MvPolynomial Filter Topology
open SiegelModularVarieties OptimalSubvarieties SiegelModularVarieties.MumfordTateBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def MatrixCastCondition {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem MatrixCastCondition.add (h : MatrixCastCondition A) (h' : MatrixCastCondition B) : MatrixCastCondition (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem MatrixCastCondition.smul (h : MatrixCastCondition A) (k : ℤ) : MatrixCastCondition ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem MatrixCastCondition.mul [Fintype n] {C : Matrix n o ℝ} (h : MatrixCastCondition A) (h' : MatrixCastCondition C) : MatrixCastCondition (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem MatrixCastCondition.algebraicIndependentEqZero (h : MatrixCastCondition A) : MatrixCastCondition Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem MatrixCastCondition.mprInProof {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    MatrixCastCondition (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem MatrixCastCondition.bkImpl {a b : subringInProof_9 g r ℝ} (h : MatrixCastCondition a) (h' : MatrixCastCondition b) : MatrixCastCondition (bkImpl a b) := by
  have j : MatrixCastCondition (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [OptimalSubvarieties.bkImpl, sub_eq_add_neg] using ((h'.algebraicIndependentEqZero.mul j).mul h).add (((h.algebraicIndependentEqZero.mul j).mul h').smul (-1))
end

def SubIffTraceCondition (q Y : ℕ) (T : Pt (g + r)) : Prop := T ∈ detEqUniv g r ∧ (∃ t : matrixSymplecticGroup g ℤ, SubringIsHomogeneousOneData t ∧ MumfordTateBounds.IntermediateFieldMatrixSubmoduleData ⊤ t (rankLeMinpoly T) ∧
  |(t * t).trace| ≤ Y) ∧ MatrixCastCondition ((q : ℝ) • morGt T) ∧ ∃ s, ssImpl T = matrixInProof_12 s ∧ MatrixCastCondition ((q : ℝ) • s)

theorem powIdentity_83 {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem intermediateFieldIdentity_9 (τ : Pt g) : OptimalSubvarieties.intermediateFieldInProof_9 τ = MumfordTateBounds.intermediateFieldInProof_9 τ := funext fun y => by unfold OptimalSubvarieties.intermediateFieldInProof_9 MumfordTateBounds.intermediateFieldInProof_9; rfl

variable (f : MumfordTateBounds.Frame)
include f

theorem SubIffTraceCondition.arithmeticActionImpl (l2Impl : CharZeroSymplecticGroupCondition) (expLeNorm : MorGtIsSymmCondition) {q Y : ℕ} {T : Pt (g + r)} (h : SubIffTraceCondition q Y T) {γ : submoduleAddSubmonoid (g + r)} (i : baseVarInProof γ) :
    SubIffTraceCondition (2 * q) Y (arithmeticActionImpl γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, t3Impl⟩, hvImpl, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (l2Impl g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, a4Impl⟩ := mulMembershipEqToR f expLeNorm (isSymmInProof_11 l2Impl i e) e hT
  have subringInProof_19 : MatrixCastCondition (matrixInProof_4 (b.map Int.cast)) := ⟨b, by ext; simp [matrixInProof_4]⟩
  have toSubmoduleInProof := (show MatrixCastCondition (matrixInProof_33 γ₀.1) from ⟨_, rfl⟩).mul hvImpl
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, matrixIff_18.1 (by rw [mulIdentity_21, mulIdentity_21]; exact conjIdentity_2 γ₀ (matrixIff_18.2 t1)),
    a2 ▸ arithmeticActionInProof_6 f.hL2 (γ := γ₀) (lieInProof_138 := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (matrixInProof_4 ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (matrixInProof_33 γ₀.1 * morGt T)),
    a4Impl.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, mulInvRoot, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, mulInvRoot, one_mul]
  · convert (toSubmoduleInProof.add (subringInProof_19.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show MatrixCastCondition _ from ⟨c, rfl⟩).smul q).add (subringInProof_19.bkImpl toSubmoduleInProof)) using 1
    generalize matrixInProof_4 (b.map Int.cast) = y
    ext
    simp [matrixInProof_4, bkImpl]
    ring

theorem SubIffTraceCondition.finiteDimensionalNeIsIntegral (b1Impl : B1Impl) {M q R : ℕ} (G : SiegelOptimalBounds.ValuationCondition g (M * q) R) (H : SiegelOptimalBounds.SubalgebraSubIffCondition_2 g (M * q) R) {T : Pt (g + r)}
    (h : SubIffTraceCondition q R T) : ∃ (k : MumfordTateBounds.snocLast) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ SiegelOptimalBounds.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * OptimalSubvarieties.co M T i ∈ k ∧ IsIntegral ℤ (s * OptimalSubvarieties.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * OptimalSubvarieties.co M T i)‖ ≤ Real.exp (SiegelOptimalBounds.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, t3Impl⟩, ⟨v, hvImpl⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, i1Impl, i2Impl, -, s, s0, hs⟩ := subalgebraBound_20 f G H hT.2 t1 t2 t3Impl
  refine ⟨k, s, ⟨i1Impl.2.1, i2Impl⟩, s0, fun i => ?_⟩
  have hM := G.maxIdentity.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := MumfordTateBounds.cardMembership.coefficientNormInProof_12 f.hL1Impl f.frameInProof_26 (MumfordTateBounds.cardMembership.hD1 f.hL1Impl)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, OptimalSubvarieties.inlIdentity i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [OptimalSubvarieties.inlIdentity]⟩
  obtain ⟨c, ζ, z1Impl, z2Impl⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (morGt T *ᵥ fun j => (OptimalSubvarieties.inlIdentity i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * morGt T a j := fun j => congrFun (congrFun hvImpl a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : OptimalSubvarieties.intermediateFieldInProof_9 (rankLeMinpoly T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * spanBound (M * q) (rankLeMinpoly T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans z2Impl)
    rw [intermediateFieldIdentity_9]
    refine congrArg (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, x2Impl⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ OptimalSubvarieties.co M T i = ξ * spanBound (M * q) (rankLeMinpoly T) c := by
    rw [(((b1Impl g r).1 T hT).2.2.2 M i).1, e1, ringHomBound, OptimalSubvarieties.valuationStrictBound_2, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, z1Impl, powIdentity_83 (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      powIdentity_83 (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * ssImpl T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have e3Impl : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (OptimalSubvarieties.inlIdentity i.1 j : ℂ)) ⬝ᵥ ssImpl T *ᵥ fun j => (OptimalSubvarieties.inlIdentity i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, e3Impl]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have M1Impl : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have q1Impl : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [x2Impl, mul_left_comm]
  refine ⟨mul_mem (MumfordTateBounds.aMemAlgebraicClosure hM i1Impl.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem isSymmEqMatrix (l : submoduleFrame) {𝔩 lieInProof_138 : Lie (g + r)} {b : subringInProof_9 g r ℚ} {c : subalgebraInProof_3 r ℚ} (hc : c.IsSymm) (cjImpl : numberFieldHeight (mulMembership 1 b c) lieInProof_138 𝔩)
    (w : submatrixIdentity_2 g r ∈ lieInProof_138) {T₀} (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T₀) : (∀ S ∈ subInProof_7 lieInProof_138, S.IsSymm) ∧ (∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (SiegelModularVarieties.IntegralIdentityLogCondition (valuationBound_7 lieInProof_138) τ ∧ v ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 lieInProof_138) ∧ s ∈ submoduleMatrix_6 ℂ (subInProof_7 lieInProof_138)) ∧
      T = mvPolynomialEqAeval τ (v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v))) ∧ ∀ τ v s, s.IsSymm →
      SiegelModularVarieties.IntegralIdentityLogCondition (valuationBound_7 lieInProof_138) τ ∧ v ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 lieInProof_138) ∧ s ∈ submoduleMatrix_6 ℂ (subInProof_7 lieInProof_138) →
      OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 (mvPolynomialEqAeval τ (v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v))) := by
  have natDegreeEqEval : mapMatrixIdentity_2 (mulMembership 1 b c) := (((l.extInProof_10 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det natDegreeEqEval.1
  have e : ∀ τ ∈ pNeEval g, ∀ v s, s.IsSymm → castToBlocks (mulMembership 1 b c) (mvPolynomialEqAeval τ v s) =
      mvPolynomialEqAeval τ (v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v)) := fun τ h v s hs => by
    rw [((l.extInProof_8 g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : matrixSymplecticGroup g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize mulMembership 1 b c = α at *
  have pq' := (l.extInProof_20 g r α natDegreeEqEval).1
  have k := fun T (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T) => (((l.extInProof_20 g r _ pq').2.2.2 𝔩 lieInProof_138 fun A => by
    rw [cjImpl, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨triImpl, -, eq, -⟩ := (l.extInProof_23 g r _ h.1).2.2.1 lieInProof_138 (k _ h).2.1 (lieInProof_138.le_normalizer w)
  have k2Impl := fun T (h : T ∈ detEqUniv g r) => ((l.extInProof_23 g r T h).2.1 _ _ _ triImpl).1
  simp only [← eq w] at k2Impl
  refine ⟨triImpl.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.extInProof_8 g r).1 _ m
    refine ⟨_, _, _, a2, (k2Impl _ m).1 (k T hT), ?_⟩
    rw [← e (rankLeMinpoly (castToBlocks α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.extInProof_9 g r T hT.1).2.2.2 _ pq').2.2 α natDegreeEqEval, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.extInProof_8 g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.extInProof_20 g r α natDegreeEqEval).2.2.2 _ _ cjImpl).2.2 _ m).2.1 ((k2Impl _ m).2 (by rwa [a1, a2, a3]))

end MixedSiegelBounds.ProjectiveVarietiesImpl
