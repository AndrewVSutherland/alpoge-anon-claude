import P.PadicFrobeniusMethod.FrobeniusEigenvalues.ProperSpaceLagrange
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LowerTriple
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.dualNumber
open Matrix Set PureShimura.ChevalleyGroups.Jm
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : submoduleInProof_29 n K} {g g' : FlipCondition n K} {x y : MatrixMvPolynomialCondition n K} {d : Fin n → ℤ} {S S' S'' : Set ℤ}
variable (A) in
structure submoduleInProof_19 : Prop where
  alt : ∀ x y, A x *ᵥ y = -(A y *ᵥ x)
  colIdentity : ∀ x y, A (A x *ᵥ y) = A x * A y - A y * A x
  nd : ∀ y, (∀ x, (A x * A y).trace = 0) → y = 0
variable (A) in
def MvPolynomialIsHomogeneousCondition (g : FlipCondition n K) : Prop := ∀ x, g * A x = A (g *ᵥ x) * g
variable (A) in
def subalgebraInProof_8 : FlipCondition n K := of fun a b => (A (Pi.single a 1) * A (Pi.single b 1)).trace
theorem singleIdentity_29 (y : MatrixMvPolynomialCondition n K) : A y = ∑ i, y i • A (Pi.single i 1) := (congrArg A (pi_eq_sum_univ' y)).trans (by simp only [map_sum, map_smul])
theorem subalgebraEqSingle (y : MatrixMvPolynomialCondition n K) (a) : (subalgebraInProof_8 A *ᵥ y) a = (A (Pi.single a 1) * A y).trace := by
  rw [singleIdentity_29 y, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (y _)]; rfl
theorem filterIff_6 (x y : MatrixMvPolynomialCondition n K) : x ⬝ᵥ subalgebraInProof_8 A *ᵥ y = (A x * A y).trace := by
  rw [singleIdentity_29 x, Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← subalgebraEqSingle]; rfl
theorem MvPolynomialIsHomogeneousCondition.colIdentity (h : MvPolynomialIsHomogeneousCondition A g) (x y) : g *ᵥ A x *ᵥ y = A (g *ᵥ x) *ᵥ g *ᵥ y := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem MvPolynomialIsHomogeneousCondition.mul (h : MvPolynomialIsHomogeneousCondition A g) (h' : MvPolynomialIsHomogeneousCondition A g') : MvPolynomialIsHomogeneousCondition A (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem MvPolynomialIsHomogeneousCondition.fderivIdentity (h : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) : MvPolynomialIsHomogeneousCondition A g' := fun x => by
  have := h (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc (A x), ← this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem MvPolynomialIsHomogeneousCondition.algebraicIndependentEqZero (h : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) (x y) : (A x * A (g *ᵥ y)).trace = (A y * A (g' *ᵥ x)).trace := by
  rw [← mul_one (A (g *ᵥ y)), ← e, ← mul_assoc _ g, ← h, ← mul_assoc, trace_mul_comm, ← mul_assoc, h.fderivIdentity e, mul_assoc, ← mul_assoc g',
    mul_eq_one_comm.1 e, one_mul, trace_mul_comm]
theorem MvPolynomialIsHomogeneousCondition.aevalEqZero_2 (h : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) {k : ℕ} (z : A x ^ k = 0) : A (g *ᵥ x) ^ k = 0 := by
  rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (h x) k).eq, z, mul_zero, zero_mul]
theorem MvPolynomialIsHomogeneousCondition.cexp (h : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) (z : IsNilpotent (A x)) : g * exp (A x) = exp (A (g *ᵥ x)) * g := by
  obtain ⟨k, z⟩ := z
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (h.aevalEqZero_2 e z), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (h x) i).eq]
theorem aevalInProof_4 (h : ∀ i b, g *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (g *ᵥ Pi.single i 1) *ᵥ g *ᵥ Pi.single b 1) : MvPolynomialIsHomogeneousCondition A g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, map_sum, Finset.sum_mul]
  rw [singleIdentity_29, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.ext_of_mulVec_single (M := g * A (Pi.single i 1))
      (N := A (g *ᵥ Pi.single i 1) * g) fun b => by rw [← mulVec_mulVec, h, mulVec_mulVec]]
section
variable (l : submoduleInProof_19 A)
include l
theorem submoduleInProof_19.mvPolynomialIdentity : IsUnit (subalgebraInProof_8 A).det := isUnit_iff_ne_zero.2 fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  exact a (l.nd v fun x => by rw [← filterIff_6, b, dotProduct_zero])
theorem submoduleInProof_19.rep (φ : MatrixMvPolynomialCondition n K →ₗ[K] K) : ∃ y, ∀ x, (A x * A y).trace = φ x := ⟨(subalgebraInProof_8 A)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [← filterIff_6, mulVec_mulVec, mul_nonsing_inv _ l.mvPolynomialIdentity, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem submoduleInProof_19.inj (h : A y = 0) : y = 0 := l.nd y fun x => by rw [h, mul_zero, trace_zero]
theorem submoduleInProof_19.fderivIdentity (x y z) : (A (A x *ᵥ y) * A z).trace = -(A y * A (A x *ᵥ z)).trace := by
  rw [l.colIdentity, l.colIdentity, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (A y) (A z)]
theorem submoduleInProof_19.valuationBound_6 {δ : FlipCondition n K} (h : ∀ x, A (δ *ᵥ x) = δ * A x - A x * δ) : ∃ y, δ = A y := by
  obtain ⟨y, e⟩ := l.rep (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ A)
  refine ⟨y, Matrix.ext_of_mulVec_single fun b => sub_eq_zero.1 (l.nd _ fun a => ?_)⟩
  have : _ = (A (A (Pi.single b 1) *ᵥ a) * δ).trace := e (A (Pi.single b 1) *ᵥ a)
  rw [l.colIdentity] at this
  rw [map_sub, h, l.colIdentity]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (A a) _ (A (Pi.single b 1))] at this ⊢
  exact sub_eq_zero.2 this.symm
theorem submoduleInProof_19.sNeMass (h : IsNilpotent (A x)) : ∃ z, A x *ᵥ A x *ᵥ z = x := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (A x * A x).mulVecLin) (x := x)
    (fun ⟨z, e⟩ => f ⟨z, (mulVec_mulVec _ _ _).trans e⟩) inferInstance
  obtain ⟨y, hy⟩ := l.rep φ
  have z : A x *ᵥ A x *ᵥ y = 0 := l.nd _ fun v => by
    have : φ ((A x * A x) *ᵥ v) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, l.fderivIdentity, l.fderivIdentity, neg_neg] at this
  refine p ?_
  rw [← hy, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (isNilpotentInProof_9 K (Y := A (A x *ᵥ y)) h (by rw [l.colIdentity, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← l.colIdentity, z, map_zero])))).eq_zero
theorem submoduleInProof_19.hexpImpl (h : IsNilpotent (A x)) : MvPolynomialIsHomogeneousCondition A (exp (A x)) := fun y => by
  have n1 := (commuteMatrix _ _).isNilpotent_add (fromBlocksInProof_2.aevalEqZero_2 h) (mulOneEnd.aevalEqZero_2 h)
  have c1 := (commuteMatrix_4 (A x) (A x)).add_right (commuteMatrix_2 (A x) (A x))
  have n2Impl := c1.isNilpotent_sub (germInProof.aevalEqZero_2 h) n1
  obtain ⟨c, e, f⟩ := cardGtSum n2Impl
  have z : (matrixInProof_89 (A x) - (endInProof_4 (A x) + matrixInProof_60 (A x))) A = 0 := LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11, l.colIdentity, sub_add_cancel, sub_self, LinearMap.zero_apply]
  have := IsNilpotent.exp_add_of_commute (c1.sub_left rfl).symm n1 n2Impl
  rw [add_sub_cancel, e, mul_assoc, (f _ rfl).eq, IsNilpotent.exp_add_of_commute (commuteMatrix _ _) (fromBlocksInProof_2.aevalEqZero_2 h) (mulOneEnd.aevalEqZero_2 h), ← germInProof.exp h, ← fromBlocksInProof_2.exp h,
    ← mulOneEnd.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this A) y
  simpa only [Module.End.mul_apply, LinearMap.add_apply, z, map_zero, add_zero, Module.End.one_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11] using this
theorem submoduleInProof_19.valuationBound_8 (h : MvPolynomialIsHomogeneousCondition A g) (u : IsNilpotent (g - 1)) : ∃ z, IsNilpotent (A z) ∧ g = exp (A z) := by
  obtain ⟨k, u⟩ := u
  obtain ⟨N, n1, n2Impl, -⟩ := isNilpotentExp k (g - 1) (by rw [pow_succ, u, zero_mul])
  rw [add_sub_cancel] at n2Impl
  have := (evalEqUniv_2 (germInProof (n := n) (K := K)) fromBlocksInProof_2 mulOneEnd commuteMatrix_4 commuteMatrix_2 commuteMatrix (one_mul 1) (one_mul 1) (.one_left N) n1
    (Polynomial.irreducible_X_sub_C (1 : K)).squarefree (by simp) (β := A) (LinearMap.ext fun x => by
      rw [one_mul, n2Impl, Module.End.mul_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11]; exact h x)).2
  obtain ⟨z, rfl⟩ := l.valuationBound_6 (δ := N) fun x => eq_sub_of_add_eq (by
    have := (LinearMap.congr_fun this x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11] at this)
  exact ⟨z, n1, n2Impl.symm⟩
end
variable (K) in
def totalDegreeEqElim (d : Fin n → ℤ) : FlipCondition n K := diagonal fun a => (d a : K)
theorem singleDiagonalEq : totalDegreeEqElim K (-d) = -totalDegreeEqElim K d := by simp [totalDegreeEqElim]
variable (A) in
def KillKillData (d : Fin n → ℤ) : Prop := ∀ i a b, A (Pi.single i 1) a b ≠ 0 → d a = d i + d b
theorem diagonalEqSingle (v : Fin n → K) (i) : diagonal v *ᵥ Pi.single i 1 = v i • (Pi.single i 1 : MatrixMvPolynomialCondition n K) := by
  ext a; by_cases e : a = i <;> simp [e]
theorem existsNeZeroInjective (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem submoduleInProof_19.comapInProof (l : submoduleInProof_19 A) (h : A x = totalDegreeEqElim K d) : KillKillData A d := fun i a b z => by
  have := l.colIdentity x (Pi.single i 1)
  rw [h, totalDegreeEqElim, diagonalEqSingle, map_smul] at this
  have := existsNeZeroInjective this a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  exact Int.cast_injective (α := K) (mul_right_cancel₀ z (by push_cast; linear_combination -this))
variable (K d S) in
def submoduleInProof_32 : Submodule K (MatrixMvPolynomialCondition n K) where
  carrier := {y | ∀ a, d a ∉ S → y a = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (K d S) in
def subringInProof_5 : Submodule K (FlipCondition n K) where
  carrier := {g | ∀ a b, d a - d b ∉ S → g a b = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem valuationLtOne_49 (h : g ∈ subringInProof_5 K d S) (h' : y ∈ submoduleInProof_32 K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g *ᵥ y ∈ submoduleInProof_32 K d S'' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases c : d b ∈ S'
    · rw [h a b fun z => f (sub_add_cancel (d a) _ ▸ k _ z _ c), zero_mul]
    · rw [h' b c, mul_zero]
theorem mulMemNonunits (h : g ∈ subringInProof_5 K d S) (h' : g' ∈ subringInProof_5 K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g * g' ∈ subringInProof_5 K d S'' := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases c : d s - d b ∈ S'
    · rw [h a s fun z => f (sub_add_sub_cancel (d a) _ _ ▸ k _ z _ c), zero_mul]
    · rw [h' s b c, mul_zero])
theorem subringMembership_62 (r : KillKillData A d) (h : y ∈ submoduleInProof_32 K d S) : A y ∈ subringInProof_5 K d S := singleIdentity_29 (A := A) y ▸ sum_mem fun i _ => by
  by_cases c : d i ∈ S
  · exact Submodule.smul_mem _ _ fun a b f => by_contra fun z => f (by rwa [r i a b z, add_sub_cancel_right])
  · rw [h i c, zero_smul]; exact zero_mem _
theorem singleMemSubmodule_9 {b} (h : d b ∈ S) : (Pi.single b 1 : MatrixMvPolynomialCondition n K) ∈ submoduleInProof_32 K d S := fun _ f => Pi.single_eq_of_ne (fun z => f (by rwa [z])) _
theorem isNilpotentInProof_13 (h : g ∈ subringInProof_5 K d (Iio 0)) : IsNilpotent g := by
  have : ∀ k : ℕ, g ^ (k + 1) ∈ subringInProof_5 K d (Iio (-k)) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact mulMemNonunits ih h fun s a t b => by simp only [mem_Iio] at *; omega
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => (d p.2 - d p.1).toNat
  exact ⟨B + 1, Matrix.ext fun a b => this B a b (by have := hB (a, b); simp only [mem_Iio] at *; omega)⟩
theorem isNilpotentSingle (r : KillKillData A d) {j} (h : d j ≠ 0) : IsNilpotent (A (Pi.single j 1)) := h.lt_or_gt.elim (fun c => isNilpotentInProof_13 (subringMembership_62 r (singleMemSubmodule_9 c))) fun c =>
  isNilpotentInProof_13 (d := -d) (subringMembership_62 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) (singleMemSubmodule_9 (neg_neg_of_pos c)))
theorem valueEqZero_874 (h : g - 1 ∈ subringInProof_5 K d (Iio 0)) (a b) (e : d b < d a) : g a b = 0 := by
  have := h a b (by simp only [mem_Iio]; omega)
  rwa [Matrix.sub_apply, one_apply_ne fun z => by simp [z] at e, sub_zero] at this
theorem lamInProof_35 (h : ∀ a b, d a < d b → g a b = 0) (e : g * g' = 1) (a b) (f : d a < d b) : g' a b = 0 := by
  haveI := invertibleOfRightInverse _ _ e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular (b := -d) (fun a b c => h a b (neg_lt_neg_iff.1 c)) (neg_lt_neg f)
theorem mulMemOfReal (r : KillKillData A d) (h : MvPolynomialIsHomogeneousCondition A g) (p : ∀ c, pderivEqTotalDegree (adjoinEqTop K fun a => c ≤ d a) g ≠ 0) :
    ∃ Y u', MvPolynomialIsHomogeneousCondition A (g * Y) ∧ g * Y - 1 ∈ subringInProof_5 K d (Iio 0) ∧ g * Y * u' = 1 ∧ ∀ a b, d a < d b → Y a b = 0 := by
  have lieLeNorm : ∀ c (y : MatrixMvPolynomialCondition n K) a, ((adjoinEqTop K fun a => c ≤ d a) *ᵥ y) a = if c ≤ d a then y a else 0 := fun c y a => by
    simp [adjoinEqTop, mulVec_diagonal]
  have inj : ∀ c, ∀ y ∈ submoduleInProof_32 K d (Ici c), g *ᵥ y ∈ submoduleInProof_32 K d (Iio c) → y = 0 := fun c y a b => eq_zero_of_mulVec_eq_zero (p c) (by
    have : (adjoinEqTop K fun a => c ≤ d a) *ᵥ y = y := funext fun s => by rw [lieLeNorm]; split_ifs with f; exacts [rfl, (a s f).symm]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, one_mulVec, sub_self, add_zero]
    funext s; rw [lieLeNorm]; split_ifs with f; exacts [b s f.not_gt, rfl])
  have surjectiveMulVec : ∀ b, ∃ y ∈ submoduleInProof_32 K d (Ici (d b)), g *ᵥ y - Pi.single b 1 ∈ submoduleInProof_32 K d (Iio (d b)) := fun b => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (p (d b)).isUnit) (Pi.single b 1)
    refine ⟨(adjoinEqTop K fun a => d b ≤ d a) *ᵥ y, fun a f => (lieLeNorm _ _ _).trans (if_neg f), fun a f => ?_⟩
    rw [← e, add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, lieLeNorm, lieLeNorm,
      if_pos (not_lt.1 f), if_pos (not_lt.1 f), sub_self, add_zero, sub_self]
  choose y y1Impl y2 using surjectiveMulVec
  have c : ∀ b, (g * (of y)ᵀ) *ᵥ Pi.single b 1 = g *ᵥ y b := fun b => by rw [← mulVec_mulVec, mulVec_single_one]; rfl
  have s0 : (of y)ᵀ ∈ subringInProof_5 K d (Ici 0) := fun a b f => y1Impl b a fun z => f (mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 z)))
  have s1 : g * (of y)ᵀ - 1 ∈ subringInProof_5 K d (Iio 0) := fun a b f => by
    have := y2 b a fun z => f (mem_Iio.2 (sub_neg.2 (mem_Iio.1 z)))
    rw [← c, ← one_mulVec (Pi.single b (1 : K)), mulVec_mulVec, mul_one, ← sub_mulVec] at this
    simpa using this
  obtain ⟨u', hu⟩ := (isNilpotentInProof_13 s1).isUnit_add_one.exists_right_inv
  refine ⟨_, u', aevalInProof_4 fun i b => ?_, s1, by rwa [sub_add_cancel] at hu, fun a b f => s0 a b (sub_neg.2 f).not_ge⟩
  have w : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ submoduleInProof_32 K d {d i + d b} := valuationLtOne_49 (subringMembership_62 r (singleMemSubmodule_9 (S := {d i}) rfl)) (singleMemSubmodule_9 (S := {d b}) rfl)
    (by rintro _ rfl _ rfl; rfl)
  have := inj (d i + d b) _ (sub_mem (valuationLtOne_49 s0 w (by rintro s a _ rfl; simpa using a)) (valuationLtOne_49 (subringMembership_62 r (y1Impl i)) (y1Impl b) fun _ a _ b =>
      mem_Ici.2 (add_le_add (mem_Ici.1 a) (mem_Ici.1 b)))) (by
    convert sub_mem (valuationLtOne_49 s1 w (S'' := Iio (d i + d b)) (by rintro s a _ rfl; simpa using a)) (add_mem (add_mem
      (valuationLtOne_49 (subringMembership_62 r (y2 i)) (y2 b) fun _ a _ b => mem_Iio.2 (add_lt_add (mem_Iio.1 a) (mem_Iio.1 b))) (valuationLtOne_49 (subringMembership_62 r (y2 i)) (singleMemSubmodule_9 (S := {d b}) rfl)
        (by rintro s a _ rfl; simpa using a))) (valuationLtOne_49 (subringMembership_62 r (singleMemSubmodule_9 (S := {d i}) rfl)) (y2 b) (by rintro _ rfl s a; simpa using a))) using 1
    simp only [mulVec_sub, h.colIdentity, sub_mulVec, map_sub, one_mulVec, ← mulVec_mulVec]
    abel)
  rw [c, c, ← h.colIdentity, ← mulVec_mulVec, sub_eq_zero.1 this]
variable (A d) in
structure MatrixDimDimData (g u u' m v v' : FlipCondition n K) : Prop where
  hu : MvPolynomialIsHomogeneousCondition A u ∧ u - 1 ∈ subringInProof_5 K d (Iio 0) ∧ u * u' = 1
  hvImpl : MvPolynomialIsHomogeneousCondition A v ∧ v - 1 ∈ subringInProof_5 K (-d) (Iio 0) ∧ v * v' = 1
  hm : ∀ a b, d a ≠ d b → m a b = 0
  eq : g = u * m * v'
theorem oneLeValuation (r : KillKillData A d) (h : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) (p : ∀ c, pderivEqTotalDegree (adjoinEqTop K fun a => c ≤ d a) g ≠ 0) : ∃ u u' m v v', MatrixDimDimData A d g u u' m v v' := by
  obtain ⟨Y, u', a1, a2, a3, a4Impl⟩ := mulMemOfReal r h p
  have e1 : u' * g * Y = 1 := by rw [mul_assoc, mul_eq_one_comm.1 a3]
  have e2 := mul_eq_one_comm.1 e1
  obtain ⟨m, v', b1Impl, b2Impl, b3Impl, b4Impl⟩ := mulMemOfReal (d := -d) (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add])
    (((a1.fderivIdentity a3).mul h).fderivIdentity e1) fun c => left_ne_zero_of_mul (by
      rw [← mulEqAdd_13 mulIdentity_416 (Or.inl (mulIdentity_501 fun a b s t => a4Impl a b (by simp only [Pi.neg_apply] at s t; omega))), e2, oneIdentity_90 mulIdentity_416]
      exact one_ne_zero)
  refine ⟨_, u', m, _, v', ⟨a1, a2, a3⟩, ⟨b1Impl, b2Impl, b3Impl⟩, fun a b f => f.lt_or_gt.elim (fun c => ?_) fun c => b4Impl a b (neg_lt_neg c),
    by rw [mul_assoc g, mul_assoc g, b3Impl, mul_one]⟩
  rw [← one_mul m, ← e1, mul_assoc]
  exact mulMemNonunits (d := d) (S := Ici 0) (S' := Ici 0) (S'' := Ici 0) (fun a b f => lamInProof_35 a4Impl e2 a b (sub_neg.1 (not_le.1 f)))
    (fun a b f => valueEqZero_874 b2Impl a b (neg_lt_neg (sub_neg.1 (not_le.1 f)))) (fun _ a _ b => mem_Ici.2 (add_nonneg (mem_Ici.1 a) (mem_Ici.1 b)))
      a b (sub_neg.2 c).not_ge
end

variable {K : Type} [NormedField K] [CharZero K] {A : submoduleInProof_29 n K} {d : Fin n → ℤ} {ι : Type} {u u' : ι → FlipCondition n K} {h : MatrixMvPolynomialCondition n K}
theorem submoduleInProof_19.measurableCondition_39 (l : submoduleInProof_19 A) (a : ∀ i, MvPolynomialIsHomogeneousCondition A (u i)) (e : ∀ i, u i * u' i = 1) (b : MeasurableCondition_2 u) : MeasurableCondition_2 u' := by
  convert (MeasurableCondition_2.const (subalgebraInProof_8 A)⁻¹).mul ((MeasurableCondition_2.const (subalgebraInProof_8 A)).mul b).algebraicIndependentEqZero using 2 with i
  rw [← nonsing_inv_mul_cancel_left _ (u' i) l.mvPolynomialIdentity]
  congr 1
  ext s t
  have := (a i).algebraicIndependentEqZero (e i) (Pi.single t 1) (Pi.single s 1)
  rw [← subalgebraEqSingle, ← subalgebraEqSingle, mulVec_mulVec, mulVec_mulVec] at this
  simpa using this.symm
theorem submoduleInProof_19.logHeightBound (l : submoduleInProof_19 A) (hh : A h = totalDegreeEqElim K d) (a : ∀ i, MvPolynomialIsHomogeneousCondition A (u i) ∧ u i - 1 ∈ subringInProof_5 K d (Iio 0) ∧ u i * u' i = 1)
    (b : ∀ j, d j ≠ 0 → (fun i => (totalDegreeEqElim K d * A (u' i *ᵥ Pi.single j 1)).trace) ∈ FInProof K ι) : MeasurableCondition_2 u := by
  have r := l.comapInProof hh
  have h0 : h ∈ submoduleInProof_32 K d {0} := fun s f => by
    have := congrFun (l.alt h h) s
    rw [hh, Pi.neg_apply, totalDegreeEqElim, mulVec_diagonal, self_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 f)
  have y1Impl : ∀ i, A ((u i - 1) *ᵥ h) ∈ subringInProof_5 K d (Iio 0) := fun i => subringMembership_62 r (valuationLtOne_49 (a i).2.1 h0 (by rintro s p _ rfl; simpa using p))
  have y2 : ∀ j, (fun i => (subalgebraInProof_8 A *ᵥ (u i - 1) *ᵥ h) j) ∈ FInProof K ι := fun j => by
    by_cases c : d j = 0
    · convert zero_mem (FInProof K ι) using 1
      funext i
      exact (subalgebraEqSingle _ _).trans (Finset.sum_eq_zero fun s _ => mulMemNonunits (S'' := Iio 0) (subringMembership_62 r (singleMemSubmodule_9 (S := {0}) c)) (y1Impl i)
        (by rintro _ rfl s p; simpa using p) s s (by simp))
    · convert sub_mem (b j c) (leRflHaveIMem ((subalgebraInProof_8 A *ᵥ h) j)) using 1
      funext i
      rw [sub_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply, subalgebraEqSingle, (a i).1.algebraicIndependentEqZero (a i).2.2, hh]; rfl
  have hRLeY : MeasurableCondition_2 fun i => A ((u i - 1) *ᵥ h) := fun s t => by
    convert sumEqFinProdFinEquiv Finset.univ fun k _ => mulMembership_18 (sumEqFinProdFinEquiv Finset.univ fun j _ => mulMembership_18 (leRflHaveIMem ((subalgebraInProof_8 A)⁻¹ k j)) (y2 j))
      (leRflHaveIMem (A (Pi.single k 1) s t)) using 2 with i
    beta_reduce
    rw [singleIdentity_29, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * A (Pi.single k 1) s t) ?_
    generalize (u i - 1) *ᵥ h = w
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ l.mvPolynomialIdentity, ← mulVec_mulVec]
    rfl
  intro s t
  by_contra f
  obtain ⟨s, p, q⟩ := exists_max_image {s | (fun i => u i s t) ∉ FInProof K ι} d (toFinite _) ⟨s, f⟩
  refine p ?_
  by_cases c : d s < d t
  · have z : (d t - d s : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c.ne'
    convert mulMembership_18 (sumEqFinProdFinEquiv Finset.univ (f := fun k i => A ((u i - 1) *ᵥ h) s k * u i k t) fun k _ => ?_) (leRflHaveIMem (d t - d s : K)⁻¹)
      using 2 with i
    · rw [← Matrix.mul_apply, sub_mulVec, one_mulVec, map_sub, sub_mul, ← (a i).1, hh, totalDegreeEqElim, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      field_simp
    by_cases e : d s < d k
    · exact mulMembership_18 (hRLeY s k) (by_contra fun z => e.not_ge (q k z))
    · convert zero_mem (FInProof K ι) using 1
      funext i
      exact mul_eq_zero_of_left (y1Impl i s k fun z => e (sub_neg.1 (mem_Iio.1 z))) _
  · convert leRflHaveIMem ((1 : FlipCondition n K) s t) using 2 with i
    exact sub_eq_zero.1 ((a i).2.1 s t fun z => c (sub_neg.1 (mem_Iio.1 z)))
theorem submoduleInProof_19.factorialBound (l : submoduleInProof_19 A) (hh : A h = totalDegreeEqElim K d) (G : Subgroup (FlipCondition n K)ˣ) (g1 : ∀ g ∈ G, MvPolynomialIsHomogeneousCondition A g.1)
    (g2 : ∀ j, d j ≠ 0 → ∀ s : K, ∃ g ∈ G, g.1 = exp (A (s • Pi.single j 1))) : ∃ (p : G → G × G) (u u' m v v' : G → FlipCondition n K),
      (range p).Finite ∧ MeasurableCondition_2 u ∧ MeasurableCondition_2 v ∧ ∀ g, MatrixDimDimData A d ((p g).1 * g * (p g).2).1.1 (u g) (u' g) (m g) (v g) (v' g) := by
  have r := l.comapInProof hh
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => |d a|
  obtain ⟨s, p, s1, p1, p2, p3Impl⟩ := mvPolynomialEqAdjoin (mulMembership_36 (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) (fun q : G × G => q.1.1.1) (fun q => q.2.1.1)
    fun g : G => g.1.1) fun y => ⟨(1, y⁻¹), by simp [oneIdentity_164]⟩
  choose u u' m v v' c using fun g : G => oneLeValuation r (g1 _ ((p g).1 * g * (p g).2).2) (Units.mul_inv _) fun c => by
    convert Finset.prod_ne_zero_iff.1 (p2 g) (max (-|B|) (min c (|B| + 1))) (Finset.mem_Icc.2 (by have := abs_nonneg B; omega)) using 4 with a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    omega
  have key : ∀ {w w' : G → FlipCondition n K} j, d j ≠ 0 → (∀ g, MvPolynomialIsHomogeneousCondition A (w g) ∧ w g * w' g = 1) → (∀ t : K, ∃ F : G × G → G × G, ∀ g,
      subInProof_13 d (Finset.Icc (-|B|) (|B| + 1)) ((F (p g)).1.1.1 * g.1.1 * (F (p g)).2.1.1) = subInProof_13 d (Finset.Icc (-|B|) (|B| + 1))
        (exp (A (w' g *ᵥ t • Pi.single j 1))) * subInProof_13 d (Finset.Icc (-|B|) (|B| + 1)) ((p g).1 * g * (p g).2).1.1) →
      (fun g => (totalDegreeEqElim K d * A (w' g *ᵥ Pi.single j 1)).trace) ∈ FInProof K G := fun {w w'} j e a b => by
    obtain ⟨N, z⟩ := isNilpotentSingle r e
    have z' := fun g => ((a g).1.fderivIdentity (a g).2).aevalEqZero_2 (mul_eq_one_comm.1 (a g).2) z
    convert valuationIdentity_5 (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) z' fun t => ?_ using 2 with g
    · refine (add_eq_left.2 (mul_eq_zero_of_right ((|B| + 1 : ℤ) : K) (isNilpotent_trace_of_isNilpotent ⟨N, z' g⟩).eq_zero)).symm.trans ?_
      rw [Finset.sum_comm, trace, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := abs_le.1 ((hB a).trans (le_abs_self B))
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.Icc (-|B|) (|B| + 1)).filter (· ≤ d a) = Finset.Icc (-|B|) (d a) from
        Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc, nsmul_eq_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), diag_apply, diag_apply, totalDegreeEqElim, diagonal_mul]
      push_cast; ring
    obtain ⟨F, f⟩ := b t
    convert haveIToSubtypeMem s1 p1 fun q _ => p3Impl (F q) using 2 with g
    rw [← map_smul, ← mulVec_smul]
    exact eq_div_of_mul_eq (p2 g) (f g).symm
  have nlImpl : ∀ {j}, d j ≠ 0 → ∀ t : K, IsNilpotent (A (t • Pi.single j 1)) := fun e t => by rw [map_smul]; exact (isNilpotentSingle r e).smul t
  have valuationIff_5 : ∀ g a b, d a < d b → v' g a b = 0 := fun g => lamInProof_35 (fun a b f => valueEqZero_874 (c g).hvImpl.2.1 a b (neg_lt_neg f)) (c g).hvImpl.2.2
  have ul := fun g => valueEqZero_874 (c g).hu.2.1
  have matrixIdentity_5 : ∀ g a b, d b < d a → m g a b = 0 := fun g a b f => (c g).hm a b f.ne'
  have mu : ∀ g a b, d a < d b → m g a b = 0 := fun g a b f => (c g).hm a b f.ne
  refine ⟨p, u, u', m, v, v', s1.subset (range_subset_iff.2 p1), l.logHeightBound hh (fun g => (c g).hu) fun j e => key j e
    (fun g => ⟨(c g).hu.1, (c g).hu.2.2⟩) fun t => ?_, l.logHeightBound (h := -h) (by rw [map_neg, hh, singleDiagonalEq]) (fun g => (c g).hvImpl) fun j e => ?_, c⟩
  · obtain ⟨x, x1, x2Impl⟩ := g2 j e t
    refine ⟨fun q => (⟨x, x1⟩ * q.1, q.2), fun g => ?_⟩
    have := ((c g).hu.1.fderivIdentity (c g).hu.2.2).cexp (mul_eq_one_comm.1 (c g).hu.2.2) (nlImpl e t)
    rw [show ((⟨x, x1⟩ * (p g).1 : G).1.1 * g.1.1 * (p g).2.1.1) = x.1 * ((p g).1 * g * (p g).2).1.1 by simp [mul_assoc], (c g).eq, x2Impl,
      ← one_mul (exp _), ← (c g).hu.2.2, mul_assoc (u g) (u' g), this, ← mul_assoc, ← mul_assoc, mul_assoc (u g), mul_assoc _ (u' g),
      mul_eq_one_comm.1 (c g).hu.2.2, mul_one, mulIdentity_584 (Or.inr (valuationIff_5 g)), mulIdentity_584 (Or.inr (mu g)), mulIdentity_584 (Or.inl (ul g)),
      mulIdentity_584 (Or.inr (valuationIff_5 g)), mulIdentity_584 (Or.inr (mu g))]
    ring
  have e : d j ≠ 0 := neg_ne_zero.1 e
  convert neg_mem (key j e (fun g => ⟨(c g).hvImpl.1, (c g).hvImpl.2.2⟩) fun t => ?_) using 2 with g
  · rw [singleDiagonalEq, neg_mul, trace_neg]; rfl
  obtain ⟨x, x1, x2Impl⟩ := g2 j e t
  refine ⟨fun q => (q.1, q.2 * ⟨x, x1⟩), fun g => ?_⟩
  have := ((c g).hvImpl.1.fderivIdentity (c g).hvImpl.2.2).cexp (mul_eq_one_comm.1 (c g).hvImpl.2.2) (nlImpl e t)
  rw [show ((p g).1.1.1 * g.1.1 * ((p g).2 * ⟨x, x1⟩ : G).1.1) = ((p g).1 * g * (p g).2).1.1 * x.1 by simp [mul_assoc], (c g).eq, x2Impl,
    mul_assoc _ (v' g), this, mul_assoc, mul_assoc, mulIdentity_584 (Or.inl (ul g)), mulIdentity_584 (Or.inl (matrixIdentity_5 g)), mulIdentity_584 (Or.inr (valuationIff_5 g)),
    mulIdentity_584 (Or.inl (ul g)), mulIdentity_584 (Or.inl (matrixIdentity_5 g))]
  ring

end PureShimura.SpecialClosureComplexity.dualNumber
