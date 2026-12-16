import P.PureShimuraVarieties.AdicGaloisImages.ValuationIdentity
import P.PureShimuraVarieties.SiegelSets.Matrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.IsRegularIsAdicCompleteCondition
open Matrix Filter Topology IsUltrametricDist PureShimura.L
open PureShimura.R (matrixInProof_20 mapMatrixIff)
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def subalgebraInProof (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem subalgebraInProof.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : subalgebraInProof S A) (h' : subalgebraInProof S B) : subalgebraInProof S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem subalgebraInProof.algebraicIndependentEqZero {A : Matrix ι κ R} (h : subalgebraInProof S A) : subalgebraInProof S Aᵀ := fun i j => h j i
theorem subalgebraInProof.smul {A : Matrix ι κ R} (h : subalgebraInProof S A) {c : R} (m : c ∈ S) : subalgebraInProof S (c • A) := fun i j => S.mul_mem m (h i j)
theorem subalgebraInProof.int (A : Matrix ι κ ℤ) : subalgebraInProof S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev adjoinEqA : FlipCondition n ℤ →+* FlipCondition n R := (Int.castRingHom R).mapMatrix
theorem torsionPointsEq (d : ℤ) (A : FlipCondition n ℤ) : adjoinEqA R (d • A) = (d : R) • adjoinEqA R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def existsMvPolynomialIdeal (T : MatrixMvPolynomialCondition n ℤ) (e e' : FlipCondition n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * matrixInProof_20 L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : MatrixMvPolynomialCondition n ℤ} {e e' g g' : FlipCondition n R}
theorem sMembership_19 (h : subalgebraInProof S e) (h' : subalgebraInProof S e') (p) : existsMvPolynomialIdeal L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := matrixInProof_20 L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem mapMatrixIdentity_19 (f : R →+* R') (p) : f (existsMvPolynomialIdeal L T e e' p) = existsMvPolynomialIdeal L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [existsMvPolynomialIdeal, mul_apply, matrixInProof_20, mulVec, dotProduct]
theorem mulIdentity_435 (a : MvPolynomialIsHomogeneousCondition L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    existsMvPolynomialIdeal L T (g * e) (e' * g') = existsMvPolynomialIdeal L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [existsMvPolynomialIdeal, existsMvPolynomialIdeal, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← mapMatrixIff.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem mulIdentity_717 (i : e * e' = 1) (i' : g * g' = 1) (h : existsMvPolynomialIdeal L T e e' = existsMvPolynomialIdeal L T g g') :
    MvPolynomialIsHomogeneousCondition L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * matrixInProof_20 L R * (e ⊗ₖ e) = g' * matrixInProof_20 L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨mapMatrixIff.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem mapMatrixInProof_3 (f : R →+* R') (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (f.mapMatrix g) := mapMatrixIff.2 (by
  ext k p; simpa [mul_apply, matrixInProof_20] using congrArg f (congrFun (congrFun (mapMatrixIff.1 h) k) p))
theorem succPowSucc (h : MvPolynomialIsHomogeneousCondition L g) (k : ℕ) : MvPolynomialIsHomogeneousCondition L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem powIdentity_42 {x : MatrixMvPolynomialCondition n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : FlipCondition n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem hnfImpl (X : FlipCondition n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : FlipCondition n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (MatrixMvPolynomialCondition n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : MatrixMvPolynomialCondition n ℤ →ₗ[ℤ] MatrixMvPolynomialCondition n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : FlipCondition n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def subringInProof_37 : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def BsImpl : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev idealEqFinrank (K : Type) [Field K] [CharZero K] : FlipCondition n ℚ →+* FlipCondition n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem flipConditionEq (A : FlipCondition n ℤ) : idealEqFinrank K (adjoinEqA ℚ A) = adjoinEqA K A := by ext i j; simp
theorem matrixSubIdentityEq (c : ℚ) (A : FlipCondition n ℚ) : idealEqFinrank K (c • A) = (c : K) • idealEqFinrank K A := by ext i j; simp
theorem invPowEq (A : FlipCondition n ℚ) : idealEqFinrank K Aᵀ = (idealEqFinrank K A)ᵀ := rfl
end

theorem logHeightBound {G H : FlipCondition n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : submoduleInProof_3 c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, w1Impl, w2Impl, submoduleExpSym⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (w1Impl j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (submoduleExpSym m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (w1Impl i)).trans_le a1).ne'
  have a3 := w2Impl i i
  have b1Impl : (G *ᵥ fun j => H j i) = fun j => (d • (1 : FlipCondition n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have b2Impl : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [b1Impl] at this
    simpa [dotProduct, one_apply] using this
  have b3Impl : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := b2Impl j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (w1Impl j))) (sq_nonneg _))
    rw [this, mulVec_zero] at b1Impl
    simpa using (congrFun b1Impl i).symm)
  have b4Impl := h2 i b3Impl
  have pointSubmoduleLePow : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (b2Impl i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left b4Impl (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have phiInProof := le_of_mul_le_mul_right pointSubmoduleLePow (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) phiInProof⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem xEqZ {x : ℚ} (h : x ∈ subringInProof_37 l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := natDegreeBound (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem normIffSubalgebra {A : FlipCondition n ℚ_[l]} : ‖A‖ ≤ 1 ↔ subalgebraInProof (PadicInt.subring l) A := normLeHouse zero_le_one
theorem nz (A : FlipCondition n ℤ) : ‖adjoinEqA ℚ_[l] A‖ ≤ 1 := normIffSubalgebra.2 (subalgebraInProof.int A)
theorem logBound_2 {A : FlipCondition n ℚ} (h : subalgebraInProof (subringInProof_37 l) A) (d : ‖idealEqFinrank ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : idealEqFinrank ℝ A i i ≠ 0) : 1 ≤ |idealEqFinrank ℝ A i i| := by
  obtain ⟨w, e⟩ := xEqZ (h i i) (normIffSubalgebra.1 d i i)
  have : idealEqFinrank ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure frameInProof (g g' : FlipCondition n ℚ_[l]) (e e' : FlipCondition n ℚ) : Prop where
  inv : e * e' = 1
  s : subalgebraInProof (subringInProof_37 l) e
  s' : subalgebraInProof (subringInProof_37 l) e'
  b : ‖g' * idealEqFinrank ℚ_[l] e‖ ≤ 1
  b' : ‖idealEqFinrank ℚ_[l] e' * g‖ ≤ 1

theorem weierstrassPIdentity {g g' : FlipCondition n ℚ_[l]} (i : g' * g = 1) : ∃ e e', frameInProof g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((evalEqZero_8 (l := l) ‖g‖ one_pos).and (evalEqZero_8 (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m analyticAtInProof
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have evalEqSuccAbove : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, normIffSubalgebra.1 h1.le i j⟩ : ℤ_[l]) evalEqSuccAbove
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, e3Impl⟩ := hnfImpl (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, y1Impl, y2⟩ : ∃ Y : FlipCondition n ℚ_[l], ‖Y‖ ≤ 1 ∧ adjoinEqA ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (adjoinEqA ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ evalEqSuccAbove, mul_one]
      exact (normLeHouse evalEqSuccAbove.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have lieLeNorm : (((l : ℚ) ^ m)⁻¹ • adjoinEqA ℚ E) * (((l : ℚ) ^ m)⁻¹ • adjoinEqA ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← e3Impl, torsionPointsEq, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : FlipCondition n ℤ, idealEqFinrank ℚ_[l] (((l : ℚ) ^ m)⁻¹ • adjoinEqA ℚ A) = t⁻¹ • adjoinEqA ℚ_[l] A := fun A => by
    rw [matrixSubIdentityEq, flipConditionEq, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ subringInProof_37 l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have singleInProof_2 := congrArg (idealEqFinrank ℚ_[l]) (mul_eq_one_comm.1 lieLeNorm)
  rw [map_mul, c, c, map_one] at singleInProof_2
  have f1 := congrArg (adjoinEqA ℚ_[l]) e1
  have f2 := congrArg (adjoinEqA ℚ_[l]) e2
  rw [map_add, map_mul, torsionPointsEq, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, lieLeNorm, (subalgebraInProof.int E).smul mm, (subalgebraInProof.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • adjoinEqA ℚ_[l] E) = adjoinEqA ℚ_[l] P + (t • g') * (Y * adjoinEqA ℚ_[l] P + adjoinEqA ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((nlImpl h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((nlImpl y1Impl _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • adjoinEqA ℚ_[l] S) * g = adjoinEqA ℚ_[l] R + -(adjoinEqA ℚ_[l] S * Y) := by
      have f3Impl := congrArg (fun A => (t⁻¹ • adjoinEqA ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (adjoinEqA ℚ_[l] E), ← mul_assoc, singleInProof_2, one_mul] at f3Impl
      rw [← f3Impl]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((nlImpl (nz _) _).trans y1Impl)))

def lieInProof (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), submoduleInProof_3 c ((matrixInProof_33 P.1)ᵀ * Q * matrixInProof_33 P.1) χ

theorem polynomialIdentity (mk : lieInProof n) {Q : FlipCondition n ℤ} (hQ : (adjoinEqA ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : FlipCondition n ℚ_[l], g' * g = 1 →
    gᵀ * adjoinEqA ℚ_[l] Q * g = adjoinEqA ℚ_[l] Q → ∃ e e', frameInProof g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := SiegelModularVarieties.ThetaGaloisAction.sumBound_22 hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have evalFderiv : ∀ (K : Type) [Field K], adjoinEqA K Q * adjoinEqA K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, torsionPointsEq, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |adjoinEqA ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', frameInProof g g' e e' ∧ ∃ χ, submoduleInProof_3 c ((idealEqFinrank ℝ e)ᵀ * adjoinEqA ℝ Q * idealEqFinrank ℝ e) χ := by
    obtain ⟨e, e', F⟩ := weierstrassPIdentity i
    have lieLeNorm : idealEqFinrank ℝ e' * idealEqFinrank ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((idealEqFinrank ℝ e)ᵀ * adjoinEqA ℝ Q * idealEqFinrank ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := idealEqFinrank ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, lieLeNorm, one_mulVec] using congrArg (idealEqFinrank ℝ e' *ᵥ ·) h)
    refine ⟨e * adjoinEqA ℚ P.1, adjoinEqA ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (subalgebraInProof.int _), (subalgebraInProof.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (adjoinEqA ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, flipConditionEq]; exact (finrankEqProd (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, flipConditionEq]; exact (nlImpl (nz _) _).trans F.b'
    · rw [map_mul, flipConditionEq, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have lieLeNorm : ∀ (K : Type) [Field K] [CharZero K], idealEqFinrank K e * idealEqFinrank K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have submoduleInProof_71 : ∀ (K : Type) [Field K] (u u' : FlipCondition n K), u * u' = 1 →
      uᵀ * adjoinEqA K Q * u * (u' * adjoinEqA K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (adjoinEqA K Q), evalFderiv, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (idealEqFinrank ℚ_[l] e)ᵀ * adjoinEqA ℚ_[l] Q * idealEqFinrank ℚ_[l] e = (g' * idealEqFinrank ℚ_[l] e)ᵀ * adjoinEqA ℚ_[l] Q * (g' * idealEqFinrank ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have primrecGtUnpair : idealEqFinrank ℚ_[l] e' * adjoinEqA ℚ_[l] Q.adjugate * (idealEqFinrank ℚ_[l] e')ᵀ =
      (idealEqFinrank ℚ_[l] e' * g) * adjoinEqA ℚ_[l] Q.adjugate * (idealEqFinrank ℚ_[l] e' * g)ᵀ := by
    have z1Impl := submoduleInProof_71 _ _ _ (lieLeNorm ℚ_[l])
    have z2Impl := submoduleInProof_71 _ (g' * idealEqFinrank ℚ_[l] e) (idealEqFinrank ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (idealEqFinrank _ e), lieLeNorm, one_mul, i])
    rw [← u1, ← z1Impl] at z2Impl
    have powMemAddSubmonoid := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) z1Impl
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at powMemAddSubmonoid
    exact ((IsUnit.of_mul_eq_one _ powMemAddSubmonoid).mul_left_cancel z2Impl).symm
  have B := logHeightBound hc w (Int.cast_ne_zero.2 d0) (submoduleInProof_71 ℝ _ _ (lieLeNorm ℝ))
    (by simpa only [map_mul, invPowEq, flipConditionEq] using logBound_2 ((F.s.algebraicIndependentEqZero.mul (B := adjoinEqA ℚ Q) (subalgebraInProof.int Q)).mul F.s) (by
      rw [map_mul, map_mul, invPowEq, flipConditionEq, u1]; exact normIffSubalgebra.2 (((normIffSubalgebra.1 F.b).algebraicIndependentEqZero.mul (normIffSubalgebra.1 (nz Q))).mul (normIffSubalgebra.1 F.b))))
    (by simpa only [map_mul, invPowEq, flipConditionEq] using logBound_2 ((F.s'.mul (B := adjoinEqA ℚ Q.adjugate) (subalgebraInProof.int _)).mul F.s'.algebraicIndependentEqZero) (by
      rw [map_mul, map_mul, invPowEq, flipConditionEq, primrecGtUnpair]; exact normIffSubalgebra.2 (((normIffSubalgebra.1 F.b').mul (normIffSubalgebra.1 (nz _))).mul (normIffSubalgebra.1 F.b').algebraicIndependentEqZero)))
  have dg : ∀ (u G : FlipCondition n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |adjoinEqA ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => idealEqFinrank ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, idealEqFinrank ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => idealEqFinrank ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => idealEqFinrank ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, lieLeNorm, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * idealEqFinrank ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * idealEqFinrank ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |adjoinEqA ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |adjoinEqA ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem sMemEval (mk : lieInProof n) {Q : FlipCondition n ℤ} (hQ : (adjoinEqA ℝ Q).PosDef) (T : MatrixMvPolynomialCondition n ℤ) {s s' : FlipCondition n ℚ_[l]} (i : s' * s = 1) (a : MvPolynomialIsHomogeneousCondition L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * adjoinEqA ℚ_[l] Q * s = adjoinEqA ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : FlipCondition n ℚ) (k j : ℕ) (w : FlipCondition n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ subalgebraInProof (subringInProof_37 l) τ ∧ subalgebraInProof (subringInProof_37 l) τ' ∧ MvPolynomialIsHomogeneousCondition L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * idealEqFinrank ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := polynomialIdentity (l := l) mk hQ
  have ikImpl : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (ikImpl k) (inv_pow' q k)
  obtain ⟨X, -, φ, finsuppAntidiagIffDegree, tt⟩ := (isCompact_closedBall (0 : FlipCondition n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * idealEqFinrank ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using sMembership_19 (L := L) (T := T) (S := BsImpl) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, existsMvPolynomialIdeal L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := xEqZ (sMembership_19 (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := sMembership_19 (L := L) (T := T) (normIffSubalgebra.1 (F k).b) (normIffSubalgebra.1 (F k).b') p
      rw [← mulIdentity_435 (succPowSucc a k) (ikImpl k) (powIdentity_42 t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (ikImpl k), one_mul,
        mul_one, ← mapMatrixIdentity_19] at m
      exact m)
    have v := hB p k
    rw [show existsMvPolynomialIdeal L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = existsMvPolynomialIdeal L T (e k) (e' k) p from
      mapMatrixIdentity_19 (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => existsMvPolynomialIdeal L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (finsuppAntidiagIffDegree (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := mulIdentity_717 (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((finrankEqProd (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (idealEqFinrank _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, ikImpl, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end PureShimura.E.IsRegularIsAdicCompleteCondition
