import P.SiegelModularVarieties.AnalyticGerms.AnalyticAtGerm

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def intermediateFieldAlgebraicClosure (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def mvPolynomialNeAeval (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem mulIdentity_1044 (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    mvPolynomialNeAeval φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem mulMemOfReal {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem subEqZeroLinearCombination (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (hMulEqE : U * E = E) (hSupportSupLeMul : E * U = 0)
    (hc : ∀ Y, mvPolynomialNeAeval φ E Y = 0) (h : intermediateFieldAlgebraicClosure φ U) : intermediateFieldAlgebraicClosure φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (mulMemOfReal ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) hMulEqE
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) hSupportSupLeMul
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨b1Impl, b2Impl⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) b1Impl * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * b2Impl + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem countInProof_19 (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : intermediateFieldAlgebraicClosure φ U) : intermediateFieldAlgebraicClosure φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨b1Impl, b2Impl⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ b1Impl, by simpa [hσ, hφ] using congrArg σ b2Impl⟩

theorem valueEqZero_1448 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : intermediateFieldAlgebraicClosure φ U) (h' : intermediateFieldAlgebraicClosure φ U')
    (Y : 𝒜) : mvPolynomialNeAeval φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have primrecGtUnpair : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have wittVector : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * primrecGtUnpair⟩
  obtain ⟨q1Impl, q2Impl⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) wittVector * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * primrecGtUnpair)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) wittVector * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = SubmoduleMatrixCondition_2 at *
  generalize φ ((1 - N) * Y * (1 + N)) = DerivationMvPowerSeriesCondition at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = SubalgebraAddBoundMatrixIdentityData at *
  have a1 : (1 - N) * SubmoduleMatrixCondition_2 = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : SubmoduleMatrixCondition_2 * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have b1Impl : (1 + N) * DerivationMvPowerSeriesCondition = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * q1Impl
  have b2Impl : DerivationMvPowerSeriesCondition * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(q2Impl * (G * U))
  have c1 : (1 - N) * SubalgebraAddBoundMatrixIdentityData * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * SubalgebraAddBoundMatrixIdentityData * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have c3Impl : N * SubalgebraAddBoundMatrixIdentityData - SubalgebraAddBoundMatrixIdentityData * N = 0 := mulMemOfReal (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine mulMemOfReal (mulMemOfReal ?_)
  rw [mulIdentity_1044]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - b1Impl - b2Impl - c3Impl

theorem mulIff_4 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : intermediateFieldAlgebraicClosure φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def matrixInProof_174 (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem locInProof_5 (P : Matrix n n ℂ → Prop) (haddImpl : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (hsmImpl : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 haddImpl fun i j x => ?_
  have := hsmImpl x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def Bd (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem Bd.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : Bd A x) (h' : Bd B y) :
    Bd (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem Bd.intermediateFieldGt {A B : Matrix n n ℂ} {x y : ℝ} (h : Bd A x) (h' : Bd B y) : Bd (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem Bd.eNNRealIdentity {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : Bd Y y) : Bd (matrixInProof_174 d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem zeroLeOne_3 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : Bd A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem singleIdentity_156 (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem matrixIdentity_1318 (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem matrixLeCard_14 {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : Bd N b) (q : n × n) (i j : n) :
    ‖mvPolynomialNeAeval (matrixInProof_174 d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := zeroLeOne_3 (singleIdentity_156 q)
  have := (((h.mul hY).intermediateFieldGt (hY.mul h)).eNNRealIdentity hT hd).intermediateFieldGt
    ((h.mul (hY.eNNRealIdentity hT hd)).intermediateFieldGt ((hY.eNNRealIdentity hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def submonoidInProof_3 (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem submonoidInProof_3.mul {A B : X → Matrix n n ℂ} (h : submonoidInProof_3 𝓡 A) (h' : submonoidInProof_3 𝓡 B) : submonoidInProof_3 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem submonoidInProof_3.intermediateFieldGt {A B : X → Matrix n n ℂ} (h : submonoidInProof_3 𝓡 A) (h' : submonoidInProof_3 𝓡 B) : submonoidInProof_3 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem submonoidInProof_3.eNNRealIdentity {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : submonoidInProof_3 𝓡 Y) : submonoidInProof_3 𝓡 fun x => matrixInProof_174 (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [matrixInProof_174]

omit [Fintype n] [DecidableEq n] in
theorem submonoidGtA {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : submonoidInProof_3 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev countInProof (g : ℕ) := Fin g ⊕ Fin g
abbrev countInProof_3 (g : ℕ) := (countInProof g × countInProof g) × (countInProof g × countInProof g)

def EEImpl : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (countInProof g) (countInProof g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def matrixInProof_45 (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (countInProof g) (countInProof g) ℂ := fromBlocks 1 (-τ) 0 0

theorem fromBlocksIdentity_18 (s : Matrix (Fin g) (Fin g) ℂ) : EEImpl s = fromBlocks 0 s 0 0 := rfl

theorem matrixIdentity_1031 (τ s : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_45 (τ + s) = matrixInProof_45 τ - EEImpl s := by
  rw [eq_sub_iff_add_eq, matrixInProof_45, matrixInProof_45, fromBlocksIdentity_18, fromBlocks_add]
  simp

theorem matrixIdentity_532 (τ σ : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_45 τ * matrixInProof_45 σ = matrixInProof_45 σ := by
  simp [matrixInProof_45, fromBlocks_multiply]

theorem matrixIdentity_1068 (τ s : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_45 τ * EEImpl s = EEImpl s := by
  simp [matrixInProof_45, fromBlocksIdentity_18, fromBlocks_multiply]

theorem matrixEqZero_143 (τ s : Matrix (Fin g) (Fin g) ℂ) : EEImpl s * matrixInProof_45 τ = 0 := by
  simp [matrixInProof_45, fromBlocksIdentity_18, fromBlocks_multiply]

theorem mulEqZero_32 (s t : Matrix (Fin g) (Fin g) ℂ) : EEImpl s * EEImpl t = 0 := by
  simp [fromBlocksIdentity_18, fromBlocks_multiply]

theorem matrixIdentity_1129 (i j : countInProof g) : matrixInProof_45 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    matrixInProof_45 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact matrixIdentity_1318 i j
  all_goals simp [matrixInProof_45]

theorem countInProof_17 {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : Bd s x) : Bd (EEImpl s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [fromBlocksIdentity_18, h.1, h.2]

theorem submonoidGt_5 {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : submonoidInProof_3 𝓡 s) :
    submonoidInProof_3 𝓡 fun x => EEImpl (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem detLeCard_6 (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have hdetImpl : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y hdetImpl, nonsing_inv_mul y hdetImpl, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y hdetImpl, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem cardEqMatrix_4 (d : countInProof_3 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (hreImpl : ∀ a b, |(τ a b).re| ≤ 1)
    (himImpl : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : intermediateFieldAlgebraicClosure (matrixInProof_174 fun e => (d e : ℂ)) (matrixInProof_45 τ)) :
    ∃ N, Bd N (1 + Fintype.card (countInProof g) * (Fintype.card (countInProof g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, mvPolynomialNeAeval (matrixInProof_174 fun e => (d e : ℂ)) (EEImpl τ) Y = mvPolynomialNeAeval (matrixInProof_174 fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := detLeCard_6 _ c hc himImpl
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have hHImpl : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (matrixInProof_45 τ) = matrixInProof_45 (x + -H) := by
    ext (a | a) (b | b)
    · simp [matrixInProof_45, one_apply, apply_ite]
    · apply Complex.ext <;> simp [matrixInProof_45, x, H]
    · simp [matrixInProof_45]
    · simp [matrixInProof_45]
  have h' := countInProof_19 _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [matrixInProof_174]) _ h
  rw [e2] at h'
  let G : Matrix (countInProof g) (countInProof g) ℂ := fromBlocks 0 0 H' 0
  have g1 : EEImpl H * G = matrixInProof_45 0 := by simp [G, matrixInProof_45, fromBlocksIdentity_18, fromBlocks_multiply, hH]
  have g2 : G * EEImpl H = 1 - matrixInProof_45 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, matrixInProof_45, fromBlocksIdentity_18, fromBlocks_multiply, hHImpl, fromBlocks_add]
  have k1Impl := matrixIdentity_532 0 x
  have k2Impl := matrixIdentity_532 x 0
  have k3 := matrixIdentity_1068 0 H
  have hz := valueEqZero_1448 _ (matrixInProof_45 τ) (matrixInProof_45 (x + -H)) G ((1 - matrixInProof_45 x) * G * matrixInProof_45 x + EEImpl H) (matrixIdentity_532 _ _) (matrixIdentity_532 _ _)
    (by
      rw [e1, matrixIdentity_1031, matrixIdentity_1031, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - matrixInProof_45 x) * g2) - g1 * (matrixInProof_45 x + EEImpl H) - k1Impl - k2Impl - k3)
    (by
      rw [e1, matrixIdentity_1031, matrixIdentity_1031, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - matrixInProof_45 x) * g2) - g1 * (matrixInProof_45 x - EEImpl H) - k1Impl - k2Impl + k3) h h'
  have powBoundCastInjective : Bd (EEImpl x) 1 := countInProof_17 ⟨zero_le_one, fun a b => by simpa [x] using hreImpl a b⟩
  have containsSpecialLinear_16 : Bd (matrixInProof_45 x) (1 + 1) := by
    rw [← zero_add x, matrixIdentity_1031]
    exact (zeroLeOne_3 matrixIdentity_1129).intermediateFieldGt powBoundCastInjective
  have bG : Bd G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨EEImpl x - (1 - matrixInProof_45 x) * G * matrixInProof_45 x, ?_, fun Y => ?_⟩
  · have := powBoundCastInjective.intermediateFieldGt (((((zeroLeOne_3 matrixIdentity_1318).intermediateFieldGt containsSpecialLinear_16)).mul bG).mul containsSpecialLinear_16)
    convert this using 1
    ring
  · have : EEImpl τ = (EEImpl x - (1 - matrixInProof_45 x) * G * matrixInProof_45 x) + ((1 - matrixInProof_45 x) * G * matrixInProof_45 x + EEImpl H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem matrixIdentity_85 (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    rankLeMinpoly w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [rankLeMinpoly, Matrix.sum_apply]

theorem addEqPrimes (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : rankLeMinpoly w (s + t) = rankLeMinpoly w s + rankLeMinpoly w t := by
  simp only [matrixIdentity_85, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem normLeMul_6 (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : countInProof_3 g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : countInProof_3 g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, natDegreeNeEval A s = 0 → intermediateFieldAlgebraicClosure (matrixInProof_174 fun e => (d e : ℂ)) (matrixInProof_45 (rankLeMinpoly w ζ)) →
        intermediateFieldAlgebraicClosure (matrixInProof_174 fun e => (d e : ℂ)) (matrixInProof_45 (rankLeMinpoly w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(rankLeMinpoly w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (rankLeMinpoly w ζ).map Complex.im *ᵥ m) →
        intermediateFieldAlgebraicClosure (matrixInProof_174 fun e => (d e : ℂ)) (matrixInProof_45 (rankLeMinpoly w ζ)) → ‖natDegreeNeEval A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, evalIdentity⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (countInProof g) * (Fintype.card (countInProof g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (countInProof g × countInProof g) * Fintype.card (countInProof g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have hT0Impl : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : countInProof_3 g) j, ∃ z : ℤ, (z : ℂ) =
      mvPolynomialNeAeval (matrixInProof_174 fun e => (d e : ℂ)) (EEImpl (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : submonoidInProof_3 𝓡 fun _ => EEImpl (W j) := submonoidGt_5 fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : submonoidInProof_3 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (countInProof g) (countInProof g) ℂ) := submonoidGtA (singleIdentity_156 k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (submonoidInProof_3.eNNRealIdentity a3 ((a1.mul a2).intermediateFieldGt (a2.mul a1))).intermediateFieldGt
      ((a1.mul (submonoidInProof_3.eNNRealIdentity a3 a2)).intermediateFieldGt ((submonoidInProof_3.eNNRealIdentity a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, natDegreeNeEval A s k =
      mvPolynomialNeAeval (matrixInProof_174 fun e => (d e : ℂ)) (EEImpl (rankLeMinpoly w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [natDegreeNeEval, hA, matrixIdentity_85, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := matrixLeCard_14 hT0Impl hd' (countInProof_17 (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hT0Impl)
  · rw [addEqPrimes, matrixIdentity_1031]
    refine subEqZeroLinearCombination _ _ _ (mulEqZero_32 _ _) (matrixIdentity_1068 _ _) (matrixEqZero_143 _ _) ?_ h
    refine locInProof_5 _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := cardEqMatrix_4 d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := matrixLeCard_14 hT0Impl hd' hN k.1 k.2.1 k.2.2
    rw [en, evalIdentity] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hT0Impl)

theorem mvPolynomialIffMatrix_4 (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × countInProof_3 g → MvPolynomial (countInProof_3 g ⊕ Fin K) ℂ,
      ∀ d ζ, ValuationSubmonoidCondition R d ζ ↔ intermediateFieldAlgebraicClosure (matrixInProof_174 d) (matrixInProof_45 (rankLeMinpoly w ζ)) := by
  let ev : MvPolynomial (countInProof_3 g ⊕ Fin K) ℂ →+* ((countInProof_3 g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (countInProof_3 g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : submonoidInProof_3 ev.range fun x => matrixInProof_45 (rankLeMinpoly w x.2) := by
    have : submonoidInProof_3 ev.range fun x => matrixInProof_45 0 - EEImpl (rankLeMinpoly w x.2) := (submonoidGtA matrixIdentity_1129).intermediateFieldGt (submonoidGt_5 fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, rankLeMinpoly]⟩)
    simpa only [← matrixIdentity_1031, zero_add] using this
  have a2 := (submonoidGtA matrixIdentity_1318).intermediateFieldGt a1
  have a3 : ∀ q : countInProof g × countInProof g, submonoidInProof_3 ev.range fun _ => (single q.1 q.2 1 : Matrix (countInProof g) (countInProof g) ℂ) :=
    fun q => submonoidGtA (singleIdentity_156 q)
  choose intermediateFieldFrame h0 using fun k : countInProof_3 g =>
    (a1.mul (submonoidInProof_3.eNNRealIdentity a0 ((a3 k.1).intermediateFieldGt ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose R1Impl h1 using fun k : countInProof_3 g => a1.mul (submonoidInProof_3.eNNRealIdentity a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose R2Impl h2 using fun k : countInProof_3 g => (submonoidInProof_3.eNNRealIdentity a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![intermediateFieldFrame l.2, R1Impl l.2, R2Impl l.2] l.1, fun d ζ => ?_⟩
  rw [mulIff_4 _ _ (matrixIdentity_532 _ _)]
  constructor
  · intro h
    refine locInProof_5 _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - matrixInProof_45 (rankLeMinpoly w ζ) * (Y + Y') * (1 - matrixInProof_45 (rankLeMinpoly w ζ)) =
          (Y - matrixInProof_45 (rankLeMinpoly w ζ) * Y * (1 - matrixInProof_45 (rankLeMinpoly w ζ))) +
            (Y' - matrixInProof_45 (rankLeMinpoly w ζ) * Y' * (1 - matrixInProof_45 (rankLeMinpoly w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition
