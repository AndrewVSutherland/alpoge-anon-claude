import P.MumfordTateHeights.ThetaValueBounds.LBound

set_option autoImplicit false
set_option pp.maxSteps 22
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix
open ThetaFunctions (subringIdentity detIdentity addSubmonoidInProof Std isAlgebraicIff subalgebraEnd_2 MatrixDerivationCondition)

theorem submoduleBound_25 {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (s : Set V) (h0 : 0 ∈ s) :
    ∃ f : Fin (Module.finrank ℚ V) → V, (∀ i, f i ∈ s) ∧ Submodule.span ℚ s ≤ Submodule.span ℚ (Set.range f) := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ s
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => by beta_reduce; split_ifs; exacts [h1 _, h0],
    h2.ge.trans (Submodule.span_mono ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩

theorem sumIdentity_330 {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (t : A) (R : Fin (Module.finrank ℚ A + 1) → A)
    (μ : Fin (Module.finrank ℚ A + 1) → ℚ) (hμ : Function.Injective μ) (h0 : ∀ i, μ i ≠ 0)
    (h : ∀ i, t * R i = μ i • (R i - 1)) : ∃ c : _ → ℚ, t = ∑ i, c i • (R i - 1) := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun H : LinearIndependent ℚ R => by
    simpa using H.fintype_card_le_finrank
  by_contra hn
  have h1 : ∀ c : _ → ℚ, t * ∑ i, c i • R i = ∑ i, (c i * μ i) • (R i - 1) := fun c => by
    simp only [Finset.mul_sum, mul_smul_comm, h, smul_smul]
  have h2 : ∀ c : _ → ℚ, ∑ i, c i • R i = 0 → ∑ i, c i * μ i = 0 ∧ ∑ i, (c i * μ i) • R i = 0 := fun c hc => by
    have e := h1 c
    simp only [hc, mul_zero, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at e
    have e := sub_eq_zero.1 e.symm
    have : ∑ i, c i * μ i = 0 := by
      by_contra hk
      refine hn ⟨fun i => (∑ i, c i * μ i)⁻¹ * (c i * μ i * μ i), ?_⟩
      simp only [← smul_smul (∑ i, c i * μ i)⁻¹]
      rw [← Finset.smul_sum, ← h1, e, mul_smul_comm, mul_one, inv_smul_smul₀ hk]
    exact ⟨this, by rw [e, this, zero_smul]⟩
  have h3 : ∀ n : ℕ, ∑ i, (c i * μ i ^ n) • R i = 0 := fun n => by
    induction n with
    | zero => simpa using hc
    | succ n ih => simpa only [pow_succ, mul_assoc] using (h2 _ ih).2
  exact mul_ne_zero hi (h0 i) (congrFun (eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun i => c i * μ i) hμ fun n => by
    simpa only [mul_right_comm] using (h2 _ (h3 n)).1) i)

theorem mulEqSub_11 {A : Type} [Ring A] [Algebra ℚ A] (T M : A) (x d : ℤ) (hx : (x : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    (h : (1 - x • T) * M = d • 1) : T * (d : ℚ)⁻¹ • M = (x : ℚ)⁻¹ • ((d : ℚ)⁻¹ • M - 1) := by
  rw [sub_mul, one_mul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℚ x, ← Int.cast_smul_eq_zsmul ℚ d,
    ← inv_smul_eq_iff₀ hd] at h
  rw [eq_inv_smul_iff₀ hx, ← h, smul_sub, sub_sub_cancel, mul_smul_comm, smul_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def matrixInProof_840 : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem subalgebraEndIffMatrix {J : Matrix ι ι ℝ} {z : Matrix ι ι ℤ} : isAlgebraicIff z ∈ subalgebraEnd_2 J ↔ J * matrixInProof_840 z = matrixInProof_840 z * J := by
  rw [show matrixInProof_840 z = ThetaFunctions.matrixInProof_4 (isAlgebraicIff z) from Matrix.ext fun i j => (Rat.cast_intCast _).symm]; rfl
theorem matrixIdentity_1334 (z : Matrix ι ι ℤ) : matrixInProof_840 zᵀ = (matrixInProof_840 z)ᵀ := rfl

theorem detNeAdjugate {E t : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (P : addSubmonoidInProof E J) (h : tᵀ * E = -(E * t)) (hJImpl : isAlgebraicIff t ∈ subalgebraEnd_2 J) :
    (1 - t).det ≠ 0 ∧ ((1 + t) * (1 - t).adjugate)ᵀ * E * ((1 + t) * (1 - t).adjugate) = (1 - t).det ^ 2 • E ∧
      isAlgebraicIff ((1 + t) * (1 - t).adjugate) ∈ subalgebraEnd_2 J := by
  rw [subalgebraEndIffMatrix] at hJImpl ⊢
  have h0 : (1 - t).det ≠ 0 := fun e => by
    obtain ⟨x, hx, e'⟩ := (exists_mulVec_eq_zero_iff (M := matrixInProof_840 (1 - t))).2
      (((Int.castRingHom ℝ).map_det _).symm.trans (by rw [e, map_zero]))
    rw [map_sub, map_one, sub_mulVec, one_mulVec, sub_eq_zero] at e'
    have h1 := congrArg matrixInProof_840 h
    rw [map_neg, map_mul, map_mul, matrixIdentity_1334] at h1
    have h2 : (J *ᵥ x) ⬝ᵥ matrixInProof_840 E *ᵥ x = -((J *ᵥ x) ⬝ᵥ matrixInProof_840 E *ᵥ x) := by
      nth_rw 4 [e']
      rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ (matrixInProof_840 t)ᵀ,
        vecMul_transpose, mulVec_mulVec, ← hJImpl, ← mulVec_mulVec, ← e']
    have h3 : 0 < (J *ᵥ x) ⬝ᵥ matrixInProof_840 E *ᵥ x := P.pos x hx
    linarith
  refine ⟨h0, ?_, ?_⟩
  · have h1 : (1 + t)ᵀ * E * (1 + t) = (1 - t)ᵀ * E * (1 - t) := by
      rw [transpose_add, transpose_sub, transpose_one, add_mul, sub_mul, h]
      noncomm_ring
    calc _ = (1 - t).adjugateᵀ * ((1 + t)ᵀ * E * (1 + t)) * (1 - t).adjugate := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = ((1 - t) * (1 - t).adjugate)ᵀ * E * ((1 - t) * (1 - t).adjugate) := by
          simp only [h1, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
          one_mul, mul_one, sq]
  · have c1 : Commute J (matrixInProof_840 (1 + t)) := by rw [map_add, map_one]; exact (Commute.one_right J).add_right hJImpl
    have c2 : Commute J (matrixInProof_840 (1 - t)) := by rw [map_sub, map_one]; exact (Commute.one_right J).sub_right hJImpl
    rw [map_mul]
    refine c1.mul_right (smul_right_injective    _ (show (((1 - t).det : ℤ) : ℝ) ≠ 0 from Int.cast_ne_zero.2 h0) ?_)
    have e1 := congrArg matrixInProof_840 (mul_adjugate (1 - t))
    have e2 := congrArg matrixInProof_840 (adjugate_mul (1 - t))
    rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at e1 e2
    show _ • _ = _ • _
    rw [← smul_one_mul, ← e2, ← mul_smul_one,    ← e1, mul_assoc, mul_assoc, ← mul_assoc _ J, ← c2.eq, mul_assoc]

theorem adjugateIdentity_11 {t : Matrix ι ι ℤ} {Y : ℤ} (h1 : 1 ≤ Y) (h : ∀ i j, |(1 - t) i j| ≤ Y) :
    (1 + t) * (1 - t).adjugate = (2 : ℤ) • (1 - t).adjugate - (1 - t).det • 1 ∧
    |(1 - t).det| ≤ 3 * ((Fintype.card ι).factorial * Y ^ Fintype.card ι) ∧
    ∀ i j, |((1 + t) * (1 - t).adjugate) i j| ≤ 3 * ((Fintype.card ι).factorial * Y ^ Fintype.card ι) := by
  have e : (1 + t) * (1 - t).adjugate = (2 : ℤ) • (1 - t).adjugate - (1 - t).det • 1 := by
    rw [← mul_adjugate, two_smul]; noncomm_ring
  have d : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ Y) → |M.det| ≤ (Fintype.card ι).factorial * Y ^ Fintype.card ι :=
    fun M hM => by simpa using det_le (abv := AbsoluteValue.abs) hM
  have d1 := d _ h
  refine ⟨e, by linarith [abs_nonneg (1 - t).det], fun i j => ?_⟩
  have d2 := d ((1 - t).updateRow j (Pi.single i 1)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [h1, zero_le_one.trans h1, h a b]
  rw [e, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, adjugate_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  rw [abs_le] at d1 d2 ⊢
  split_ifs <;> constructor <;> linarith [d1.1, d1.2, d2.1, d2.2]

def matrixInProof_654 {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) (a b : Fin 2) : Matrix ι ι R := of fun i j => A (i, a) (j, b)
def matrixInProof_692 (φ ψ : Matrix ι ι ℤ) : Matrix (ι × Fin 2) (ι × Fin 2) ℤ := of fun p q => !![0, φ; ψ, 0] p.2 q.2 p.1 q.1
theorem matrixIdentity_832 {R : Type} [CommRing R] (J : Matrix ι ι R) (A) (a b) : matrixInProof_654 (valuationLePow (Fin 2) J * A) a b = J * matrixInProof_654 A a b := by
  ext i j
  simp [matrixInProof_654, valuationLePow, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
theorem matrixIdentity_675 {R : Type} [CommRing R] (J : Matrix ι ι R) (A) (a b) : matrixInProof_654 (A * valuationLePow (Fin 2) J) a b = matrixInProof_654 A a b * J := by
  ext i j
  simp [matrixInProof_654, valuationLePow, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
theorem aEqB_127 {R : Type} {A B : Matrix (ι × Fin 2) (ι × Fin 2) R} (h00Impl : matrixInProof_654 A 0 0 = matrixInProof_654 B 0 0) (h01Impl : matrixInProof_654 A 0 1 = matrixInProof_654 B 0 1)
    (h10Impl : matrixInProof_654 A 1 0 = matrixInProof_654 B 1 0) (h11Impl : matrixInProof_654 A 1 1 = matrixInProof_654 B 1 1) : A = B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b
  exacts [congrFun₂ h00Impl i j, congrFun₂ h01Impl i j, congrFun₂ h10Impl i j, congrFun₂ h11Impl i j]
theorem matrixIdentity_594 {E φ : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (P : addSubmonoidInProof E J) (S : Std E) (h : isAlgebraicIff φ ∈ subalgebraEnd_2 J) :
    (matrixInProof_692 φ (E * φᵀ * E))ᵀ * valuationLePow (Fin 2) E = -(valuationLePow (Fin 2) E * matrixInProof_692 φ (E * φᵀ * E)) ∧
      isAlgebraicIff (matrixInProof_692 φ (E * φᵀ * E)) ∈ subalgebraEnd_2 (valuationLePow (Fin 2) J) := by
  rw [subalgebraEndIffMatrix] at h ⊢
  constructor
  · rw [← mul_neg]
    refine aEqB_127 ?_ ?_ ?_ ?_ <;> rw [matrixIdentity_832, matrixIdentity_675]
    · show (0 : Matrix ι ι ℤ) * E = E * -0
      simp
    · show (E * φᵀ * E)ᵀ * E = E * -φ
      simp [P.equivPerm_3, mul_assoc, S.1]
    · show φᵀ * E = E * -(E * φᵀ * E)
      simp [← mul_assoc, S.1]
    · show (0 : Matrix ι ι ℤ) * E = E * -0
      simp
  · have e1 : matrixInProof_840 E * matrixInProof_840 E = -1 := by rw [← map_mul, S.1, map_neg, map_one]
    have e2 : Jᵀ * matrixInProof_840 E = -(matrixInProof_840 E * J) := by
      rw [← neg_mul, ← map_neg, ← P.equivPerm_3,    matrixIdentity_1334]
      ext i j
      simpa [subringIdentity, Matrix.mul_apply, dotProduct, matrixInProof_840, mul_comm] using P.sym (Pi.single i 1) (Pi.single j 1)
    have e3Impl : J * matrixInProof_840 E = -(matrixInProof_840 E * Jᵀ) := by
      have := congrArg (matrixInProof_840 E * · * matrixInProof_840 E) e2
      simp only [mul_assoc, e1, mul_neg, neg_mul, mul_one] at this
      rw [this, ← mul_assoc, e1]
      simp
    refine aEqB_127 ?_ ?_ ?_ ?_ <;> rw [matrixIdentity_832, matrixIdentity_675]
    · show J * matrixInProof_840 0 = matrixInProof_840 0 * J
      simp
    · exact h
    · show J * matrixInProof_840 (E * φᵀ * E) = matrixInProof_840 (E * φᵀ * E) * J
      rw [map_mul, map_mul, matrixIdentity_1334, ← mul_assoc, ← mul_assoc, e3Impl, neg_mul, mul_assoc _ Jᵀ, ← transpose_mul, ← h, transpose_mul,
        neg_mul, mul_assoc, mul_assoc, e2]
      simp [mul_assoc]
    · show J * matrixInProof_840 0 = matrixInProof_840 0 * J
      simp

theorem cardFinrank : IdealInjectiveCondition := by
  intro ι _ _
  set n := Fintype.card ι with hn
  set m := Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 with hm
  set K := Fintype.card (ι × Fin 2) with hK
  refine ⟨Module.finrank ℚ (Matrix ι ι ℚ) * m, 3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K, fun E J X P S hX hs => ?_⟩
  obtain ⟨f, h1, h2⟩ := submoduleBound_25 {x | x ∈ subalgebraEnd_2 J ∧ ∃ z : Matrix ι ι ℤ, x = isAlgebraicIff z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
    ⟨show isAlgebraicIff 0 ∈ subalgebraEnd_2 J from subalgebraEndIffMatrix.2 (by simp), 0, rfl, by simpa using fun _ _ => hX⟩
  choose h3 φ h4 h5 using h1
  obtain rfl : f = fun i => isAlgebraicIff (φ i) := funext h4
  let t := fun i => matrixInProof_692 (φ i) (E * (φ i)ᵀ * E)
  have hF : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.2 hX
  have h6Impl : ∀ i p q, |t i p q| ≤ (n * n + 1) * ⌊X⌋ := fun i ⟨a, p⟩ ⟨b, q⟩ => by
    have h7 : ∀ a b, |φ i a b| ≤ ⌊X⌋ := fun a b => Int.le_floor.2 (by exact_mod_cast h5 i a b)
    have h8Impl : ∀ (A B : Matrix ι ι ℤ) (x y : ℤ), (∀ a b, |A a b| ≤ x) → (∀ a b, |B a b| ≤ y) → ∀ a b,
        |(A * B) a b| ≤ n * (x * y) := fun A B x y hA hB a b => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun c _ => ?_).trans_eq (by simp [hn]))
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans (hA a c))
    have h9Impl := h8Impl _ _ _ _ (h8Impl _ (φ i)ᵀ _ _ S.2 fun a b => h7 b a) S.2 a b
    have h10Impl : (0 : ℤ) ≤ n * n * ⌊X⌋ := by positivity
    fin_cases p <;> fin_cases q
    · exact abs_zero.trans_le (by positivity)
    · exact (h7 a b).trans (by linarith)
    · exact h9Impl.trans (by linarith)
    · exact abs_zero.trans_le (by positivity)
  have h7 : ∀ i (e : Fin m), _ := fun i e => detNeAdjugate (t := ((e : ℕ) + 1 : ℤ) • t i) (addSubmonoidInProof_4 P)
    (by rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg, (matrixIdentity_594 P S (h3 i)).1])
    (subalgebraEndIffMatrix.2 (by rw [map_zsmul, smul_mul_assoc, mul_smul_comm, subalgebraEndIffMatrix.1 (matrixIdentity_594 P S (h3 i)).2]))
  have h8Impl : ∀ i (e : Fin m), _ := fun i e => adjugateIdentity_11 (t := ((e : ℕ) + 1 : ℤ) • t i) (Y := 1 + m * ((n * n + 1) * ⌊X⌋))
    (le_add_of_nonneg_right (by positivity)) fun p q => by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add (by rw [Matrix.one_apply]; split_ifs <;> simp) ?_)
      rw [abs_mul]
      exact mul_le_mul (by have := e.2; rw [abs_of_nonneg (by positivity)]; omega) (h6Impl i p q) (abs_nonneg _) (by positivity)
  have h9Impl : ∀ z : ℤ, |z| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) →
      |(z : ℝ)| ≤ (X + 2) ^ (3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K) := fun z hz => by
    have hz : |(z : ℝ)| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) := by exact_mod_cast hz
    have a1 : (1 + m * ((n * n + 1) * ⌊X⌋) : ℝ) ≤ (1 + m * (n * n + 1)) * (X + 2) := by
      have : (m * (n * n + 1) : ℝ) * ⌊X⌋ ≤ m * (n * n + 1) * (X + 2) :=
        mul_le_mul_of_nonneg_left ((Int.floor_le X).trans (by linarith)) (by positivity)
      linarith
    have a2 : ∀ a : ℕ, (a : ℝ) ≤ (X + 2) ^ a := fun a =>
      le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) a)
    have a3 : (0 : ℝ) ≤ ⌊X⌋ := by exact_mod_cast hF
    rw [pow_add]
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (a2 _) (by positivity)))
    push_cast
    rw [mul_assoc, mul_assoc, ← mul_pow]
    gcongr
  refine ⟨fun l => (1 + ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat) * (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).adjugate,
    fun l => (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).det.natAbs, fun l => ⟨⟨Int.natAbs_pos.2 (h7 _ _).1,
      by rw [Int.natCast_natAbs, sq_abs]; exact (h7 _ _).2.1, (h7 _ _).2.2⟩,
      by rw [Nat.cast_natAbs, Int.cast_abs]; exact h9Impl _ (h8Impl _ _).2.1,
      subalgebraEndIffMatrix.2 ((matrixIdentity_832 J _ 0 1).symm.trans ((congrArg (matrixInProof_654 · 0 1) (subalgebraEndIffMatrix.1 (h7 _ _).2.2)).trans (matrixIdentity_675 J _ 0 1))),
      fun p q => h9Impl _ ((h8Impl _ _).2.2 p q)⟩, hs.trans (h2.trans (Submodule.span_le.2 ?_))⟩
  rintro _ ⟨i, rfl⟩
  let z : Matrix (ι × Fin 2) (ι × Fin 2) ℤ →+* Matrix (ι × Fin 2) (ι × Fin 2) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hd : ∀ e : Fin m, (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ) ≠ 0 := fun e => Int.cast_ne_zero.2 (h7 i e).1
  obtain ⟨c, hc⟩ := sumIdentity_330 (z (t i))
    (fun e : Fin m => (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ • z (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)
    (fun e => (((e : ℕ) + 1 : ℤ) : ℚ)⁻¹) (fun e e' h => Fin.ext (by simpa using h)) (fun e => by positivity) fun e => by
      have := congrArg z (mul_adjugate (1 - ((e : ℕ) + 1 : ℤ) • t i))
      rw [map_mul, map_sub, map_zsmul, map_zsmul, map_one] at this
      exact mulEqSub_11 _ _ _ _ (by positivity) (hd e) this
  have : isAlgebraicIff (φ i) = ∑ e : Fin m, (c e * (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ / 2) •
      isAlgebraicIff (matrixInProof_123 ((1 + ((e : ℕ) + 1 : ℤ) • t i) * (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)) := by
    ext a b
    refine (congrFun₂ hc (a, 0) (b, 1)).trans ?_
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(h8Impl i e).1]
    simp only [z, isAlgebraicIff, matrixInProof_123, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, of_apply, RingHom.mapMatrix_apply, smul_eq_mul, eq_intCast,
      Matrix.one_apply_ne (show ((a, 0) : ι × Fin 2) ≠ (b, 1) by simp)]
    push_cast
    ring
  show isAlgebraicIff (φ i) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i, e), by
    have := finProdFinEquiv.symm_apply_apply (i, e)
    simp only [show (finProdFinEquiv (i, e)).divNat = i from congrArg Prod.fst this,
      show (finProdFinEquiv (i, e)).modNat = e from congrArg Prod.snd this]⟩)

end OptimalSubvarieties.ThetaValueBounds
