import P.MixedShimuraVarieties.MixedShimuraData.BinaryPolynomial

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl
open Matrix PureShimura MixedShimura.S AddSubgroup Kronecker
open SiegelModularVarieties (PrimesPminLogPminData)
variable {a b c d : Type} {q q' : ℚ}

theorem dvdMulRightDvdMulLeftGt {P Q : ℕ → Prop} (h : PrimesPminLogPminData P) (h' : PrimesPminLogPminData Q) : PrimesPminLogPminData fun M => P M ∧ Q M :=
  let ⟨m, p, h⟩ := h; let ⟨m', p', h'⟩ := h'
  ⟨m * m', Nat.mul_pos p p', fun M o e => ⟨h M o (dvd_of_mul_right_dvd e), h' M o (dvd_of_mul_left_dvd e)⟩⟩
theorem supportedBound {P Q : ℕ → Prop} (h : PrimesPminLogPminData P) (i : ∀ M, 0 < M → P M → Q M) : PrimesPminLogPminData Q :=
  let ⟨m, p, h⟩ := h; ⟨m, p, fun M o e => i M o (h M o e)⟩
theorem onePosAbsurdLt [Fintype a] {P : a → ℕ → Prop} (h : ∀ i, PrimesPminLogPminData (P i)) : PrimesPminLogPminData fun M => ∀ i, P i M := by
  choose m p h using h
  exact ⟨∏ i, m i, Finset.prod_pos fun i _ => p i, fun M o e i => h i M o ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans e)⟩
theorem valuePos_95 {P : ℕ → Prop} (h : PrimesPminLogPminData P) : ∃ M, 0 < M ∧ P M := let ⟨m, p, h⟩ := h; ⟨m, p, h m p dvd_rfl⟩

def subalgebraInProof (q : ℚ) (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ zmultiples q
theorem mulMemZmultiples {x y : ℚ} (h : x ∈ zmultiples q) (h' : y ∈ zmultiples q') : x * y ∈ zmultiples (q * q') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k * l, by simp only [zsmul_eq_mul]; push_cast; ring⟩
theorem xMemZmultiples {x : ℚ} (k : ℤ) (e : q = k * q') (h : x ∈ zmultiples q) : x ∈ zmultiples q' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l * k, by simp only [zsmul_eq_mul, e]; push_cast; ring⟩
section
variable {A A' : Matrix a b ℚ} {B : Matrix b c ℚ}
theorem subalgebraInProof.mul [Fintype b] (h : subalgebraInProof q A) (h' : subalgebraInProof q' B) : subalgebraInProof (q * q') (A * B) := fun i j => sum_mem fun k _ => mulMemZmultiples (h i k) (h' k j)
theorem subalgebraInProof.matrixInProof_6 [Fintype b] (h : subalgebraInProof q A) (h' : subalgebraInProof 1 B) : subalgebraInProof q (A * B) := by simpa using h.mul h'
theorem subalgebraInProof.matrixIdentity_5 [Fintype b] (h : subalgebraInProof 1 A) (h' : subalgebraInProof q B) : subalgebraInProof q (A * B) := by simpa using h.mul h'
theorem subalgebraInProof.add (h : subalgebraInProof q A) (h' : subalgebraInProof q A') : subalgebraInProof q (A + A') := fun i j => add_mem (h i j) (h' i j)
theorem subalgebraInProof.intermediateFieldGt (h : subalgebraInProof q A) (h' : subalgebraInProof q A') : subalgebraInProof q (A - A') := fun i j => sub_mem (h i j) (h' i j)
theorem subalgebraInProof.existsCharZeroIsAlgClosed (h : subalgebraInProof q A) : subalgebraInProof q (-A) := fun i j => neg_mem (h i j)
theorem subalgebraInProof.algebraicIndependentEqZero (h : subalgebraInProof q A) : subalgebraInProof q Aᵀ := fun i j => h j i
theorem subalgebraInProof.mono (h : subalgebraInProof q A) (k : ℤ) (e : q = k * q') : subalgebraInProof q' A := fun i j => xMemZmultiples k e (h i j)
theorem subalgebraInProof.ackMembership {N : ℕ} (h : subalgebraInProof N A) : subalgebraInProof 1 A := h.mono N (by simp)
theorem subalgebraInProof.smImpl (h : subalgebraInProof q A) (t : ℚ) : subalgebraInProof (t * q) (t • A) := fun i j => mulMemZmultiples (mem_zmultiples t) (h i j)
theorem subalgebraMatrix_5 : subalgebraInProof q (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem subalgebraCast (A : Matrix a b ℤ) : subalgebraInProof 1 (A.map (Int.cast : ℤ → ℚ)) := fun i j => ⟨A i j, by simp⟩
theorem submoduleEqElim [DecidableEq a] : subalgebraInProof 1 (1 : Matrix a a ℚ) := by simpa using subalgebraCast (1 : Matrix a a ℤ)
theorem subalgebraInProof.lift (h : subalgebraInProof 1 A) : ∃ Z : Matrix a b ℤ, Z.map (Int.cast : ℤ → ℚ) = A := by
  choose k e using h
  exact ⟨of k, Matrix.ext fun i j => by simpa using e i j⟩
theorem subalgebraCast_3 {N : ℕ} {Z : Matrix a b ℤ} (h : ∀ i j, (N : ℤ) ∣ Z i j) : subalgebraInProof N (Z.map (Int.cast : ℤ → ℚ)) := fun i j =>
  let ⟨k, e⟩ := h i j; ⟨k, by simp [e, mul_comm]⟩
theorem subalgebraCast_2 [DecidableEq a] {N : ℕ} {Z : Matrix a a ℤ} (h : ∀ i j, (N : ℤ) ∣ (Z - 1) i j) :
    subalgebraInProof N (Z.map (Int.cast : ℤ → ℚ) - 1) := by
  simpa [Matrix.map_sub] using subalgebraCast_3 h
theorem subalgebraInProof.detEqFromCols {B : Matrix a d ℚ} {C : Matrix c b ℚ} {E : Matrix c d ℚ} (h : subalgebraInProof q A) (h' : subalgebraInProof q B) (k : subalgebraInProof q C) (k' : subalgebraInProof q E) :
    subalgebraInProof q (fromBlocks A B C E) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem subalgebraInProof.kroneckerMapEqTrace {E : Matrix c d ℚ} (h : subalgebraInProof q A) (h' : subalgebraInProof q' E) : subalgebraInProof (q * q') (A ⊗ₖ E) := fun i j => mulMemZmultiples (h i.1 j.1) (h' i.2 j.2)
end
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem subalgebraInProof_83 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) : PrimesPminLogPminData fun M => ∀ X, subalgebraInProof M X → subalgebraInProof N (f X) := by
  classical
  refine supportedBound (onePosAbsurdLt (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p => ?_)
    fun M _ h X x i j => ?_
  · generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t
    refine ⟨t.den * N, Nat.mul_pos t.den_pos hN, ?_⟩
    rintro _ - ⟨k, rfl⟩
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
theorem valuationBound_6 {R : Type} [Field R] (G : Matrix a b R) : ∃ C : Matrix b a R, G * C * G = G := by
  classical
  obtain ⟨s, hs⟩ := (toLin' G).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range (toLin' G)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs (p (toLin' G v)))
  rw [show p (toLin' G v) = _ from LinearMap.congr_fun hp ⟨_, v, rfl⟩] at this
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun u => toLin' G (s u)) (LinearMap.congr_fun hp ⟨_, v, rfl⟩)).trans this
variable [DecidableEq a] [DecidableEq b]
theorem mvPolynomialIdentity_111 {R : Type} [Field R] (A : Matrix a b ℚ) : mvPolynomialInProof_5 R Aᵀ = (mvPolynomialInProof_5 R A)ᵀ := rfl
theorem aEqB_29 {R : Type} [Field R] [CharZero R] {A B : Matrix c d ℚ} (h : mvPolynomialInProof_5 R A = mvPolynomialInProof_5 R B) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
theorem qIdentity_9 {Q : Matrix a a ℝ} (p : Q.PosDef) : Qᵀ = Q := p.isHermitian
theorem detIdentity_3 {K : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (mvPolynomialInProof_5 ℝ K * θ).PosDef) : K⁻¹ * K = 1 := nonsing_inv_mul _ (Ne.isUnit fun e => by
  have := p.det_pos
  rw [det_mul, show (mvPolynomialInProof_5 ℝ K).det = _ from ((Rat.castHom ℝ).map_det K).symm, e, map_zero, zero_mul] at this
  exact this.false)
theorem idealEqLog {K x : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (mvPolynomialInProof_5 ℝ K * θ).PosDef) (c : mvPolynomialInProof_5 ℝ x * θ = θ * mvPolynomialInProof_5 ℝ x) :
    x = 0 ∨ 0 < (K⁻¹ * xᵀ * K * x).trace := or_iff_not_imp_left.2 fun z => by
  have k : mvPolynomialInProof_5 ℝ K⁻¹ * mvPolynomialInProof_5 ℝ K = 1 := by rw [← mvPolynomialIdentity_15, detIdentity_3 p, mvPolynomialEqOne]
  have i := mul_nonsing_inv _ p.det_pos.ne'.isUnit
  have := (p.inv.kronecker p).dotProduct_mulVec_pos (x := (mvPolynomialInProof_5 ℝ x).vec) fun e =>
    z (Matrix.ext fun i j => by simpa [mvPolynomialInProof_5] using congrFun e (j, i))
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, qIdentity_9 p.inv, mul_assoc _ θ, ← c, mul_assoc, mul_assoc,
    show θ * (mvPolynomialInProof_5 ℝ K * θ)⁻¹ = mvPolynomialInProof_5 ℝ K⁻¹ by rw [← one_mul θ, ← k, mul_assoc, mul_assoc, k, one_mul, ← mul_assoc _ θ, i, mul_one],
    ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mvPolynomialIdentity_111, ← mvPolynomialIdentity_15, ← mvPolynomialIdentity_15, ← mvPolynomialIdentity_15,
    show (mvPolynomialInProof_5 ℝ _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
  simpa [mul_assoc] using this
theorem mvPolynomialIdentity_30 (K e : Matrix a a ℚ) : PrimesPminLogPminData fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → subalgebraInProof M (g - 1) → subalgebraInProof 1 g' →
    gᵀ * K * g = K → (mvPolynomialInProof_5 ℝ K * θ').PosDef → mvPolynomialInProof_5 ℝ e * θ = θ * mvPolynomialInProof_5 ℝ e → mvPolynomialInProof_5 ℝ e * θ' = θ' * mvPolynomialInProof_5 ℝ e → mvPolynomialInProof_5 ℝ g * θ = θ' * mvPolynomialInProof_5 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (K⁻¹ * eᵀ * K * e).trace)
  obtain ⟨N, hN, l⟩ := valuePos_95 (subalgebraInProof_83 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos)
  refine supportedBound (subalgebraInProof_83 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN)
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : subalgebraInProof N (g * e * g' - e) := by
    convert (h _ m).matrixInProof_6 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : mvPolynomialInProof_5 ℝ g * mvPolynomialInProof_5 ℝ g' = 1 := by rw [← mvPolynomialIdentity_15, i, mvPolynomialEqOne]
  have x : mvPolynomialInProof_5 ℝ (g * e * g') * θ' = θ' * mvPolynomialInProof_5 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (mvPolynomialInProof_5 ℝ g'), ← mul_assoc (mvPolynomialInProof_5 ℝ g'), this, one_mul]
  have kkImpl : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, detIdentity_3 p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← kkImpl]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := idealEqLog (x := y + e) p (by rw [show mvPolynomialInProof_5 ℝ (y + e) = mvPolynomialInProof_5 ℝ y + mvPolynomialInProof_5 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases idealEqLog (x := y - e) p (by rw [show mvPolynomialInProof_5 ℝ (y - e) = mvPolynomialInProof_5 ℝ y - mvPolynomialInProof_5 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).matrixInProof_6 d.ackMembership i i
  have n2Impl : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have toNNRealSubmodule : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at n2Impl ⊢
    linarith
  rw [← hj] at z toNNRealSubmodule
  simp only [zsmul_eq_mul, Nat.cast_succ] at z toNNRealSubmodule
  have mvPolynomialInProof : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right mvPolynomialInProof).1 z)
  nlinarith
theorem mulIdentity_680 (K : Matrix a a ℚ) (hK : Kᵀ = K) (A : Matrix a b ℚ) : PrimesPminLogPminData fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → subalgebraInProof M (g - 1) → subalgebraInProof 1 g' → gᵀ * K * g = K → (mvPolynomialInProof_5 ℝ K * θ).PosDef → (mvPolynomialInProof_5 ℝ K * θ').PosDef → θ * mvPolynomialInProof_5 ℝ A = mvPolynomialInProof_5 ℝ A * t →
      θ' * mvPolynomialInProof_5 ℝ A = mvPolynomialInProof_5 ℝ A * t' → mvPolynomialInProof_5 ℝ g * θ = θ' * mvPolynomialInProof_5 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, intermediateFieldSubmatrix, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h⟩ := valuationBound_6 (Aᵀ * K * A)
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (mvPolynomialInProof_5 ℝ K * θ).PosDef → θ * mvPolynomialInProof_5 ℝ A = mvPolynomialInProof_5 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      mvPolynomialInProof_5 ℝ (A * C * Aᵀ * K) * θ = θ * mvPolynomialInProof_5 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : mvPolynomialInProof_5 ℝ K⁻¹ * mvPolynomialInProof_5 ℝ K = 1 := by rw [← mvPolynomialIdentity_15, detIdentity_3 p, mvPolynomialEqOne]
    have hC := congrArg (mvPolynomialInProof_5 ℝ) hC
    have hK := congrArg (mvPolynomialInProof_5 ℝ) hK
    have intermediateFieldSubmatrix := congrArg (mvPolynomialInProof_5 ℝ) intermediateFieldSubmatrix
    suffices mvPolynomialInProof_5 ℝ (A * C * Aᵀ * K * A) = mvPolynomialInProof_5 ℝ A ∧ _ from ⟨aEqB_29 this.1, this.2⟩
    simp only [mvPolynomialIdentity_15, mvPolynomialIdentity_111] at *
    generalize mvPolynomialInProof_5 ℝ K = K, mvPolynomialInProof_5 ℝ A = A, mvPolynomialInProof_5 ℝ C = C, mvPolynomialInProof_5 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (aEqB_2 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, intermediateFieldSubmatrix, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have e3Impl := congrArg transpose (congrArg (K * ·) e2)
    have s := qIdentity_9 p
    simp only [transpose_mul, hK, intermediateFieldSubmatrix, transpose_transpose, Matrix.mul_assoc] at e3Impl s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at e3Impl
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) e3Impl
  refine supportedBound (mvPolynomialIdentity_30 K (A * C * Aᵀ * K)) fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
theorem fromBlocksPosDef_2 {P : Matrix a a ℝ} {Q : Matrix b b ℝ} (p : P.PosDef) (p' : Q.PosDef) : (fromBlocks P 0 0 Q).PosDef :=
  .of_dotProduct_mulVec_pos (p.isHermitian.fromBlocks (by simp) p'.isHermitian) fun x z => by
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, star_trivial, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h : x ∘ .inl = 0
    · have := p'.dotProduct_mulVec_pos (x := x ∘ .inr) fun h' => z (by rw [← Sum.elim_comp_inl_inr x, h, h']; simp)
      simpa [h] using this
    · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos h) (p'.posSemidef.dotProduct_mulVec_nonneg _)
end MixedShimura.ProjectiveVarietiesImpl
