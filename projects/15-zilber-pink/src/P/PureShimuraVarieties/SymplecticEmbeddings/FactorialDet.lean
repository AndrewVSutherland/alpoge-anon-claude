import Mathlib
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN

set_option autoImplicit false

noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix

section
variable {n : ℕ} (L : LieLattice n)

theorem traceIdentity_60 (R : Type) [CommRing R] (i j : Fin n) :
    trace ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) =
      (((L.c i * L.c j).trace : ℤ) : R) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem traceCast (R : Type) [CommRing R] (x : MatrixMvPolynomialCondition n R) (k : Fin n) :
    (isKillingDistinct L R *ᵥ x) k = trace ((L.c k).map (Int.cast : ℤ → R) * ad L R x) := by
  have : ad L R x = ∑ j, x j • (L.c j).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.mul_sum, Matrix.trace_sum]
  simp only [mulVec, dotProduct, isKillingDistinct, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul, traceIdentity_60, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem traceIdentity_80 (R : Type) [CommRing R] (x y : MatrixMvPolynomialCondition n R) :
    x ⬝ᵥ isKillingDistinct L R *ᵥ y = trace (ad L R x * ad L R y) := by
  have : ad L R x = ∑ k, x k • (L.c k).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, traceCast, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem castRingHomIdentity_25 (R : Type) [CommRing R] : isKillingDistinct L R = (isKillingDistinct L ℤ).map (Int.castRingHom R) := by
  ext i j; simp [isKillingDistinct]

theorem detNeZero_17 (J : MatrixMvPolynomialCondition n ℝ) (hJImpl : J ∈ pts L) : (isKillingDistinct L ℤ).det ≠ 0 := by
  intro h0
  have h1 : (isKillingDistinct L ℝ).det = 0 := by
    rw [castRingHomIdentity_25, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 := hJImpl.2.det_pos
  rw [det_neg, det_mul, h1] at h2
  simp at h2

theorem detIdentity_62 (hdk : (isKillingDistinct L ℤ).det ≠ 0) : (isKillingDistinct L ℂ).det = ((isKillingDistinct L ℤ).det : ℂ) := by
  rw [castRingHomIdentity_25, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp

theorem xEqZero_53 (hdk : (isKillingDistinct L ℤ).det ≠ 0) (x : MatrixMvPolynomialCondition n ℂ) (hx : ad L ℂ x = 0) : x = 0 := by
  have hk : (isKillingDistinct L ℂ).det ≠ 0 := by rw [detIdentity_62 L hdk]; exact_mod_cast hdk
  apply Matrix.eq_zero_of_mulVec_eq_zero hk
  funext k; simp [traceCast, hx]

def toFunMapAdd_40 (R : Type) [CommRing R] : MatrixMvPolynomialCondition n R →ₗ[R] FlipCondition n R where
  toFun := ad L R
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [ad, Finset.smul_sum, smul_smul]

theorem detEqAdjugate_4 (x : MatrixMvPolynomialCondition n ℂ) :
    ((isKillingDistinct L ℤ).det : ℂ) • x = ((isKillingDistinct L ℤ).adjugate.map (Int.castRingHom ℂ)) *ᵥ (isKillingDistinct L ℂ *ᵥ x) := by
  have h1 : ((isKillingDistinct L ℤ).adjugate.map (Int.castRingHom ℂ)) * isKillingDistinct L ℂ = ((isKillingDistinct L ℤ).det : ℂ) • (1 : FlipCondition n ℂ) := by
    rw [castRingHomIdentity_25 L ℂ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      Matrix.adjugate_mul, ← RingHom.map_det]; simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

end

theorem polynomialIdentity_171 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → FlipCondition n ℂ}
    (he : CompleteOrthogonalIdempotents e) (t : ι → ℂ) (χ : ι) (q : Polynomial ℤ) :
    e χ * Polynomial.aeval (∑ ψ, t ψ • e ψ) q = Polynomial.aeval (t χ) q • e χ := by
  have hA : e χ * (∑ ψ, t ψ • e ψ) = t χ • e χ := by
    simp [Finset.mul_sum, mul_smul_comm, he.toOrthogonalIdempotents.mul_eq]
  induction q using Polynomial.induction_on with
  | C a =>
    have h1 : Polynomial.aeval (∑ ψ, t ψ • e ψ) (Polynomial.C a) = (a : FlipCondition n ℂ) := by simp
    have h2 : Polynomial.aeval (t χ) (Polynomial.C a) = (a : ℂ) := by simp
    rw [h1, h2, ← zsmul_eq_mul', Int.cast_smul_eq_zsmul]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, add_smul]
  | monomial m a ih =>
    have e1 : Polynomial.C a * Polynomial.X ^ (m + 1) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e1, map_mul (Polynomial.aeval (∑ ψ, t ψ • e ψ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval (t χ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X, ← mul_assoc, ih, Polynomial.aeval_X, Polynomial.aeval_X, smul_mul_assoc, hA, smul_smul]

theorem sumIdentity_829 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → FlipCondition n ℂ}
    (he : CompleteOrthogonalIdempotents e) (c : ℕ) (A : FlipCondition n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range e))
    (hZImpl : Zd c A) : ∃ a : ι → ℤ, A = ∑ χ, (a χ : ℂ) • e χ ∧ ∀ χ, |a χ| ≤ c := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  unfold Zd at hZImpl
  have key : ∀ χ, ∃ a : ℤ, |a| ≤ c ∧ t χ • e χ = (a : ℂ) • e χ := by
    intro χ
    by_cases h0 : e χ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have h1 := polynomialIdentity_171 he t χ (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i))
    rw [hZImpl, mul_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at h1
      obtain ⟨i, hi, hi0Impl⟩ := Finset.prod_eq_zero_iff.1 h1
      exact ⟨i, abs_le.2 (Finset.mem_Icc.1 hi), by rw [sub_eq_zero.1 hi0Impl]⟩
    · exact absurd h1 h0
  choose a ha using key
  exact ⟨a, Finset.sum_congr rfl fun χ _ => (ha χ).2, fun χ => (ha χ).1⟩

theorem eIdentity_28 {n : ℕ} {e : FlipCondition n ℂ} (h : IsIdempotentElem e) :
    ∃ r : ℕ, trace e = r ∧ (r = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), ?_, fun h0 => ?_⟩
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  · rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.map_eq_zero_iff.1 h0

theorem qEqZ_3 (q : ℚ) (h : ∀ (l : ℕ) [Fact l.Prime], padicNorm l q ≤ 1) : ∃ z : ℤ, q = z := by
  by_contra hq
  have hd : q.den ≠ 1 := fun h1 => hq ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
  obtain ⟨l, hl, hLdNonneg⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hl
  have h2 : padicNorm l (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    calc padicNorm l q * padicNorm l (q.den : ℚ) ≤ 1 * padicNorm l (q.den : ℚ) :=
          mul_le_mul_of_nonneg_right (h l) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact (padicNorm.nat_lt_one_iff _).2 hLdNonneg
  have h3 := (padicNorm.int_lt_one_iff _).1 h2
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 h3
  exact hl.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) hLdNonneg)

section
variable {n : ℕ} (L : LieLattice n)

theorem sumIdentity_830 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {e : ι → FlipCondition n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (w : κ → MatrixMvPolynomialCondition n ℂ) (a : κ → ι → ℤ) (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) (i j : κ) :
    w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j = ((∑ χ, a i χ * a j χ * (r χ : ℤ) : ℤ) : ℂ) := by
  have hmul : ∀ χ ψ, trace (e χ * e ψ) = if χ = ψ then (r χ : ℂ) else 0 := by
    intro χ ψ; rw [he.toOrthogonalIdempotents.mul_eq]; split_ifs <;> simp [hr]
  rw [traceIdentity_80, ha, ha, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hmul, smul_eq_mul]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem sumEqN_3 {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → FlipCondition n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ) : ∑ χ, r χ = n := by
  have : ((∑ χ, r χ : ℕ) : ℂ) = n := by
    push_cast; simp_rw [← hr]; rw [← Matrix.trace_sum, he.complete, Matrix.trace_one]; simp
  exact_mod_cast this

theorem absSumLeSumAbsSumLeSum_3 {ι κ : Type} [Fintype ι] [DecidableEq ι] {e : ι → FlipCondition n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (c : ℕ) (a : κ → ι → ℤ) (hac : ∀ i χ, |a i χ| ≤ c) (i j : κ) :
    |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ((c ^ 2 * n : ℕ) : ℤ) := by
  calc |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ∑ χ, |a i χ * a j χ * (r χ : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ χ, (c : ℤ) ^ 2 * (r χ : ℤ) := Finset.sum_le_sum fun χ _ => by
        rw [abs_mul, abs_mul, Nat.abs_cast, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hac i χ) (hac j χ) (abs_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((c ^ 2 * n : ℕ) : ℤ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sumEqN_3 he r hr]; push_cast; ring

theorem matrixNeZero_68 (hdk : (isKillingDistinct L ℤ).det ≠ 0) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → FlipCondition n ℂ} (r : ι → ℕ) (hr0 : ∀ χ, r χ = 0 → e χ = 0)
    (w : κ → MatrixMvPolynomialCondition n ℂ) (hw : LinearIndependent ℂ w) (a : κ → ι → ℤ)
    (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) :
    (Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ)).det ≠ 0 := by
  intro h0
  set G := Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ) with hG
  have hq : (G.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsq : ∑ χ, (r χ : ℚ) * (∑ i, v i * a i χ) ^ 2 = 0 := by
    have h1 : v ⬝ᵥ (G.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by rw [hvImpl, dotProduct_zero]
    rw [← h1]
    simp only [dotProduct, mulVec, Matrix.map_apply, hG, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul,
      eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).1 hsq
  have sumBound : ad L ℂ (∑ i, (v i : ℂ) • w i) = 0 := by
    have h2 : ad L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad L ℂ (w i) := by
      change toFunMapAdd_40 L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • toFunMapAdd_40 L ℂ (w i)
      rw [map_sum]; simp only [map_smul]
    rw [h2]
    simp only [ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← Finset.sum_smul]
    rcases mul_eq_zero.1 (hz χ (Finset.mem_univ _)) with h3 | h3
    · rw [hr0 χ (by exact_mod_cast h3), smul_zero]
    · have h4 : (∑ i, (v i : ℂ) * (a i χ : ℂ)) = ((∑ i, v i * a i χ : ℚ) : ℂ) := by push_cast; rfl
      rw [h4, pow_eq_zero_iff (by norm_num) |>.1 h3, Rat.cast_zero, zero_smul]
  have h5 := Fintype.linearIndependent_iff.1 hw (fun i => (v i : ℂ)) (xEqZero_53 L hdk _ sumBound)
  exact hv0Impl (funext fun i => by exact_mod_cast h5 i)

theorem subEqZero_18 (V : CoeffConstantZeroCondition n) (hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ isKillingDistinct L ℚ *ᵥ x = 0) → v = 0) (a : MatrixMvPolynomialCondition n ℚ) :
    ∃ p ∈ V, ∀ x ∈ V, (a - p) ⬝ᵥ isKillingDistinct L ℚ *ᵥ x = 0 := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun v x : V => (v : MatrixMvPolynomialCondition n ℚ) ⬝ᵥ isKillingDistinct L ℚ *ᵥ (x : MatrixMvPolynomialCondition n ℚ))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add]) (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvImpl
    exact (Submodule.coe_eq_zero).1 (hnd v v.2 fun x hx => by simpa [B] using LinearMap.congr_fun hvImpl ⟨x, hx⟩)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  let φ : Module.Dual ℚ V :=
    { toFun := fun x => a ⬝ᵥ isKillingDistinct L ℚ *ᵥ (x : MatrixMvPolynomialCondition n ℚ)
      map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
  simp only [B, φ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [sub_dotProduct, h1, sub_self]

theorem comapIdentityIdentity_52 (u x : MatrixMvPolynomialCondition n ℚ) :
    comapIdentity (isAdicCompleteIdeal u) ⬝ᵥ isKillingDistinct L ℂ *ᵥ comapIdentity (isAdicCompleteIdeal x) = ((u ⬝ᵥ isKillingDistinct L ℚ *ᵥ x : ℚ) : ℂ) := by
  simp [dotProduct, mulVec, isKillingDistinct, comapIdentity, isAdicCompleteIdeal]

theorem comapIdentityEqZero_6 (V : CoeffConstantZeroCondition n) (u : MatrixMvPolynomialCondition n ℚ) (hu : ∀ x ∈ V, u ⬝ᵥ isKillingDistinct L ℚ *ᵥ x = 0) :
    ∀ z ∈ integralBound V, comapIdentity (isAdicCompleteIdeal u) ⬝ᵥ isKillingDistinct L ℂ *ᵥ z = 0 := by
  intro z hz
  unfold integralBound at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [comapIdentityIdentity_52, hu x hx, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul s x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem matrixIdentity_1082 {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → MatrixMvPolynomialCondition n ℂ) (u : MatrixMvPolynomialCondition n ℂ)
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    (Matrix.of fun i j => w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j).det • u =
      ∑ j, (((Matrix.of fun i j => w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j)ᵀ).adjugate *ᵥ
        fun i => u ⬝ᵥ isKillingDistinct L ℂ *ᵥ w i) j • w j := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
  set G := Matrix.of fun i j => w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j with hG
  have hg : (fun i => (∑ j, s j • w j) ⬝ᵥ isKillingDistinct L ℂ *ᵥ w i) = Gᵀ *ᵥ s := by
    funext i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hG, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.smul_sum]
  simp [smul_smul]

end

def factorialDet_3 {n : ℕ} (L : LieLattice n) (c : ℕ) : ℕ := n.factorial * (c ^ 2 * n + 1) ^ n * (isKillingDistinct L ℤ).det.natAbs

section
variable {n : ℕ} (L : LieLattice n)

theorem detMemO_5 (hdk : (isKillingDistinct L ℤ).det ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : κ → MatrixMvPolynomialCondition n ℂ) (ContainsSpecialLinearPrimeCondition : Matrix κ κ ℤ)
    (hG : (Matrix.of fun i j => w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j) = ContainsSpecialLinearPrimeCondition.map (Int.castRingHom ℂ))
    (V : CoeffConstantZeroCondition n) (submoduleSpanInProof_57 : Submodule.span ℂ (Set.range w) = integralBound V) (hwV : ∀ i, w i ∈ integralBound V)
    (c : ℕ) (complexInProof_13 : ∀ i, Zd c (ad L ℂ (w i))) (b : ℕ) (O : ValuationSubring ℂ) (e : Fin n → FlipCondition n ℂ)
    (he : CompleteOrthogonalIdempotents e) (hOMembership_5 : ∀ χ, DiagonalMvPolynomialCondition O ((b : ℂ) • e χ))
    (hspImpl : ∀ s ∈ integralBound V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (a0 : MatrixMvPolynomialCondition n ℤ) (p : MatrixMvPolynomialCondition n ℚ) (hpV : p ∈ V) (hp : ∀ x ∈ V, (zeroLocusGt a0 - p) ⬝ᵥ isKillingDistinct L ℚ *ᵥ x = 0) (k : Fin n) :
    ((((ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) ∈ O := by
  choose a ha _ using fun i => sumIdentity_829 he c _ (hspImpl _ (hwV i)) (complexInProof_13 i)
  have hMulEqBy_139 : ∀ i r s, (b : ℂ) * ad L ℂ (w i) r s ∈ O := by
    intro i r s
    rw [ha i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun χ _ => ?_
    have h1 := hOMembership_5 χ r s
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) h1
  have hValuationIdentity_9 : ∀ i m, (b : ℂ) * (isKillingDistinct L ℂ *ᵥ w i) m ∈ O := by
    intro i m
    rw [traceCast]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun r _ => sum_mem fun s _ => ?_
    rw [mul_left_comm]
    exact mul_mem (by simp only [Matrix.map_apply]; exact intCast_mem _ _) (hMulEqBy_139 i s r)
  have hwO : ∀ i m, ((b : ℂ) * (isKillingDistinct L ℤ).det) * w i m ∈ O := by
    intro i m
    have h1 := congr_fun (detEqAdjugate_4 L (w i)) m
    set kw := isKillingDistinct L ℂ *ᵥ w i with complexInProof_8
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) (hValuationIdentity_9 i t)
  have hu : comapIdentity (isAdicCompleteIdeal p) ∈ Submodule.span ℂ (Set.range w) := by
    rw [submoduleSpanInProof_57]; exact Submodule.subset_span ⟨p, hpV, rfl⟩
  have h1 := matrixIdentity_1082 L w (comapIdentity (isAdicCompleteIdeal p)) hu
  have hdetImpl : (ContainsSpecialLinearPrimeCondition.map (Int.castRingHom ℂ)).det = (ContainsSpecialLinearPrimeCondition.det : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj : ((ContainsSpecialLinearPrimeCondition.map (Int.castRingHom ℂ))ᵀ).adjugate = (ContainsSpecialLinearPrimeConditionᵀ.adjugate).map (Int.castRingHom ℂ) := by
    rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [hG, hdetImpl, hadj] at h1
  set g := fun i => comapIdentity (isAdicCompleteIdeal p) ⬝ᵥ isKillingDistinct L ℂ *ᵥ w i with hgdef
  have hValuationBound_2 : ∀ i, (b : ℂ) * g i ∈ O := by
    intro i
    have h1 := comapIdentityEqZero_6 L V (zeroLocusGt a0 - p) hp (w i) (hwV i)
    have h2 : comapIdentity (isAdicCompleteIdeal (zeroLocusGt a0 - p)) = comapIdentity (isAdicCompleteIdeal (zeroLocusGt a0)) - comapIdentity (isAdicCompleteIdeal p) := by funext m; simp [comapIdentity, isAdicCompleteIdeal]
    rw [h2, sub_dotProduct, sub_eq_zero] at h1
    simp only [hgdef]
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    have h3 : comapIdentity (isAdicCompleteIdeal (zeroLocusGt a0)) m = (a0 m : ℂ) := by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]
    rw [h3, mul_left_comm]
    exact mul_mem (intCast_mem _ _) (hValuationIdentity_9 i m)
  have h2 := congr_fun h1 k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h2
  have hp' : comapIdentity (isAdicCompleteIdeal p) k = (p k : ℂ) := by simp [comapIdentity, isAdicCompleteIdeal]
  rw [hp'] at h2
  have h3 : ((((ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) =
      ∑ j, ∑ i, ((ContainsSpecialLinearPrimeConditionᵀ.adjugate j i : ℤ) : ℂ) * ((b : ℂ) * g i) * (((b : ℂ) * (isKillingDistinct L ℤ).det) * w j k) := by
    calc _ = ((isKillingDistinct L ℤ).det : ℂ) * (b : ℂ) ^ 2 * ((ContainsSpecialLinearPrimeCondition.det : ℂ) * (p k : ℂ)) := by
          clear * -
          generalize ContainsSpecialLinearPrimeCondition.det = x
          generalize (isKillingDistinct L ℤ).det = y
          push_cast
          ring
      _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [h3]
  exact sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (hValuationBound_2 i)) (hwO j k)

theorem natAbsEqPow_4 (x : ℤ) (b b' : ℕ) :
    (((x * x).natAbs * b ^ 2 * b' ^ 2 : ℕ) : ℚ) = ((x * (b : ℤ) ^ 2 : ℤ) : ℚ) * ((x * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
  have h := Int.natAbs_of_nonneg (mul_self_nonneg x)
  have h2 : (((x * x).natAbs : ℕ) : ℚ) = (x : ℚ) * x := by
    rw [← Int.cast_natCast, h]; push_cast; ring
  push_cast; rw [h2]; ring

theorem factorialDetEqZero (hdk : (isKillingDistinct L ℤ).det ≠ 0) (V : CoeffConstantZeroCondition n) (c : ℕ)
    (hV : integralBound V ≤ Submodule.span ℂ {z | z ∈ integralBound V ∧ Zd c (ad L ℂ z)}) (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hl : ∀ (l : ℕ) [Fact l.Prime], ∃ b, (b = b₁ ∨ b = b₂) ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin n → FlipCondition n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, DiagonalMvPolynomialCondition O ((b : ℂ) • e χ)) ∧ ∀ s ∈ integralBound V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ factorialDet_3 L c ^ 2 * b₁ ^ 2 * b₂ ^ 2 ∧ ∀ a, ∃ b, zeroLocusGt b ∈ V ∧
      ∀ x ∈ V, ((N : ℚ) • zeroLocusGt a - zeroLocusGt b) ⬝ᵥ isKillingDistinct L ℚ *ᵥ x = 0 := by
  classical
  obtain ⟨B, hBt, hExistsLinearIndependentIntegral, hLinearIndependentEqBy⟩ := exists_linearIndependent ℂ {z | z ∈ integralBound V ∧ Zd c (ad L ℂ z)}
  have hbasisInProof : Submodule.span ℂ B = integralBound V := by
    rw [hExistsLinearIndependentIntegral]; exact le_antisymm (Submodule.span_le.2 fun z hz => hz.1) hV
  haveI : Fintype B := hLinearIndependentEqBy.setFinite.fintype
  let w : B → MatrixMvPolynomialCondition n ℂ := Subtype.val
  have submoduleSpanInProof_57 : Submodule.span ℂ (Set.range w) = integralBound V := by rw [Subtype.range_coe]; exact hbasisInProof
  have hwV : ∀ i, w i ∈ integralBound V := fun i => (hBt i.2).1
  have complexInProof_13 : ∀ i, Zd c (ad L ℂ (w i)) := fun i => (hBt i.2).2
  have hcard : Fintype.card B ≤ n := by simpa using hLinearIndependentEqBy.fintype_card_le_finrank
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, e0, he0, -, hSumNonnegIdentity_8⟩ := hl 2
  choose a0 ha0 hIsAlgClosedEqAlgebraicClosure using fun i => sumIdentity_829 he0 c _ (hSumNonnegIdentity_8 _ (hwV i)) (complexInProof_13 i)
  choose r hr hr0 using fun χ => eIdentity_28 (he0.idem χ)
  set ContainsSpecialLinearPrimeCondition : Matrix B B ℤ := Matrix.of fun i j => ∑ χ, a0 i χ * a0 j χ * (r χ : ℤ) with mvPolynomialEval_42
  have hG : (Matrix.of fun i j => w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j) = ContainsSpecialLinearPrimeCondition.map (Int.castRingHom ℂ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, mvPolynomialEval_42, eq_intCast]; exact sumIdentity_830 L he0 r hr w a0 ha0 i j
  have hDetEqMatrix : ContainsSpecialLinearPrimeCondition.det ≠ 0 := matrixNeZero_68 L hdk r hr0 w hLinearIndependentEqBy a0 ha0
  have hDetEqBy : ContainsSpecialLinearPrimeCondition.det.natAbs ≤ n.factorial * (c ^ 2 * n + 1) ^ n := by
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := ContainsSpecialLinearPrimeCondition) (x := ((c ^ 2 * n : ℕ) : ℤ))
      fun i j => absSumLeSumAbsSumLeSum_3 he0 r hr c a0 hIsAlgClosedEqAlgebraicClosure i j
    have h2 : (Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B ≤ n.factorial * (c ^ 2 * n + 1) ^ n :=
      Nat.mul_le_mul (Nat.factorial_le hcard)
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    have h3 : (ContainsSpecialLinearPrimeCondition.det.natAbs : ℤ) ≤ ((Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B : ℕ) := by
      rw [Int.natCast_natAbs]; simpa [nsmul_eq_mul] using h1
    exact Int.ofNat_le.1 (h3.trans (Int.ofNat_le.2 h2))
  have hDetIdentity_3 : (Matrix.of fun i j => w i ⬝ᵥ isKillingDistinct L ℂ *ᵥ w j).det = (ContainsSpecialLinearPrimeCondition.det : ℂ) := by
    rw [hG, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ isKillingDistinct L ℚ *ᵥ x = 0) → v = 0 := by
    intro v hvImpl hvx
    have hu : comapIdentity (isAdicCompleteIdeal v) ∈ Submodule.span ℂ (Set.range w) := by
      rw [submoduleSpanInProof_57]; exact Submodule.subset_span ⟨v, hvImpl, rfl⟩
    have h1 := matrixIdentity_1082 L w (comapIdentity (isAdicCompleteIdeal v)) hu
    have hz : (fun i => comapIdentity (isAdicCompleteIdeal v) ⬝ᵥ isKillingDistinct L ℂ *ᵥ w i) = 0 := funext fun i => comapIdentityEqZero_6 L V v hvx _ (hwV i)
    rw [hz, mulVec_zero, hDetIdentity_3] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_eq_zero, Int.cast_eq_zero, hDetEqMatrix, false_or] at h1
    funext m
    have := congr_fun h1 m
    simpa [comapIdentity, isAdicCompleteIdeal] using this
  have hx0 : ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det ≠ 0 := mul_ne_zero hDetEqMatrix hdk
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det * (ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det)).natAbs * b₁ ^ 2 * b₂ ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, fun a => ?_⟩
  · have : 0 < (ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det * (ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det)).natAbs := Int.natAbs_pos.2 (mul_ne_zero hx0 hx0)
    rw [hN]; positivity
  · rw [hN]; unfold factorialDet_3
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc _ = (ContainsSpecialLinearPrimeCondition.det.natAbs * (isKillingDistinct L ℤ).det.natAbs) ^ 2 * b₁ ^ 2 * b₂ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨p, hpV, hp⟩ := subEqZero_18 L V hnd (zeroLocusGt a)
    have hLogBound_45 : ∀ k, ∃ z : ℤ, (N : ℚ) * p k = z := by
      intro k
      apply qEqZ_3
      intro l _
      obtain ⟨b, hb, O, hO, e, he, hOMembership_5, hspImpl⟩ := hl l
      have h1 := hO _ (detMemO_5 L hdk w ContainsSpecialLinearPrimeCondition hG V submoduleSpanInProof_57 hwV c complexInProof_13 b O e he hOMembership_5 hspImpl a p hpV hp k)
      have h2 : ∃ b' : ℕ, (N : ℚ) = ((ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) *
          ((ContainsSpecialLinearPrimeCondition.det * (isKillingDistinct L ℤ).det * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [hN]
        rcases hb with rfl | rfl
        · exact ⟨b₂, natAbsEqPow_4 _ _ _⟩
        · exact ⟨b₁, by rw [natAbsEqPow_4, mul_comm]⟩
      obtain ⟨b', hb'⟩ := h2
      rw [hb', mul_right_comm, padicNorm.mul]
      calc _ ≤ (1 : ℚ) * 1 := mul_le_mul h1 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    choose z hz using hLogBound_45
    have hcz : zeroLocusGt z = (N : ℚ) • p := funext fun k => by simp [zeroLocusGt, ← hz k]
    refine ⟨z, ?_, fun x hx => ?_⟩
    · rw [hcz]; exact V.smul_mem _ hpV
    · rw [hcz, ← smul_sub, smul_dotProduct, hp x hx, smul_zero]

end

theorem extCondition_2 (S : EvenAevalIdentityValuationData) : ExtCondition S := by
  intro fixedFieldInProof completeOrthogonalIdempotents matInProof_9 D U₀ hInrIdentity
  obtain ⟨c0, hc0⟩ := completeOrthogonalIdempotents D
  obtain ⟨addBound_2, hct⟩ := matInProof_9 D U₀ hInrIdentity
  have hdk := detNeZero_17 D.L D.y₀ D.mem
  refine ⟨2 * factorialDet_3 D.L c0 + 4 * addBound_2, fun y hy k η hinImpl hAddNonneg_2 => ?_⟩
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η hinImpl hAddNonneg_2 1
  obtain ⟨p', b', s', hp', hpp', hb', hpb', -, hP'⟩ := hct y hy k η hinImpl hAddNonneg_2 p
  have hV := (hc0 y hinImpl.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ bbImpl, (bbImpl = b ∨ bbImpl = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → FlipCondition D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, DiagonalMvPolynomialCondition O ((bbImpl : ℂ) • e χ)) ∧ ∀ s ∈ integralBound (zzImpl y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (fixedFieldInProof l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases hlpImpl : l = p
    · obtain ⟨e, ⟨he, hOMembership_5, 𝔱, -, -, hspImpl⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans hlpImpl))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, hOMembership_5, fun s hs => hspImpl s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, hOMembership_5, 𝔱, -, -, hspImpl⟩, -⟩ := hP l P hlpImpl
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, hOMembership_5, fun s hs => hspImpl s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, inlInr, hNle, hInlInrHb⟩ := factorialDetEqZero D.L hdk (zzImpl y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨inlInr, hInlInrHb⟩, ?_⟩
  have hη : 0 ≤ η := hAddNonneg_2.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have hPowEqLtTwoPowSelf : ∀ (q bbImpl : ℕ), q.Prime → (q : ℝ) * bbImpl ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2 →
      (bbImpl : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2 := by
    intro q bbImpl hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) bbImpl]
  have hK : (factorialDet_3 D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ factorialDet_3 D.L c0 := by
    calc (factorialDet_3 D.L c0 : ℝ) ≤ 2 ^ factorialDet_3 D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (factorialDet_3 D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast hNle
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ factorialDet_3 D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2) ^ 2 := by
        gcongr
        · exact hPowEqLtTwoPowSelf p b hp (by exact_mod_cast hpb)
        · exact hPowEqLtTwoPowSelf p' b' hp' (by exact_mod_cast hpb')
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * factorialDet_3 D.L c0 + 4 * addBound_2) := by ring

end PureShimura.BinaryPolynomialImpl
