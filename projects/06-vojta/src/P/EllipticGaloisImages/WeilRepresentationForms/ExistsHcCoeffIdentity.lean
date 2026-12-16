module
public import P.EllipticGaloisImages.WeilRepresentationForms.MatrixZMod
public import P.EllipticGaloisImages.WeilRepresentationForms.AdjugateGt
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsSubmoduleMemSup

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ} {q : ℚ}

private structure EquivPermMatrixPairData (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, zMod_12 (κ X) (κ Y) = zMod_12 X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem EquivPermMatrixPairData.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : EquivPermMatrixPairData σ) (hκ : EquivPermMatrixPairData κ) : EquivPermMatrixPairData (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem EquivPermMatrixPairData.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : EquivPermMatrixPairData σ) : EquivPermMatrixPairData σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem EquivPermMatrixPairData.iffSmulInjective {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : EquivPermMatrixPairData κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem EquivPermMatrixPairData.elimIdentity_123 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : EquivPermMatrixPairData κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    elimInProof_43 hOMembership_4 hMinpolyIdentity_7 (κ ψ) (κ X) m = elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m := by
  simp only [elimInProof_43, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem EquivPermMatrixPairData.zModIdentity_170 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : EquivPermMatrixPairData κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (zMod_12 (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (zMod_12 X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem mulIdentity_539 {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), EquivPermMatrixPairData σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change zMod_12 (a * X * b) (a * Y * b) = zMod_12 X Y
    rw [← one_mul (zMod_12 X Y), ← hab]
    simp only [zMod_12, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem adjugateIdentity_6 :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), EquivPermMatrixPairData σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change zMod_12 X.adjugate Y.adjugate = zMod_12 X Y
    simp only [zMod_12, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def equivPerm_29 (matrixInProof_953 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => EquivPermMatrixPairData κ ∧ κ ψ = matrixInProof_953

private theorem equivPermIff_3 {matrixInProof_953 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ equivPerm_29 matrixInProof_953 ψ ↔ EquivPermMatrixPairData κ ∧ κ ψ = matrixInProof_953 := by
  simp [equivPerm_29]

private theorem equivPermIdentity_14 {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : EquivPermMatrixPairData σ)
    (matrixInProof_953 ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ equivPerm_29 matrixInProof_953 (σ ψ), f (κ (σ X)) = ∑ κ ∈ equivPerm_29 matrixInProof_953 ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [equivPermIff_3] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [equivPermIff_3] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem equivPermIdentity_15 {matrixInProof_953 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : matrixInProof_953.det ≠ 0)
    (h : ψ.det = matrixInProof_953.det) : (equivPerm_29 matrixInProof_953 ψ).card = (equivPerm_29 matrixInProof_953 matrixInProof_953).card := by
  have hu : IsUnit matrixInProof_953.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, locInProof_67⟩ := mulIdentity_539 (a := ψ * matrixInProof_953⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ matrixInProof_953 = ψ := by rw [locInProof_67, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := equivPermIdentity_14 hσ matrixInProof_953 matrixInProof_953 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem equivPermPos (matrixInProof_953 : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (equivPerm_29 matrixInProof_953 matrixInProof_953).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, equivPermIff_3.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem hasSumIff_2 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

private theorem ZModDetCondition_2.hcongPeriodic {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : ZModDetCondition_2 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : ZModDetCondition_2 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hlowImpl, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (hasSumIff_2 (a := fun m => c m X) hq M hlowImpl).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (hasSumIff_2 (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem matrixZModIdentity_14 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    matrixZMod_11 ψ i (m, X) = if corollariesInProof_32 i = m ∧ DepthCondition ψ i X then 1 else 0 := by
  simp only [matrixZMod_11, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : corollariesInProof_32 i = m <;> simp [h]

private theorem matrixZModEqDet (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    matrixZMod_10 q ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ zMod_12 X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) else 0 := by
  simp only [matrixZMod_10, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq, Finsupp.smul_apply, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem matrixZModIdentity_33 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    matrixZMod_16 q ψ n w (m, X) = matrixZMod_10 q ψ (m, X) +
      ∑ i ∈ Finset.range n, if corollariesInProof_32 i = m ∧ DepthCondition ψ i X then w i else 0 := by
  simp [matrixZMod_16, matrixZModIdentity_14]

open Classical in
private theorem elimEqRange_2 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m = ∑ i ∈ Finset.range (3 * M),
      if corollariesInProof_32 i = m ∧ DepthCondition ψ i X then expInProof_34 hOMembership_4 hMinpolyIdentity_7 i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : corollariesInProof_32 (3 * k) = k + 1 := by unfold corollariesInProof_32; omega
    have e1 : corollariesInProof_32 (3 * k + 1) = k + 1 := by unfold corollariesInProof_32; omega
    have e2 : corollariesInProof_32 (3 * k + 2) = k + 1 := by unfold corollariesInProof_32; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have prodEqMul : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [DepthCondition, expInProof_34, elimInProof_43, e0, e1, e2, m0, m1, prodEqMul, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, zMod_12]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold corollariesInProof_32
    omega

private theorem matrixZModBound_4 {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, 9999 / 10000 * expInProof_34 hOMembership_4 hMinpolyIdentity_7 i ≤ (w i : ℝ) ∧
      (w i : ℝ) ≤ 10001 / 10000 * expInProof_34 hOMembership_4 hMinpolyIdentity_7 i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    9999 / 10000 * elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m ≤ (matrixZMod_16 q ψ (3 * M) w (m, X) : ℝ) ∧
      (matrixZMod_16 q ψ (3 * M) w (m, X) : ℝ) ≤ 10001 / 10000 * elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m := by
  rw [elimEqRange_2 ψ X hm hM hX, matrixZModIdentity_33, matrixZModEqDet, ite_eq_right hm.ne', zero_add,
    Finset.mul_sum, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem matrixZModEqZero_2 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : matrixZMod_16 q ψ (3 * M) w (m, X) = 0 := by
  rw [matrixZModIdentity_33, matrixZModEqDet, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold corollariesInProof_32
  omega

private theorem matrixZModEqZMod_3 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    matrixZMod_16 q ψ n w (0, X) = (if zMod_12 X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) := by
  simp [matrixZModIdentity_33, matrixZModEqDet, hX, corollariesInProof_32]

theorem existsHcCoeffIdentity {t : ZMod p} (ht : t ≠ 0)
    (hp : 37 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, 9999 / 10000 * expInProof_34 hOMembership_4 hMinpolyIdentity_7 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * expInProof_34 hOMembership_4 hMinpolyIdentity_7 i)
    (hO : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ hOMembership_4 n ∧ hOMembership_4 n ≤ 39 * exp (-(n : ℝ) / √p))
    (hL : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ hMinpolyIdentity_7 n ∧ hMinpolyIdentity_7 n ≤ 39 * exp (-(n : ℝ) / (p * √p)))
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : MatrixZModCondition_2 F)
    (hP : CorollariesCondition_17 F (matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w')) :
    ∃ N₀ c F', DetModularGroupCondition t N₀ M₀ c F' ∧ DetZModCondition hOMembership_4 hMinpolyIdentity_7 t N₀ M₀ c := by
  obtain ⟨⟨-, hS⟩, A, d₀, c, hd₀, hc, hq₀⟩ := hF
  obtain ⟨d, hFinrankEqLeSelfPow, hq⟩ : ∃ d : ℕ, 10 ^ 7 ≤ d ∧ ∀ m X, ∃ z : ℤ, c m X = z / d := by
    refine ⟨10 ^ 7 * d₀, Nat.le_mul_of_pos_right _ hd₀, fun m X => ?_⟩
    obtain ⟨z, hz⟩ := hq₀ m X
    refine ⟨10 ^ 7 * z, ?_⟩
    rw [hz, Int.cast_mul, Nat.cast_mul, Int.cast_pow, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num)]
  have hd : 0 < d := by omega
  obtain ⟨A', c', hc', hcP⟩ := hP
  obtain rfl := hc.coeffIdentity_5 hc'
  choose z hz using hq
  have hMvPolynomialIdentity_5 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hzcImpl : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have hzPImpl : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := hzcImpl (-(m : ℤ)) X
      rw [hcP] at this
      exact_mod_cast this
  have hz0Impl : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := hzcImpl m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : ZModDetCondition_2 F M₀ c := hc.hcongPeriodic fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [hcP, matrixZModEqZero_2 _ _ _ (by omega), Rat.cast_zero]
  have hdetImpl : (rootSharpMordellConjecture_3 t).det = t := by simp [rootSharpMordellConjecture_3, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, EquivPermMatrixPairData σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [equivPermIdentity_14 hσ]
  have aevalInProof_80 : DetZModCondition hOMembership_4 hMinpolyIdentity_7 t (2 * p * d * (equivPerm_29 (rootSharpMordellConjecture_3 t) (rootSharpMordellConjecture_3 t)).card) M₀
      fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ, z m (κ X) := by
    intro ψ hψ m X hm hmM hX
    rw [← equivPermIdentity_15 (ψ := ψ) (by rwa [hdetImpl]) (by rw [hdetImpl, hψ])]
    have e : ∀ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ,
        d * (9999 / 10000 * elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (10001 / 10000 * elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m) := fun κ hκ => by
      obtain ⟨hκ, hPair_3⟩ := equivPermIff_3.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (matrixZMod_16 q (rootSharpMordellConjecture_3 t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (hzPImpl m (κ X))
      have h2 := matrixZModBound_4 (q := q) (ψ := rootSharpMordellConjecture_3 t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.elimIdentity_123, hPair_3, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have l2Impl := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 l2Impl
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left l2Impl hp0]⟩
  refine ⟨2 * p * d * (equivPerm_29 (rootSharpMordellConjecture_3 t) (rootSharpMordellConjecture_3 t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ, F (κ X) τ,
    ⟨hFinrankEqLeSelfPow.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (equivPermPos _))), hM, fun ψ hψ => ?_⟩, aevalInProof_80⟩
  rw [← equivPermIdentity_15 (ψ := ψ) (by rwa [hdetImpl]) (by rw [hdetImpl, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX hClosedBallMembership => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := equivPerm_29 (rootSharpMordellConjecture_3 t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := equivPerm_29 (rootSharpMordellConjecture_3 t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [hzcImpl, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (zMod_12 X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, zModStdAddChar_3, (equivPermIff_3.1 hκ).1.zModIdentity_170, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => hz0Impl _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => hz0Impl _ _
      ((hcM (κ X)).2.2 m (by rwa [(equivPermIff_3.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ equivPerm_29 (rootSharpMordellConjecture_3 t) ψ, z 0 (κ X) =
        d * (if zMod_12 X ψ = 0 then 1 else 0) := fun κ hκ => by
      obtain ⟨hκ, hPair_3⟩ := equivPermIff_3.1 hκ
      have := hzPImpl 0 (κ X)
      rw [matrixZModEqZMod_3 _ _ _ (by rwa [hκ.det]), ← hPair_3, hκ.pair] at this
      simp only [hκ.iffSmulInjective, hClosedBallMembership, ↓reduceIte, add_zero] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · have h := aevalInProof_80 ψ hψ m X hm hmM hX
    rw [← equivPermIdentity_15 (ψ := ψ) (by rwa [hdetImpl]) (by rw [hdetImpl, hψ])] at h
    have h1 : zModExp ψ X m / 1000 ≤ elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m ∧ 0 ≤ zModExp ψ X m ∧
        elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m ≤ 39 * zModExp_3 ψ X m ∧ 0 ≤ zModExp_3 ψ X m := by
      unfold zModExp elimInProof_43 zModExp_3
      refine ⟨?_, by positivity, ?_, by positivity⟩ <;> split_ifs <;>
        linarith [(hO m hm).1, (hO m hm).2, (hL m hm).1, (hL m hm).2]
    generalize (2 * p * d * (equivPerm_29 (rootSharpMordellConjecture_3 t) ψ).card : ℕ) = N at h ⊢
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    exact ⟨by linarith [h.1, mul_le_mul_of_nonneg_left h1.1 hN, mul_nonneg hN h1.2.1],
      by linarith [h.2, mul_le_mul_of_nonneg_left h1.2.2.1 hN, mul_nonneg hN h1.2.2.2]⟩
  · obtain ⟨σ, hσ, e⟩ := mulIdentity_539 (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := adjugateIdentity_6 (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := mulIdentity_539 (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end Corollaries
