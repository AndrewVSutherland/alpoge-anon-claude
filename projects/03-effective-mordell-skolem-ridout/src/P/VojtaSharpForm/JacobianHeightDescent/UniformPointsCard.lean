module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

private theorem detEqSubmatrix {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (R : Matrix ν (Fin m) ℚ) :
    (B * R).det = ∑ σ : Fin m → ν, (∏ t, R (σ t) t) * (B.submatrix id σ).det := by
  classical
  simp only [det_apply, mul_apply, Finset.prod_univ_sum, Finset.smul_sum, Finset.mul_sum,
    submatrix_apply, id, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h] <;> ring

private theorem mulEqUpdateCol {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ}
    (B : Matrix (Fin m) ν ℚ) (R : Matrix ν (Fin m) ℚ) (a : Fin m) (l : ν) :
    ((B * R)⁻¹ * B) a l = (B * R.updateCol a (Pi.single l 1)).det / (B * R).det := by
  have h₁ : B * R.updateCol a (Pi.single l 1) = (B * R).updateCol a fun b => B b l := by
    ext b c
    by_cases hc : c = a
    · subst hc
      simp [mul_apply, Pi.single_apply]
    · simp [mul_apply, hc]
  rw [h₁, ← cramer_apply, cramer_eq_adjugate_mulVec, inv_def, Ring.inverse_eq_inv']
  simp only [mul_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem logHeightLeTotalWeight_7 {ι : Type} [Finite ι] (x : ι → ℤ) (K : ℕ) (hK : 1 ≤ K)
    (hx : ∀ i, |x i| ≤ K) : logHeight (((↑) : ℤ → ℚ) ∘ x) ≤ Real.log K := by
  classical
  have := Fintype.ofFinite ι
  have hK' : (0 : ℝ) ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  by_cases h₀ : x = 0
  · subst h₀
    have : (((↑) : ℤ → ℚ) ∘ (0 : ι → ℤ)) = 0 := by ext; simp
    rw [this, logHeight_zero]
    exact hK'
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using h₀
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd x Finset.univ_nonempty
  have hg₀ : Finset.univ.gcd x ≠ 0 := by
    intro h
    exact hi₀ (by rw [hy i₀ (Finset.mem_univ _), h, zero_mul])
  have hxy : ((↑) : ℤ → ℚ) ∘ x = ((Finset.univ.gcd x : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y) := by
    ext i
    simp [hy i (Finset.mem_univ _)]
  rw [hxy, logHeight_smul_eq_logHeight _ (by exact_mod_cast hg₀), logHeight_eq_log_mulHeight]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg]
  have hyx : ∀ i, |y i| ≤ (K : ℤ) := by
    intro i
    refine le_trans ?_ (hx i)
    rw [hy i (Finset.mem_univ _), abs_mul]
    have : (1 : ℤ) ≤ |Finset.univ.gcd x| := Int.one_le_abs hg₀
    nlinarith [abs_nonneg (y i)]
  have : (⨆ i, |y i|) ≤ (K : ℤ) := ciSup_le hyx
  exact_mod_cast this

private theorem detLeLog {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (R₁ R₂ : Matrix ν (Fin m) ℤ) (K : ℕ) (hK : 1 ≤ K) (h₁ : ∀ l i, |R₁ l i| ≤ K)
    (h₂ : ∀ l i, |R₂ l i| ≤ K) :
    logHeight₁ ((B * R₁.map ((↑) : ℤ → ℚ)).det / (B * R₂.map ((↑) : ℤ → ℚ)).det) ≤
      logHeightSubmatrix B + m * Real.log (card ν) + m * Real.log K := by
  rw [logHeight₁_div_eq_logHeight]
  let R : Fin 2 → Matrix ν (Fin m) ℤ := ![R₁, R₂]
  let A : Fin 2 × (Fin m → ν) → ℤ := fun hGt_17 => ∏ t, R hGt_17.1 (hGt_17.2 t) t
  have hvImpl : ![(B * R₁.map ((↑) : ℤ → ℚ)).det, (B * R₂.map ((↑) : ℤ → ℚ)).det] =
      fun j => ∑ σ, (((↑) : ℤ → ℚ) ∘ A) (j, σ) *
        (fun σ : Fin m → ν => (B.submatrix id σ).det) σ := by
    ext j
    fin_cases j <;> simp [A, R, detEqSubmatrix]
  rw [hvImpl]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  have hA : logHeight (((↑) : ℤ → ℚ) ∘ A) ≤ Real.log ((K ^ m : ℕ) : ℝ) := by
    refine logHeightLeTotalWeight_7 A (K ^ m) (Nat.one_le_pow _ _ hK) fun hGt_17 => ?_
    have hR : ∀ l i, |R hGt_17.1 l i| ≤ K := by
      rcases hGt_17 with ⟨j, σ⟩
      fin_cases j
      · exact h₁
      · exact h₂
    simp only [A, Finset.abs_prod]
    push_cast
    calc ∏ t, |R hGt_17.1 (hGt_17.2 t) t| ≤ ∏ _t : Fin m, (K : ℤ) := by
          gcongr with t
          exact hR _ _
      _ = (K : ℤ) ^ m := by simp
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] 
  push_cast at hA ⊢
  rw [Real.log_pow] at hA ⊢
  unfold logHeightSubmatrix
  linarith

private def matrixInProof_827 {ν : Type} [DecidableEq ν] {m : ℕ} (I : Fin m → ν) : Matrix ν (Fin m) ℤ :=
  Matrix.of fun l j => if l = I j then 1 else 0

private theorem submatrixIdentity_46 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ}
    (B : Matrix (Fin m) ν ℚ) (I : Fin m → ν) :
    B * (matrixInProof_827 I).map ((↑) : ℤ → ℚ) = B.submatrix id I := by
  ext a j
  simp [matrixInProof_827, mul_apply]

private def matrixInProof_633 {ν : Type} [Fintype ν] {m : ℕ} (e : ν ≃ Fin (card ν)) (i : ℕ) :
    Matrix ν (Fin m) ℤ :=
  Matrix.of fun l j => ((e l : ℕ) : ℤ) ^ (j : ℕ) * (i : ℤ) ^ (e l : ℕ)

private theorem sizeBound_6 (a j i n : ℕ) (ha : a ≤ n) (hj : j ≤ n) (hi : i ≤ n ^ 2) :
    a ^ j * i ^ a ≤ 2 ^ (3 * n ^ 2) := by
  have h₁ : a ^ j ≤ 2 ^ (n ^ 2) :=
    calc a ^ j ≤ (2 ^ a) ^ j := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (a * j) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hi' : i ≤ 2 ^ (2 * n) := by
    have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    calc i ≤ n ^ 2 := hi
      _ = n * n := sq n
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn hn
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  have h₂ : i ^ a ≤ 2 ^ (2 * n ^ 2) :=
    calc i ^ a ≤ (2 ^ (2 * n)) ^ a := Nat.pow_le_pow_left hi' _
      _ = 2 ^ (2 * n * a) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc a ^ j * i ^ a ≤ 2 ^ (n ^ 2) * 2 ^ (2 * n ^ 2) := Nat.mul_le_mul h₁ h₂
    _ = 2 ^ (3 * n ^ 2) := by rw [← pow_add]; ring_nf

private theorem matrixCard_10 {ν : Type} [Fintype ν] {m : ℕ} (hm : m ≤ card ν)
    (e : ν ≃ Fin (card ν)) (i : ℕ) (hi : i ≤ card ν ^ 2) (l : ν) (j : Fin m) :
    |matrixInProof_633 (m := m) e i l j| ≤ 2 ^ (3 * card ν ^ 2) := by
  have h := sizeBound_6 (e l) j i (card ν) (e l).2.le (j.2.le.trans hm) hi
  have h' : ((((e l : ℕ) ^ (j : ℕ) * i ^ (e l : ℕ) : ℕ)) : ℤ) ≤ ((2 ^ (3 * card ν ^ 2) : ℕ) : ℤ) :=
    by exact_mod_cast h
  simp only [matrixInProof_633, of_apply]
  rw [abs_of_nonneg (by positivity)]
  push_cast at h'
  exact h'

private theorem existsCardMatrix {ν : Type} [Fintype ν] {m : ℕ} (hPCImpl : MatrixLinearIndependentCondition_3)
    (e : ν ≃ Fin (card ν)) (p : ℕ) [Fact p.Prime] (hp : card ν ^ 2 < p)
    (B : Matrix (Fin m) ν ℚ) (I : Fin m → ν) (hI : (B.submatrix id I).det ≠ 0)
    (hint : ∀ a l, padicNorm p (((B.submatrix id I)⁻¹ * B) a l) ≤ 1) :
    ∃ i ≤ card ν ^ 2, (B * (matrixInProof_633 (m := m) e i).map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ a l, padicNorm p (((B * (matrixInProof_633 (m := m) e i).map ((↑) : ℤ → ℚ))⁻¹ * B) a l) ≤ 1 := by
  classical
  have hIsUnitEqIsUnitIffNeZero_4 : IsUnit (B.submatrix id I).det := isUnit_iff_ne_zero.mpr hI
  have hCIImpl : ∀ a b, ((B.submatrix id I)⁻¹ * B) a (I b) = if a = b then 1 else 0 := by
    intro a b
    have h : ((B.submatrix id I)⁻¹ * B).submatrix id I = 1 := by
      have : ((B.submatrix id I)⁻¹ * B).submatrix id I =
          (B.submatrix id I)⁻¹ * B.submatrix id I := by
        ext; simp [mul_apply]
      rw [this, nonsing_inv_mul _ hIsUnitEqIsUnitIffNeZero_4]
    simpa [one_apply] using congrFun (congrFun h a) b
  let C' : Matrix (Fin m) ν ℤ_[p] := Matrix.of fun a l =>
    ⟨((((B.submatrix id I)⁻¹ * B) a l : ℚ) : ℚ_[p]), by
      rw [Padic.eq_padicNorm]; exact_mod_cast hint a l⟩
  have hPadicInt_2 : ∀ a b, C' a (I b) = if a = b then 1 else 0 := by
    intro a b
    apply Subtype.ext
    change ((((B.submatrix id I)⁻¹ * B) a (I b) : ℚ) : ℚ_[p]) = _
    rw [hCIImpl]
    split_ifs <;> simp
  have hlinImpl : LinearIndependent (ZMod p) ((C'.map PadicInt.toZMod).submatrix id e.symm).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := congrFun hg (e (I b))
    simpa [row, hPadicInt_2, Finset.sum_apply, apply_ite] using this
  have hc : ∀ c : ℕ, 0 < c → c ≤ card ν ^ 2 → (c : ZMod p) ≠ 0 := by
    intro c hc0 hcnImpl h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hc0 h
    omega
  obtain ⟨i, hi, hdetImpl⟩ := hPCImpl (ZMod p) m (card ν) _ hlinImpl hc
  refine ⟨i, hi, ?_⟩
  let matrixMatrix_19 : Matrix ν (Fin m) ℚ := (matrixInProof_633 (m := m) e i).map ((↑) : ℤ → ℚ)
  let M' : Matrix (Fin m) (Fin m) ℤ_[p] := C' * (matrixInProof_633 (m := m) e i).map ((↑) : ℤ → ℤ_[p])
  have hEqInProof_34 : (C'.map PadicInt.toZMod).submatrix id e.symm * (Matrix.of fun (l : Fin (card ν))
      (j : Fin m) => ((l : ℕ) : ZMod p) ^ (j : ℕ) * (i : ZMod p) ^ (l : ℕ)) =
      M'.map PadicInt.toZMod := by
    simp only [M']
    rw [Matrix.map_mul]
    ext a j
    simp only [mul_apply, submatrix_apply, id, of_apply]
    refine Fintype.sum_equiv e.symm _ _ fun l => ?_
    simp [matrixInProof_633]
  have hunit : IsUnit M'.det := by
    have h0 : PadicInt.toZMod M'.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← hEqInProof_34]
      exact hdetImpl
    by_contra hnuImpl
    apply h0
    have hmem : M'.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).mpr hnuImpl
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  have hmapImpl : M'.map PadicInt.Coe.ringHom =
      ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p]) := by
    simp only [M']
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1
  have hSubmatrixDistinct : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).det ≠ 0 := by
    intro h
    have h1 : PadicInt.Coe.ringHom M'.det = 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmapImpl, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, h, map_zero]
    exact (hunit.map PadicInt.Coe.ringHom).ne_zero h1
  have placeInProof_29 : (B * matrixMatrix_19).det ≠ 0 := by
    rw [Matrix.mul_assoc, det_mul] at hSubmatrixDistinct
    exact right_ne_zero_of_mul hSubmatrixDistinct
  have hX : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B) = (B * matrixMatrix_19)⁻¹ * B := by
    rw [Matrix.mul_assoc, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hIsUnitEqIsUnitIffNeZero_4, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hIsUnitEqIsUnitIffNeZero_4]
  refine ⟨placeInProof_29, fun a l => ?_⟩
  rw [← hX]
  have hNu : IsUnit (((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p])).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hSubmatrixDistinct)
  have hXY : (((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B)).map
      (Rat.castHom ℚ_[p]) = (M'⁻¹ * C').map PadicInt.Coe.ringHom := by
    have h1 : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p]) *
        (((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B)).map (Rat.castHom ℚ_[p]) =
        ((B.submatrix id I)⁻¹ * B).map (Rat.castHom ℚ_[p]) := by
      rw [← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hSubmatrixDistinct)]
    have h2 : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p]) *
        (M'⁻¹ * C').map PadicInt.Coe.ringHom =
          ((B.submatrix id I)⁻¹ * B).map (Rat.castHom ℚ_[p]) := by
      rw [← hmapImpl, ← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ hunit]
      ext a l
      rfl
    rw [← nonsing_inv_mul_cancel_left _ ((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ *
      ((B.submatrix id I)⁻¹ * B)).map (Rat.castHom ℚ_[p])) hNu, h1, ← h2,
      nonsing_inv_mul_cancel_left _ _ hNu]
  have h3 := congrFun (congrFun hXY a) l
  simp only [map_apply] at h3
  have h4 : ‖((((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B)) a l : ℚ)) :
      ℚ_[p])‖ ≤ 1 := by
    have : (Rat.castHom ℚ_[p]) ((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ *
        ((B.submatrix id I)⁻¹ * B)) a l) = ((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ *
        ((B.submatrix id I)⁻¹ * B)) a l : ℚ_[p]) := rfl
    rw [← this, h3]
    exact PadicInt.norm_le_one _
  rw [Padic.eq_padicNorm] at h4
  exact_mod_cast h4

private theorem logLePow_114 (m n : ℕ) (hm : m ≤ n) :
    m * Real.log n + m * Real.log ((2 ^ (3 * n ^ 2) : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by
  have hMLeR_2 : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hLogLeAdd_2 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have hLogEqLogNatCastNonneg_19 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hLogEqLogPos_13 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have differentiableOnEqExp : Real.log ((2 ^ (3 * n ^ 2) : ℕ) : ℝ) = 3 * (n : ℝ) ^ 2 * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have t₁ : (m : ℝ) * Real.log n ≤ n * n := mul_le_mul hMLeR_2 hLogLeAdd_2 hLogEqLogNatCastNonneg_19 (Nat.cast_nonneg _)
  have t₂ : (m : ℝ) * (3 * (n : ℝ) ^ 2 * Real.log 2) ≤ n * (3 * (n : ℝ) ^ 2 * 1) :=
    mul_le_mul hMLeR_2 (by gcongr) (by positivity) (Nat.cast_nonneg _)
  rw [differentiableOnEqExp]
  nlinarith

theorem uniformPointsCard : GermCondition := by
  intro hPL uniformPoints_4 hPCImpl ν _ m B hB
  classical
  have hm : m ≤ card ν := by
    have := hB.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  choose I primesInProof_29 hIle using fun w : Option Nat.Primes =>
    uniformPoints_4 ℚ ν (Fin m) (PlaceDeterminants.surjectiveIffValuation w) (fun _ => 1) B (fun _ => one_ne_zero) hB
  have differentiableOnEqExp : ∀ w, matrixInProof_80 (fun _ : ν => (1 : ℚ)) B (I w) = B.submatrix id (I w) := by
    intro w
    ext a b
    simp [matrixInProof_80]
  have hOnePointDistinct : ∀ w, (B.submatrix id (I w)).det ≠ 0 := fun w => by simpa [differentiableOnEqExp] using primesInProof_29 w
  have hSubmatrixEqBy : ∀ w a l, elimPadicNorm w (((B.submatrix id (I w))⁻¹ * B) a l) ≤ 1 := by
    intro w a l
    have := hIle w a l
    simp only [differentiableOnEqExp, div_one] at this
    rwa [hPL.1] at this
  let e : ν ≃ Fin (card ν) := Fintype.equivFin ν
  let primesPrime_2 : ℕ → Option Nat.Primes := fun k => if h : k.Prime then some ⟨k, h⟩ else none
  let coord : Finset (Matrix ν (Fin m) ℤ) :=
    (Finset.range (card ν ^ 2 + 1)).image fun k => matrixInProof_827 (I (primesPrime_2 k))
  let power : Finset (Matrix ν (Fin m) ℤ) :=
    (Finset.range (card ν ^ 2 + 1)).image fun i => matrixInProof_633 e i
  have hbound : ∀ Q ∈ coord ∪ power, ∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2) := by
    intro Q hQ l i
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hQ
      simp only [matrixInProof_827, of_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      exact matrixCard_10 hm e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) l i
  have carrierInProof_15 : ∀ Q ∈ coord ∪ power, ∀ a l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) a l) ≤ logHeightSubmatrix B + 5 * card ν ^ 3 := by
    intro Q hQ a l
    rw [mulEqUpdateCol]
    have hupd : (Q.map ((↑) : ℤ → ℚ)).updateCol a (Pi.single l 1) =
        (Q.updateCol a (Pi.single l 1)).map ((↑) : ℤ → ℚ) := by
      ext l' j
      by_cases hj : j = a
      · subst hj
        by_cases hl : l' = l
        · subst hl
          simp
        · simp [hl]
      · simp [hj]
    rw [hupd]
    have hK : 1 ≤ 2 ^ (3 * card ν ^ 2) := Nat.one_le_two_pow
    refine (detLeLog B _ Q (2 ^ (3 * card ν ^ 2)) hK ?_ ?_).trans ?_
    · intro l' j
      by_cases hj : j = a
      · subst hj
        by_cases hl : l' = l
        · subst hl
          simp only [updateCol_self, Pi.single_eq_same, abs_one]
          exact_mod_cast hK
        · simp only [updateCol_self, Pi.single_apply, hl, ite_false, abs_zero]
          positivity
      · simp only [updateCol_ne hj]
        exact_mod_cast hbound Q hQ l' j
    · intro l' j
      exact_mod_cast hbound Q hQ l' j
    · have := logLePow_114 m (card ν) hm
      linarith
  refine ⟨(coord ∪ power).filter fun Q => (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0, ?_, ?_, ?_⟩
  · calc _ ≤ (coord ∪ power).card := Finset.card_filter_le _ _
      _ ≤ coord.card + power.card := Finset.card_union_le _ _
      _ ≤ (card ν ^ 2 + 1) + (card ν ^ 2 + 1) :=
          add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * card ν ^ 2 + 2 := by ring
  · intro Q hQ
    obtain ⟨hQ, hdetImpl⟩ := Finset.mem_filter.mp hQ
    exact ⟨hbound Q hQ, hdetImpl, carrierInProof_15 Q hQ⟩
  · have hcoord : ∀ k ≤ card ν ^ 2, ∃ Q ∈ (coord ∪ power).filter
        (fun Q => (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0),
        (∀ i l, elimPadicNorm (primesPrime_2 k) (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧
          (primesPrime_2 k = none → ∀ i, ∑ l, |Q l i| ≤ 1) := by
      intro k hk
      refine ⟨matrixInProof_827 (I (primesPrime_2 k)), Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩), ?_⟩, ?_, ?_⟩
      · rw [submatrixIdentity_46]
        exact hOnePointDistinct _
      · intro i l
        rw [submatrixIdentity_46]
        exact hSubmatrixEqBy _ i l
      · intro _ i
        simp only [matrixInProof_827, of_apply]
        rw [Finset.sum_congr rfl fun l _ => apply_ite (fun x : ℤ => |x|) _ _ _]
        simp
    intro w
    rcases w with _ | q
    · have := hcoord 0 (Nat.zero_le _)
      simpa [primesPrime_2, Nat.not_prime_zero] using this
    · by_cases hqnImpl : (q : ℕ) ≤ card ν ^ 2
      · have hw : primesPrime_2 q = some q := by
          simp only [primesPrime_2, q.2, dite_true]
          exact congrArg some (Subtype.ext rfl)
        have := hcoord q hqnImpl
        rw [hw] at this
        exact this
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        obtain ⟨i, hi, hdetImpl, hint⟩ := existsCardMatrix hPCImpl e (q : ℕ) (by omega) B (I (some q))
          (hOnePointDistinct _) fun a l => by
            have := hSubmatrixEqBy (some q) a l
            simp only [elimPadicNorm, Option.elim] at this
            exact_mod_cast this
        refine ⟨matrixInProof_633 e i, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩), hdetImpl⟩,
          fun a l => ?_, fun h => absurd h (by simp)⟩
        simp only [elimPadicNorm, Option.elim]
        exact_mod_cast hint a l

end Arithmetic.V.SharpForm
