import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix

section conjInProof_136
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem powMembership_74 (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem powMembership_79 (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem subIdentity_234 (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem castSmulEqZsmulZsmulMemMem (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem xIdentity_150 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (hfkImpl : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have rangeEqSub : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, hfkImpl x hx, sub_self]
      have oneLtLog : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have hRLeY : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have tj : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [hRLeY j, subIdentity_234, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (powMembership_79 Λ f hf h1 j x hx)
      have hUpdateEqUniv : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => oneLtLog j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at rangeEqSub
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left rangeEqSub
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [hUpdateEqUniv, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => tj j)
      have prodEqMul : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (castSmulEqZsmulZsmulMemMem Λ a m1) (castSmulEqZsmulZsmulMemMem Λ b prodEqMul)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem xIdentity_188 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have hPowIdentity_366 : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have t3Impl : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have weightInProof : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have hSubEqWeight : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ weightInProof
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at weightInProof hSubEqWeight
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at hSubEqWeight
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact t3Impl _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact t3Impl _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, subIdentity_234]
      have E3 : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, subIdentity_234, a2, subIdentity_234]
      have z := hPowIdentity_366 x
      rw [E3, E2, a1, h3 x hx, sub_self] at z
      have vAddRingChar : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, vAddRingChar, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w weightInProof)) (ih w' hSubEqWeight)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem xIdentity_142 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact xIdentity_150 Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have continuousLinearMapInProof := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (powMembership_74 Λ f hf 3) (powMembership_79 Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact xIdentity_188 Λ f sep hf h1 continuousLinearMapInProof
end conjInProof_136

section Mat
variable {n : ℕ}

def linearMapMulLeft_3 (A A' : FlipCondition n ℚ) : FlipCondition n ℚ →ₗ[ℚ] FlipCondition n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem mulIdentity_1507 (A A' Y : FlipCondition n ℚ) : linearMapMulLeft_3 A A' Y = A * (Y * A') := rfl

theorem powIdentity_1183 (A A' Y : FlipCondition n ℚ) (j : ℕ) : (linearMapMulLeft_3 A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (linearMapMulLeft_3 A A') j, Module.End.mul_apply, ih, mulIdentity_1507, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def addSubgroupInProof_62 (H : FlipCondition n ℚ) : AddSubgroup (FlipCondition n ℚ) where
  carrier := {Y | (∃ Z : FlipCondition n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem yEqZero_33 (H Y : FlipCondition n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ addSubgroupInProof_62 H) : Y = 0 := by
  ext i j
  obtain ⟨⟨SubalgebraAddBoundMatrixIdentityData, hZ0⟩, -⟩ := h 0
  have e0 : Y i j = (SubalgebraAddBoundMatrixIdentityData i j : ℚ) := by simpa using congrFun₂ hZ0 i j
  obtain ⟨⟨Z, hZImpl⟩, -⟩ := h (SubalgebraAddBoundMatrixIdentityData i j).natAbs
  have e1 : ((3 : ℚ) ^ (SubalgebraAddBoundMatrixIdentityData i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ hZImpl i j
  have h3 : ((3 : ℚ) ^ (SubalgebraAddBoundMatrixIdentityData i j).natAbs) ≠ 0 := by positivity
  have e2 : ((SubalgebraAddBoundMatrixIdentityData i j : ℤ) : ℚ) = (3 : ℚ) ^ (SubalgebraAddBoundMatrixIdentityData i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (SubalgebraAddBoundMatrixIdentityData i j).natAbs) ∣ SubalgebraAddBoundMatrixIdentityData i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem castInProof_46 (g g' b : FlipCondition n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : FlipCondition n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : FlipCondition n ℤ →+* FlipCondition n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have hABound_3 : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have hAdjoinIdentity_2 : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have hA3 : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have hcomImpl : Commute (ρ g) (ρ g') := hABound_3.trans hAdjoinIdentity_2.symm
  have hComputableGt_2 : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have hCommuteEqPowRight : Commute (ρ g') (ρ g ^ m) := hcomImpl.symm.pow_right m
  have hf : ∀ Y ∈ addSubgroupInProof_62 (ρ g ^ m), linearMapMulLeft_3 (ρ g) (ρ g') Y ∈ addSubgroupInProof_62 (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [mulIdentity_1507, map_mul, map_mul]⟩, hComputableGt_2.mul_left ((show Commute (ρ Z) _ from hY).mul_left hCommuteEqPowRight)⟩
  have hrel : ∀ Y ∈ addSubgroupInProof_62 (ρ g ^ m), (3 : ℚ)⁻¹ • (linearMapMulLeft_3 (ρ g) (ρ g') Y - Y) ∈ addSubgroupInProof_62 (ρ g ^ m) := by
    intro Y hY0Impl
    obtain ⟨⟨Z, rfl⟩, hY⟩ := hY0Impl
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), hABound_3, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [hA3]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have e3Impl : (3 : ℚ)⁻¹ • (linearMapMulLeft_3 (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [mulIdentity_1507, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, e3Impl⟩, ?_⟩
    have c1 : Commute (linearMapMulLeft_3 (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ addSubgroupInProof_62 (ρ g ^ m), (linearMapMulLeft_3 (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← hcomImpl.mul_pow, hABound_3, one_pow]
    rw [powIdentity_1183, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := xIdentity_142 (addSubgroupInProof_62 (ρ g ^ m)) (yEqZero_33 _) m hm (linearMapMulLeft_3 (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have hd0Impl : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ addSubgroupInProof_62 (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have hRangeNotMem : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hRangeNotMem]
  have fx := fix _ hW
  rw [mulIdentity_1507] at fx
  have c3Impl : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hAdjoinIdentity_2, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at c3Impl
  exact (smul_right_injective _ hd0Impl c3Impl).symm

theorem mulIdentity_961 (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem matrixEqMul_83 (φ : Module.Dual ℚ ℂ) (P : FlipCondition n ℚ) (e : FlipCondition n ℂ) : (InvariantKernel.matrixInProof_8 P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, InvariantKernel.matrixInProof_8, map_sum, mulIdentity_961]

theorem matrixEqMul_93 (φ : Module.Dual ℚ ℂ) (P : FlipCondition n ℚ) (e : FlipCondition n ℂ) : (e * InvariantKernel.matrixInProof_8 P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, InvariantKernel.matrixInProof_8, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, mulIdentity_961, mul_comm]

theorem mEqZero_7 (M : FlipCondition n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem matrixIdentity_1040 (A : FlipCondition n ℚ) (m : ℕ) (hA : ∀ X : FlipCondition n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : FlipCondition n ℂ) (he : e * InvariantKernel.matrixInProof_8 (A ^ m) = InvariantKernel.matrixInProof_8 (A ^ m) * e) : e * InvariantKernel.matrixInProof_8 A = InvariantKernel.matrixInProof_8 A * e := by
  refine sub_eq_zero.1 (mEqZero_7 _ fun φ => ?_)
  have h := congrArg (fun M : FlipCondition n ℂ => M.map φ) he
  simp only [matrixEqMul_83, matrixEqMul_93] at h
  have : (e * InvariantKernel.matrixInProof_8 A - InvariantKernel.matrixInProof_8 A * e).map φ = (e * InvariantKernel.matrixInProof_8 A).map φ - (InvariantKernel.matrixInProof_8 A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, matrixEqMul_83, matrixEqMul_93, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : LieLattice n} {S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {e G G' : FlipCondition n ℂ}

theorem matrixMulVecMulVecEq_3 (hH : PureShimura.L.MvPolynomialIsHomogeneousCondition L G) (h : G * G' = 1) (x y : MatrixMvPolynomialCondition n ℂ) :
    PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L (G *ᵥ x) (G *ᵥ y) = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L x y := by
  have k := hH.isKillingDistinct h
  calc PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * isKillingDistinct L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L x y := by rw [k]

theorem sMembership_39 (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : MatrixMvPolynomialCondition n ℂ) = G *ᵥ (y : MatrixMvPolynomialCondition n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : MatrixMvPolynomialCondition n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem hHFderivIdentity (hf : PureShimura.SpecialClosureComplexity.R.subalgebraValuationSubring L S e) (hH : PureShimura.L.MvPolynomialIsHomogeneousCondition L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : PureShimura.SpecialClosureComplexity.R.subalgebraValuationSubring L S (G * e * G') := by
  have hHImpl : PureShimura.L.MvPolynomialIsHomogeneousCondition L G' := hH.fderivIdentity h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have gg' : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ PureShimura.SpecialClosureComplexity.R.colIdentity L a b = PureShimura.SpecialClosureComplexity.R.colIdentity L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.colIdentity a b
  have hb' : ∀ a b, G' *ᵥ PureShimura.SpecialClosureComplexity.R.colIdentity L a b = PureShimura.SpecialClosureComplexity.R.colIdentity L (G' *ᵥ a) (G' *ᵥ b) := fun a b => hHImpl.colIdentity a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v hvImpl => by
    have := congrArg (G' *ᵥ ·) hvImpl; simp only [ev, gg'] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L ((G * e * G') *ᵥ a) b = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := matrixMulVecMulVecEq_3 hH h _ _
      _ = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.mulBoundInProof _ _
      _ = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (matrixMulVecMulVecEq_3 hH h _ _).symm
      _ = PureShimura.SpecialClosureComplexity.R.lamNeZero_2 L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b hb0Impl
    have fb := fix b hb0Impl
    rw [ev, hb', hf.colLeSpan _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc qIdentity => by
        show G *ᵥ PureShimura.SpecialClosureComplexity.R.colIdentity L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, gg', qIdentity]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def subgroupMemPts_2 (D : Dt) : Subgroup (memPts D.n) where
  carrier := {γ | PureShimura.L.MvPolynomialIsHomogeneousCondition D.L (PureShimura.L.idealIdentity ℂ γ) ∧ expSym 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [PureShimura.L.idealIdentityIdentity_2]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [PureShimura.L.idealIdentityEqOne]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.fderivIdentity (PureShimura.L.idealIdentityIdentity γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem subMembershipBound_11 (D : Dt) : D.subMembership 3 ≤ subgroupMemPts_2 D := by
  unfold Dt.subMembership
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => PureShimura.L.idealIdentityIdentity_3 hγ.1 x, hγ.2⟩

section Main
open PureShimura.L PureShimura.LT PureShimura.E.TraceCompCommExtIffMulVecTheory

theorem CardConditionSubmonoidEndCondition (dimInProof_2 : F.LieValuationPrimesCondition) : ValuationConditionLieCondition := by
  intro D U y h
  have s := PureShimura.SpecialClosureComplexity.R.integralBoundAevalIdentity dimInProof_2 h
  obtain ⟨T, -, a1, -⟩ := s.mulEqSubring
  refine ⟨PureShimura.SpecialClosureComplexity.R.valuationPrimesAevalIdentity h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [Dt.cenImpl, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (PureShimura.SpecialClosureComplexity.R.uLeAevalIdentity hx)
    · intro b hb
      simp only [Dt.cenImpl, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := PureShimura.SpecialClosureComplexity.R.submoduleLeW.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mvPolynomialIff_2.1 hω,
          ← Matrix.mulVec_mulVec, mulVecDotProductEq, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [mulVecDotProductEq, hx', neg_zero]
  have f := PureShimura.SpecialClosureComplexity.R.integralBoundIff_2.1 he
  have subalgebraInProof_46 : ∀ a, e *ᵥ a = a → a ∈ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, PureShimura.SpecialClosureComplexity.R.mulIff_9.2 f.mulBoundInProof, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ hspImpl => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.specIdentity_2 s (s.sub a (subalgebraInProof_46 a ha)) x).symm
  · by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.xEqZero_6 s hx fun b hb => by
      have := congrArg (· *ᵥ x) (hNeInProof b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.eeImpl c
      exact f.min V (fun a ha c hc qIdentity => by rw [f.arithmeticActionImpl s (s.sub a ha) qIdentity]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : FlipCondition D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => PureShimura.SpecialClosureComplexity.R.integralBoundMembership_2 τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U), PureShimura.SpecialClosureComplexity.R.colIdentity D.L a b ∈ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) := fun b hb => by
      have ha' := ha
      simp only [PureShimura.SpecialClosureComplexity.inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [mulVecDotProductEq]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.specIdentity_2 s N x).symm
  · obtain ⟨z, -, hz⟩ := f.cenImpl s (ω := InvariantKernel.matrixInProof_8 ω) (mvPolynomialMemProdGt (mvPolynomialIff_2.2 hω)) (PureShimura.SpecialClosureComplexity.R.matrixMemIntegralBound (mvPolynomialIff_2.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.gEqInl s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨hCoeffEqZero, hcg⟩ := subMembershipBound_11 D hγ
    have hG : InvariantKernel.matrixInProof_8 (SubgroupZModCondition.isAlgebraicIff γ.1) = idealIdentity ℂ γ := by ext i j; simp [InvariantKernel.matrixInProof_8, SubgroupZModCondition.isAlgebraicIff]
    have gi := idealIdentityIdentity (R := ℂ) γ
    have hS : ∀ a ∈ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U), idealIdentity ℂ γ *ᵥ a ∈ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) :=
      PureShimura.SpecialClosureComplexity.R.integralBoundBound fun a ha => by rw [← hG, PureShimura.SpecialClosureComplexity.R.matrixIdentity_62]; exact PureShimura.SpecialClosureComplexity.R.qParamIff (hspImpl a ha)
    have hS' := sMembership_39 hS gi.2
    have it : ∀ j : ℕ, PureShimura.SpecialClosureComplexity.R.subalgebraValuationSubring D.L (integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U)) (idealIdentity ℂ γ ^ j * e * idealIdentity ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := hHFderivIdentity ih hCoeffEqZero gi.1 gi.2 hS hS'
        rwa [show idealIdentity ℂ γ * (idealIdentity ℂ γ ^ j * e * idealIdentity ℂ γ⁻¹ ^ j) * idealIdentity ℂ γ⁻¹ =
          idealIdentity ℂ γ ^ (j + 1) * e * idealIdentity ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (idealIdentity ℂ γ), pow_succ (idealIdentity ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := idealIdentity ℂ γ with hGdef
    set G' := idealIdentity ℂ γ⁻¹ with bindInProof_10
    have hc : Commute G' G := gi.2.trans gi.1.symm
    have key : ∀ i m, G ^ i * e * G' ^ i = G ^ (i + m) * e * G' ^ (i + m) → e * G ^ m = G ^ m * e := by
      intro i m hm
      have c1 : G' ^ i * G ^ i = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have c2 : G' ^ m * G ^ m = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have e1 : e = G ^ m * e * G' ^ m := by
        have := congrArg (fun X => G' ^ i * X * G ^ i) hm
        rw [show G' ^ i * (G ^ i * e * G' ^ i) * G ^ i = (G' ^ i * G ^ i) * e * (G' ^ i * G ^ i) by
              simp only [Matrix.mul_assoc],
            show G' ^ i * (G ^ (i + m) * e * G' ^ (i + m)) * G ^ i =
              (G' ^ i * G ^ i) * G ^ m * e * G' ^ m * (G' ^ i * G ^ i) by
              rw [pow_add, add_comm i m, pow_add]; simp only [Matrix.mul_assoc],
            c1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      calc e * G ^ m = (G ^ m * e * G' ^ m) * G ^ m := by rw [← e1]
        _ = G ^ m * e * (G' ^ m * G ^ m) := by simp only [Matrix.mul_assoc]
        _ = G ^ m * e := by rw [c2, Matrix.mul_one]
    let u : ℕ → T := fun j => ⟨G ^ j * e * G' ^ j, (a1 _).2 (it j)⟩
    obtain ⟨i, j, hij, hExistsNeMapEqOfInfinite⟩ := Finite.exists_ne_map_eq_of_infinite u
    have hvImpl : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val hExistsNeMapEqOfInfinite
    obtain ⟨m, hm0, hme⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact hvImpl)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact hvImpl.symm)⟩
    have hSubEqMul_2 : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using hSubEqMul_2
    have hpowImpl : InvariantKernel.matrixInProof_8 (SubgroupZModCondition.isAlgebraicIff γ.1 ^ m) = InvariantKernel.matrixInProof_8 (SubgroupZModCondition.isAlgebraicIff γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := matrixIdentity_1040 (SubgroupZModCondition.isAlgebraicIff γ.1) m (fun X hX => castInProof_46 γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [hpowImpl, hG]; exact hme)
    rw [hG] at this ⊢
    exact this.symm
end Main

end PureShimura.GaloisRepresentations
