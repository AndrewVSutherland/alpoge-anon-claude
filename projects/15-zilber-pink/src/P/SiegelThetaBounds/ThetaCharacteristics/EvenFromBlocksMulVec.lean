import P.SiegelThetaBounds.ThetaCharacteristics.EvenQuotientGroup

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.hPowIdentity_8
open Matrix SiegelModularVarieties.GaloisOrbitLemmas
variable {g : ℕ}

lemma lDivisibility {l : ℤ} {d : LtImpl g} (H : ∀ n, l ∣ aevalIdentity_2 n d) (i : idealMvPowerSeries_2 g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [aevalIdentity_2, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [aevalIdentity_2, J, fromBlocks_mulVec, neg_mulVec] using this
lemma matrixIff {N : ℕ} {A B : matrixSymplecticGroup g ℤ} : CoreCondition N A B ↔ ∃ C : matrixSymplecticGroup g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : LtImpl g → F}

def W (ζ : ℤ → F) (u : LtImpl g → F) (x c : LtImpl g) : F := ζ (aevalIdentity_2 x c) * u (c + x)
def PrImpl (l : ℤ) (ζ : ℤ → F) (u : LtImpl g → F) (x x' : LtImpl g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma valueNeZero_645 (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) (x : LtImpl g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (isUnitInProof_23 S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma PrImpl.reflImpl (x : LtImpl g) : PrImpl l ζ u x x 1 := fun _ => (one_mul _).symm
lemma PrImpl.trans {x y z : LtImpl g} {α β : F} (h1 : PrImpl l ζ u x y α) (h2 : PrImpl l ζ u y z β) :
    PrImpl l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma PrImpl.toPIdentity (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) {x y : LtImpl g} {α β : F} (h1 : PrImpl l ζ u x y α)
    (h2 : PrImpl l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := valueNeZero_645 S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma PrImpl.evalIffFilter (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) {x y : LtImpl g} {α : F} (h1 : PrImpl l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := valueNeZero_645 S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma aevalIdentity_607 (S : EvenAevalIdentityValuationData (2 * l) ζ u) (x y a b c s : LtImpl g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : idealMvPowerSeries_2 g → Fin 2, ζ (16 * l ^ 2 * S.cardEqSum.choose m - 4 * l ^ 2 * aevalIdentity_2 s (relIndexIdentity m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • relIndexIdentity m)) * W ζ u y (l • (s - b - (2 : ℤ) • relIndexIdentity m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • relIndexIdentity m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m))) := by
  have R := S.cardEqSum.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (aevalIdentity_2 (x + y) (l • a)) * ζ (aevalIdentity_2 (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • relIndexIdentity m = l • (a - s + (2 : ℤ) • relIndexIdentity m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • relIndexIdentity m = -(l • (s - b - (2 : ℤ) • relIndexIdentity m) + y) := by module
  have e3Impl : l • c + (-(l • s) - x) + (2 * l) • relIndexIdentity m = -(l • (s - c - (2 : ℤ) • relIndexIdentity m) + x) := by module
  have e4 : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • relIndexIdentity m =
    -(l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m) + x) := by module
  rw [e1, e2, e3Impl, e4, S.even, S.even, S.even]
  have z : ζ (aevalIdentity_2 (x + y) (l • a)) * ζ (aevalIdentity_2 (x - y) (l • b)) * 
      ζ (4 * (2 * l) ^ 2 * S.cardEqSum.choose m + 2 * (2 * l) * aevalIdentity_2 (-(l • s) - x) (relIndexIdentity m)) =
      ζ (16 * l ^ 2 * S.cardEqSum.choose m - 4 * l ^ 2 * aevalIdentity_2 s (relIndexIdentity m)) * ζ (aevalIdentity_2 y (l • (a - s + (2 : ℤ) • relIndexIdentity m))) *
        ζ (aevalIdentity_2 y (l • (s - b - (2 : ℤ) • relIndexIdentity m))) * ζ (aevalIdentity_2 x (l • (s - c - (2 : ℤ) • relIndexIdentity m))) *
          ζ (aevalIdentity_2 x (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m))) := by
    simp only [← S.addLePow_4]; congr 1
    simp only [aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_20, aevalIdentityIdentity_44, aevalIdentityIdentity_40, aevalIdentityIdentity_9, aevalIdentityIdentity_13]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • relIndexIdentity m) + y) * u (l • (s - b - (2 : ℤ) • relIndexIdentity m) + y) *
    u (l • (s - c - (2 : ℤ) • relIndexIdentity m) + x) * u (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m) + x)) * z

lemma PrImpl.add (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : LtImpl g} {α β : F}
    (hx : PrImpl l ζ u x x' α) (hy : PrImpl l ζ u y y' β) (a b : LtImpl g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : LtImpl g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := aevalIdentity_607 S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (aevalIdentity_607 S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma aevalIdentity_444 (S : EvenAevalIdentityValuationData (2 * l) ζ u) (x n : LtImpl g) : PrImpl l ζ u (x + (16 * l) • n) x (ζ (16 * l * aevalIdentity_2 n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, matrixIdentity_160 S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.addLePow_4, ← S.addLePow_4]
  congr 1
  refine mulOneMatrixIdentityEq S (aevalIdentity_2 n c) ?_
  simp only [aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_9, aevalIdentityIdentity_13]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : EvenAevalIdentityValuationData (2 * L) ζ u) (H : subgroupInProof_19 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : SubgroupCondition L ζ)
    {x x' : LtImpl g} {κ : F} (hx : PrImpl L ζ u x x' κ) (i : idealMvPowerSeries_2 g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨realInProof_50, h1⟩ : ∃ realInProof_50, PrImpl L ζ u d 0 realInProof_50 := by
    obtain ⟨a, ha⟩ := valueNeZero_645 S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (PrImpl.reflImpl x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, PrImpl L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := valueNeZero_645 S H (y - d)
    refine ⟨realInProof_50 ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (PrImpl.reflImpl y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have valueNeZero_2 : μ 0 ≠ 0 := (hμ 0).evalIffFilter S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := valueNeZero_645 S H (y + z)
    obtain ⟨b, hb⟩ := valueNeZero_645 S H (y - z)
    have := (hμ y).add S H h2 (PrImpl.reflImpl z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : LtImpl g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have prodEqMul := pow_ne_zero 2 valueNeZero_2
  have hAddEqMul_8 : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have q1Impl := q a a
    have q2Impl := q b b
    have q3Impl := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at q1Impl q2Impl
    rw [e1, e2, hχ] at q3Impl
    refine mul_left_cancel₀ (mul_ne_zero prodEqMul prodEqMul) ?_
    linear_combination (-(μ 0 ^ 2)) * q3Impl + (μ (b + b) * μ 0) * q1Impl + (μ 0 ^ 2 * χ a) * q2Impl
  have hYIdentity : χ 0 = 1 := mul_left_cancel₀ prodEqMul (by rw [mul_one]; exact (hχ 0).symm)
  have hPowIdentity_809 : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [hYIdentity]
    | succ j ih => rw [pow_succ, ← ih, ← hAddEqMul_8]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : LtImpl g → F, ∀ y, PrImpl L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using PrImpl.reflImpl y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, hAddEqMul_8, hAddEqMul_8, hYIdentity]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have hAevalIdentityIdentity_15 : ∀ y, ν y = ζ (16 * L * aevalIdentity_2 d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.toPIdentity S H (aevalIdentity_444 S y d)
  refine lDivisibility (fun n => ?_) i
  have a1 := (hν n).2
  rw [hAevalIdentityIdentity_15, hAevalIdentityIdentity_15, ← hPowIdentity_809, cast, aevalIdentityEqZero_4, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * aevalIdentity_2 n d) * μ 0 := by
    have p1 := aevalIdentity_444 S 0 n
    rw [zero_add, aevalIdentityEqZero_4, mul_zero, S.z0] at p1
    have p2 := aevalIdentity_444 S d n
    have p3Impl := hμ 0
    rw [zero_add] at p3Impl
    rw [add_comm] at p2
    exact ((hμ _).trans p1).toPIdentity S H (p2.trans p3Impl)
  have a3 : ζ (16 * L * aevalIdentity_2 n d) ^ 2 = ζ (16 * L * aevalIdentity_2 d n) ^ 2 := by
    refine mul_left_cancel₀ prodEqMul ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have a4Impl : ζ (32 * L * (2 * aevalIdentity_2 n d)) = 1 := by
    have e : (32 * L * (2 * aevalIdentity_2 n d) : ℤ) = (4 : ℕ) * (16 * L * aevalIdentity_2 n d) := by push_cast; ring
    have z := mulEqOne_39 S (16 * L * aevalIdentity_2 n d)
    rw [← mul_neg, ← aevalIdentityIdentity_26] at z
    rw [e, mulEqPow_5 S]
    calc _ = ζ (16 * L * aevalIdentity_2 n d) ^ 2 * ζ (16 * L * aevalIdentity_2 n d) ^ 2 := by ring
      _ = (ζ (16 * L * aevalIdentity_2 n d) * ζ (16 * L * aevalIdentity_2 d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ a4Impl)

lemma evenMulSuccSelfLinearCombination (L : ℕ) (hL : Odd L) (S : EvenAevalIdentityValuationData (2 * L) ζ u) (H : subgroupInProof_19 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : SubgroupCondition L ζ)
    {A B : matrixSymplecticGroup g ℤ} (hA : CoreCondition 32 A 1) (hB : CoreCondition 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    CoreCondition L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : matrixSymplecticGroup g ℤ}, CoreCondition 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := matrixIff.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, matrixIdentity_160 S, W]
    congr 1
    refine mulOneMatrixIdentityEq S (L * aevalIdentity_2 x c - L * aevalIdentity_2 (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_9, aevalIdentityIdentity_13, aevalIdentityEqZero_9, aevalIdentityIdentity_26 x c]
    linear_combination (-(32 * L * aevalIdentity_2 x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have hIsCoprimeEqPowRight : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact hIsCoprimeEqPowRight.dvd_of_dvd_mul_left this
end inj

end SiegelModularVarieties.hPowIdentity_8
