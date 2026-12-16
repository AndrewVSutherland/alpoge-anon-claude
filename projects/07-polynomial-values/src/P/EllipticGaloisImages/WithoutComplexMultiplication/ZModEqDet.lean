module

public import P.EllipticGaloisImages.WithoutComplexMultiplication.ZModDetCondition
public import P.EllipticGaloisImages.WithoutComplexMultiplication.AddLePiFinset
public import P.EllipticGaloisImages.WithoutComplexMultiplication.MEqAdd
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped UpperHalfPlane

namespace NcardVolumeCondition

private theorem zModDistinct_11 {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hdisc : A.trace ^ 2 < 4 * l) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro h
  have e : ∀ i j, ((A i j : ℤ) : ZMod p) = (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) i j :=
    fun i j => by rw [← h, Matrix.map_apply]
  have mulIdentity_22 := e 0 0
  have hPermIdentity := e 0 1
  have subNeZero := e 1 0
  have e11 := e 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero] at mulIdentity_22 hPermIdentity subNeZero e11
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hPermIdentity
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp subNeZero
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).mp
    (by push_cast; rw [mulIdentity_22, e11, sub_self])
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two] at hdisc
  have hkeyImpl : 4 * (l : ℤ) - (A 0 0 + A 1 1) ^ 2 = (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by
    rw [← hA]
    linear_combination (-(A 0 0 - A 1 1) - p * w) * hw - 4 * A 1 0 * hu - 4 * p * u * hu'
  have hl' : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hl
  have hpos : 0 < (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by rw [← hkeyImpl]; linarith
  have hp2 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  have hm : 1 ≤ -(w ^ 2) - 4 * u * u' := by
    have := pos_of_mul_pos_right hpos hp2.le
    omega
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

theorem zModEqDet_2 {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hlpImpl : 16 * l ^ 2 < 3 * p) {A₁ A₂ Y : Matrix (Fin 2) (Fin 2) ℤ} (hA₁ : A₁.det = l)
    (hdisc : A₁.trace ^ 2 < 4 * l) {τ₁ τ₂ : ℍ} (hτ : NullCondition A₁ τ₁ τ₁) (hY : NullCondition Y τ₁ τ₂)
    (isUnitDet_26 : 3 * Y.det ≤ 4 * l)
    (hMulEqTrace : Y * A₁ = A₂ * Y) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hpEq : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, NullCondition X₀ τ₁ τ₂ ∧
      (∃ c : ZMod p, c ≠ 0 ∧ X₀.map ((↑) : ℤ → ZMod p) = c • ψ) ∧
      3 * X₀.det ≤ 16 * l ^ 2 * p := by
  classical
  have := Fact.mk hp
  have hl : (1 : ℤ) ≤ l := by
    have : (0 : ℤ) < 4 * l := lt_of_le_of_lt (sq_nonneg _) hdisc
    omega
  have hModLtIdentity : (16 * (l : ℤ) ^ 2) < 3 * p := by exact_mod_cast hlpImpl
  have hPowEqPowPos : 0 < Y.det := hY.1
  have hDetIdentity_4 : Y.det < p := by nlinarith
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map ((↑) : ℤ → ZMod p) = M.map (↑) * N.map (↑) := fun M N => by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod p))
  have hdetImpl : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.map ((↑) : ℤ → ZMod p)).det = ((M.det : ℤ) : ZMod p) := fun M => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have hltInProof : 4 * l < p ^ 2 := by
    have h1 : 1 ≤ l := by exact_mod_cast hl
    have h6Impl : 6 ≤ p := by nlinarith
    nlinarith
  have hs : ∀ s : ZMod p, A₁.map ((↑) : ℤ → ZMod p) ≠ s • 1 :=
    zModDistinct_11 hp hltInProof hA₁ hdisc
  set Yb := Y.map ((↑) : ℤ → ZMod p) with hYbEqLam
  set IsOpenIsConnectedCondition_4 := A₁.map ((↑) : ℤ → ZMod p) with zMod_295
  set InjectiveCardCondition_2 := A₂.map ((↑) : ℤ → ZMod p) with hPowEqBy_223
  have hIsUnitEqBy_7 : IsUnit Yb.det := by
    rw [isUnit_iff_ne_zero, hYbEqLam, hdetImpl]
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have := Int.le_of_dvd hPowEqPowPos hd
    omega
  have hMulIdentity_314 : Yb * IsOpenIsConnectedCondition_4 = InjectiveCardCondition_2 * Yb := by rw [hYbEqLam, zMod_295, hPowEqBy_223, ← hmul, ← hmul, hMulEqTrace]
  obtain ⟨N, hN⟩ : ∃ N, N = Yb⁻¹ * ψ := ⟨_, rfl⟩
  have hTraceIdentity : Yb * N = ψ := by
    rw [hN, ← mul_assoc, Matrix.mul_nonsing_inv _ hIsUnitEqBy_7, one_mul]
  have hcomm : Commute N IsOpenIsConnectedCondition_4 := by
    have e : Yb * (N * IsOpenIsConnectedCondition_4) = Yb * (IsOpenIsConnectedCondition_4 * N) := by
      calc Yb * (N * IsOpenIsConnectedCondition_4) = (Yb * N) * IsOpenIsConnectedCondition_4 := (mul_assoc _ _ _).symm
        _ = InjectiveCardCondition_2 * (Yb * N) := by rw [hTraceIdentity, hpEq]
        _ = (InjectiveCardCondition_2 * Yb) * N := (mul_assoc _ _ _).symm
        _ = (Yb * IsOpenIsConnectedCondition_4) * N := by rw [hMulIdentity_314]
        _ = Yb * (IsOpenIsConnectedCondition_4 * N) := mul_assoc _ _ _
    have e' := congrArg (Yb⁻¹ * ·) e
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hIsUnitEqBy_7, one_mul] at e'
    exact e'
  obtain ⟨a₀, b₀, hab⟩ := Matrix.mEqAdd_2 hs hcomm
  have hNeInProof : ¬(a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h0, h1⟩
    apply hψ
    rw [← hTraceIdentity, hab, h0, h1]
    simp
  set v : Fin 2 → ℤ := ![(a₀.val : ℤ), (b₀.val : ℤ)] with gramSchmidtNormedInProof_2
  have hcast : ∀ c : ZMod p, (((c.val : ℤ)) : ZMod p) = c := fun c => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hvImpl : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1) := by
    rintro ⟨h0, h1⟩
    apply hNeInProof
    have e0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    simp only [gramSchmidtNormedInProof_2, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] at e0 e1
    exact ⟨e0, e1⟩
  set s := Nat.sqrt p with hs_defImpl
  have hspImpl : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hs2Impl : s * s ≤ p := Nat.sqrt_le p
  have hslt : s < p := Nat.sqrt_lt_self hp.one_lt
  have hcountImpl := Int.addLePiFinset hp v (fun _ => s)
  obtain ⟨x, hx⟩ : (Finset.filter (fun x : Fin 2 → ℤ => x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0)
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(s : ℤ)) s)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    simp only [h0, zero_add, mul_one] at hcountImpl
    omega
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨prodMulDistribHprod, hx0, hxv⟩ := hx
  obtain ⟨k, hk⟩ := (Int.mulIff_41 hp hvImpl x).mpr hxv
  have hLogLeZ_2 : ∀ i, (x i : ZMod p) = (k : ZMod p) * ((v i : ℤ) : ZMod p) := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hk i)
    push_cast at this
    exact sub_eq_zero.mp this
  have hk0Impl : (x 0 : ZMod p) = (k : ZMod p) * a₀ := by
    rw [hLogLeZ_2 0]; simp [gramSchmidtNormedInProof_2]
  have hk1Impl : (x 1 : ZMod p) = (k : ZMod p) * b₀ := by
    rw [hLogLeZ_2 1]; simp [gramSchmidtNormedInProof_2]
  have habs : ∀ i, |x i| ≤ s := fun i => abs_le.mpr (Finset.mem_Icc.mp (prodMulDistribHprod i))
  have hKNeIdeal : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hx0
    ext i
    have hi : (x i : ZMod p) = 0 := by rw [hLogLeZ_2 i, h0, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt (habs i) (by exact_mod_cast hslt))
  set a := x 0 with mvPowerSeriesSlice
  set b := x 1 with hcposInProof_3
  have hsq : ∀ i, x i ^ 2 ≤ p := fun i => by
    have h1 := abs_le.mp (habs i)
    have h2 : ((s * s : ℕ) : ℤ) ≤ p := by exact_mod_cast hs2Impl
    push_cast at h2
    nlinarith [h1.1, h1.2]
  have ha2Impl : a ^ 2 ≤ p := hsq 0
  have hb2 : b ^ 2 ≤ p := hsq 1
  have hAlgebraMapNeHv : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  set M : Matrix (Fin 2) (Fin 2) ℤ := a • 1 + b • A₁ with hM
  set t := A₁.trace with ht
  have hMatrixDistinct : ∀ i j, M i j = (if i = j then a else 0) + b * A₁ i j := fun i j => by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> ring
  have hSin_2 : M 0 0 = a + b * A₁ 0 0 := by rw [hMatrixDistinct]; simp
  have maxInProof_113 : M 0 1 = b * A₁ 0 1 := by rw [hMatrixDistinct]; simp
  have hPowEqPowLePowLeft_9 : M 1 0 = b * A₁ 1 0 := by rw [hMatrixDistinct]; simp
  have hSin : M 1 1 = a + b * A₁ 1 1 := by rw [hMatrixDistinct]; simp
  have hDiagonalEqDet : M.det = a ^ 2 + a * b * t + b ^ 2 * l := by
    rw [← hA₁, ht, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, hSin_2, maxInProof_113,
      hPowEqPowLePowLeft_9, hSin]
    ring
  have hidImpl : 4 * (a ^ 2 + a * b * t + b ^ 2 * l) =
      (2 * a + b * t) ^ 2 + b ^ 2 * (4 * l - t ^ 2) := by
    ring
  have hQPos : 0 < M.det := by
    rw [hDiagonalEqDet]
    by_cases hb0Impl : b = 0
    · have ha0 : a ≠ 0 := hAlgebraMapNeHv.resolve_right (not_not.mpr hb0Impl)
      rw [hb0Impl]
      have : 0 < a ^ 2 := by positivity
      linarith
    · have h1 : 0 < b ^ 2 * (4 * l - t ^ 2) := mul_pos (by positivity) (sub_pos.mpr hdisc)
      have h2 : 0 ≤ (2 * a + b * t) ^ 2 := sq_nonneg _
      linarith
  have hleInProof : M.det ≤ 4 * l * p := by
    rw [hDiagonalEqDet]
    have h0 : 4 * (a * b * t) ≤ 4 * a ^ 2 + b ^ 2 * t ^ 2 := by
      have e : (2 * a - b * t) ^ 2 = 4 * a ^ 2 - 4 * (a * b * t) + b ^ 2 * t ^ 2 := by ring
      linarith [sq_nonneg (2 * a - b * t)]
    have h1 : b ^ 2 * t ^ 2 ≤ b ^ 2 * (4 * l) := mul_le_mul_of_nonneg_left hdisc.le (sq_nonneg b)
    have h2 : b ^ 2 * (l : ℤ) ≤ p * l := mul_le_mul_of_nonneg_right hb2 (by positivity)
    have h3 : (p : ℤ) ≤ p * l := le_mul_of_one_le_right (by positivity) hl
    linarith
  refine ⟨Y * M, ⟨?_, ?_⟩, ⟨(k : ZMod p), hKNeIdeal, ?_⟩, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos hPowEqPowPos hQPos
  · obtain ⟨-, hOneIdentity_12⟩ := hY
    obtain ⟨-, hτ2⟩ := hτ
    have hX : ∀ i j, (Y * M) i j = Y i 0 * M 0 j + Y i 1 * M 1 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hX, hX, hX, hX, hSin_2, maxInProof_113, hPowEqPowLePowLeft_9, hSin]
    push_cast
    linear_combination ((b : ℂ) * A₁ 1 0 * τ₁ + (a + b * A₁ 1 1)) * hOneIdentity_12 +
      (b : ℂ) * (Y 0 0 - Y 1 0 * τ₂) * hτ2
  · have hMb : M.map ((↑) : ℤ → ZMod p) = (k : ZMod p) • N := by
      rw [hab]
      ext i j
      rw [Matrix.map_apply, hMatrixDistinct, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, zMod_295, Matrix.map_apply]
      push_cast
      rw [hk0Impl, hk1Impl]
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    rw [hmul, hMb, Matrix.mul_smul, hTraceIdentity]
  · rw [Matrix.det_mul]
    calc 3 * (Y.det * M.det) = 3 * Y.det * M.det := by ring
      _ ≤ 4 * l * M.det := mul_le_mul_of_nonneg_right isUnitDet_26 hQPos.le
      _ ≤ 4 * l * (4 * l * p) := mul_le_mul_of_nonneg_left hleInProof (by positivity)
      _ = 16 * l ^ 2 * p := by ring

end NcardVolumeCondition
