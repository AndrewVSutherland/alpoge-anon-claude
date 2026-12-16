module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition3
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HVHcong

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma zModEqOne_20 {ι : Type} [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : ArithmeticAbelianHeightsCondition_3 n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma matrixMapMul_5 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : ArithmeticAbelianHeightsCondition_3 n γ) (hδ : ArithmeticAbelianHeightsCondition_3 n δ) :
    ArithmeticAbelianHeightsCondition_3 n (γ * δ) := by
  rw [zModEqOne_20] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma fromBlocksInProof_6 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : ArithmeticAbelianHeightsCondition_3 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : ArithmeticAbelianHeightsCondition_3 2 D) : ArithmeticAbelianHeightsCondition_3 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma toBlocksIdentity_10 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocksIdentity_5 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocksIdentity_8 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrixIdentity_1099 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (matrixInProof_87 γ₂ τ).det) :
    matrixInProof_87 (γ₁ * γ₂) τ =
      matrixInProof_87 γ₁ (matrixInProof_64 γ₂ τ) * matrixInProof_87 γ₂ τ := by
  have hmapImpl : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := matrixInProof_64 γ₂ τ with hτ₂
  set Q₂ := matrixInProof_87 γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, matrixInProof_64, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hMatrixEqToBlocks : matrixInProof_87 γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have hToBlocksIdentity_3 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [matrixInProof_87, hmapImpl, toBlocksIdentity_5, toBlocksIdentity_8, hMatrixEqToBlocks, h2, h1, hToBlocksIdentity_3]
  noncomm_ring

private def arithmeticAbelianHeights_155 (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma toBlocksIdentity_6 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    toBlocksDet γ = arithmeticAbelianHeights_155 ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma mulIdentity_815 {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    arithmeticAbelianHeights_155 (a * b) = arithmeticAbelianHeights_155 a * arithmeticAbelianHeights_155 b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [arithmeticAbelianHeights_155, e, n]

private lemma toBlocksInProof {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 n γ) : ArithmeticAbelianHeightsCondition_3 n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma detEqOne_6 {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [zModEqOne_20] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma toBlocksIdentity_9 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := detEqOne_6 (toBlocksInProof h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have e4 : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [e4, h4] <;> simp

private lemma mulDivisibility_7 {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma mulIdentity_831 {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : ArithmeticAbelianHeightsCondition_3 2 γ) (hδ : ArithmeticAbelianHeightsCondition_3 2 δ) :
    toBlocksDet (γ * δ) = toBlocksDet γ * toBlocksDet δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have hzeroImpl : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast mulDivisibility_7 hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have hdetImpl : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [hdetImpl, hdetImpl, hdetImpl, toBlocksIdentity_10, Matrix.map_add _ Int.cast_add, hzeroImpl, zero_add, hmul,
      det_mul]
  rw [toBlocksIdentity_6, toBlocksIdentity_6, toBlocksIdentity_6, key,
    mulIdentity_815 (toBlocksIdentity_9 hγ) (toBlocksIdentity_9 hδ)]

private lemma oneIdentity_119 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 4 γ) : toBlocksDet γ = 1 := by
  rw [toBlocksIdentity_6, detEqOne_6 (toBlocksInProof h)]
  simp [arithmeticAbelianHeights_155]

private lemma dvdTransNatCastDvdNatCast {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : ArithmeticAbelianHeightsCondition_3 m γ) : ArithmeticAbelianHeightsCondition_3 n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma matrixMapMul_6 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : ArithmeticAbelianHeightsCondition_3 2 U) : ArithmeticAbelianHeightsCondition_3 2 (U⁻¹)ᵀ := by
  rw [zModEqOne_20] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma symplecticGroupMembership_9 {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : MatrixIsSymmCondition_7 δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ ArithmeticAbelianHeightsCondition_3 2 δ := by
  have h1 : ArithmeticAbelianHeightsCondition_3 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, hU2Impl, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      fromBlocksInProof_6 h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      fromBlocksInProof_6 h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      fromBlocksInProof_6 hU2Impl h0 h0 (matrixMapMul_6 hU hU2Impl)⟩

private lemma siegelEqMatrix_2 (hT : MatrixIsSymmCondition_6)
    (hL : MatrixIsSymmCondition_5) (hU : MatrixIsUnitCondition_3)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : MatrixIsSymmCondition_7 δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ, ExpMatrixCondition δ τ s ∧
      s ^ 2 = toBlocksDet δ * (matrixInProof_87 δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hdetImpl, hU2Impl, rfl⟩
  · obtain ⟨τ, hτ, s, hs, hvImpl⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hvImpl, toBlocksIdentity_6, toBlocks_fromBlocks₂₂, det_one]
    simp [arithmeticAbelianHeights_155]
  · obtain ⟨τ, hτ, s, hs, hvImpl⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hvImpl, toBlocksIdentity_6, toBlocks_fromBlocks₂₂, det_one]
    simp [arithmeticAbelianHeights_155]
  · obtain ⟨τ, hτ, s, hs, hvImpl⟩ := hU g U hdetImpl hU2Impl
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hvImpl, toBlocksIdentity_6, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ hdetImpl, det_one]
    congr 1
    rcases Int.isUnit_iff.1 hdetImpl with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [arithmeticAbelianHeights_155]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [arithmeticAbelianHeights_155, n]

private lemma siegelMatrix_2 (g : ℕ) : SiegelImpl (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem matrixSiegel_6 : ArithmeticAbelianHeightsCondition_127 := by
  intro hC hAnalyticAtLeMax leMaxRight hT hL hU g
  have hMatrix_6 : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, MatrixIsSymmCondition_7 δ →
      ∀ τ, SiegelImpl τ → ∀ s, ExpMatrixCondition δ τ s →
        s ^ 2 = toBlocksDet δ * (matrixInProof_87 δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨hspImpl, h2⟩ := symplecticGroupMembership_9 hδ
    obtain ⟨c, hc⟩ := hC g δ hspImpl h2
    obtain ⟨τ₀, isSymmInProof_32, s₀, hs₀, hvImpl⟩ := siegelEqMatrix_2 hT hL hU hδ
    have hdet0 : (matrixInProof_87 δ τ₀).det ≠ 0 :=
      (castToBlocks_2 g δ hspImpl τ₀ isSymmInProof_32).1.ne_zero
    have hc0 : c = toBlocksDet δ := by
      have h := hc τ₀ isSymmInProof_32 s₀ hs₀
      rw [hvImpl] at h
      exact (mul_right_cancel₀ hdet0 h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      MatrixIsSymmCondition_7 δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ ArithmeticAbelianHeightsCondition_3 2 δ ∧
        ∀ τ, SiegelImpl τ → ∀ s, ExpMatrixCondition δ τ s →
          s ^ 2 = toBlocksDet δ * (matrixInProof_87 δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : MatrixIsSymmCondition_7 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(symplecticGroupMembership_9 h1).1, (symplecticGroupMembership_9 h1).2, hMatrix_6 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨hToBlocks_6, hy2, hyQ⟩ := ih
      obtain ⟨hToBlocks_7, hx2⟩ := symplecticGroupMembership_9 hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem hToBlocks_7 hToBlocks_6
      have hxy2 : ArithmeticAbelianHeightsCondition_3 2 (x * y) := matrixMapMul_5 hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨hAbsLeIdentity_3, hHySIdentity, -⟩ := castToBlocks_2 g y hToBlocks_6 τ hτ
      have hyuImpl : IsUnit (matrixInProof_87 y τ).det := hAbsLeIdentity_3
      have hyS : SiegelImpl (matrixInProof_64 y τ) := hHySIdentity
      obtain ⟨s₂, -, hs₂⟩ := sDistinct_3 hToBlocks_6 hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := sDistinct_3 hToBlocks_7 hx2 hyS
      have h12 := hAnalyticAtLeMax g x y hToBlocks_7 hToBlocks_6 τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, hMatrix_6 x hx _ hyS s₁ hs₁, hyQ τ hτ s₂ hs₂, matrixIdentity_1099 x y τ hyuImpl,
        det_mul, mulIdentity_831 hx2 hy2]
      ring
  intro γ hγ h4
  have h2 : ArithmeticAbelianHeightsCondition_3 2 γ := dvdTransNatCastDvdNatCast (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (leMaxRight g γ hγ h2)
  have hτ := siegelMatrix_2 g
  obtain ⟨s, -, hs⟩ := sDistinct_3 hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, oneIdentity_119 h4, one_mul]

end Arithmetic.AbelianHeights
