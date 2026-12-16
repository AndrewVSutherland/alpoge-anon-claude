import Mathlib
import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false

namespace TorsionPoints.P.AddSubmonoidOneCondition_2
open TorsionPoints Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sumIdentity_107 {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (adjoinEqA ℝ a * L.j = L'.j * adjoinEqA ℝ a ∧ ∀ s ∈ Δ, adjoinEqA subringZMod a * L.ρ s = L'.ρ s * adjoinEqA subringZMod a) := Iff.rfl

theorem botIffMul {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ adjoinEqA ℝ a * L.j = L'.j * adjoinEqA ℝ a := by
  rw [sumIdentity_107]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem matrixIdentity_545 {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : adjoinEqA R (n • a) = n • adjoinEqA R a := by
  ext; simp

theorem singleIdentity_12 {R : Type} [Ring R] : adjoinEqA R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixZModMembership (L : EvenAevalIdentityValuationData Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem xEqY_99 {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem xEqY_69 (torsionPoints_4 : EvalDetLogCondition) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n subringZMod) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (torsionPoints_4.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem aIdentity_148 (torsionPoints_4 : EvalDetLogCondition) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n subringZMod) (h : adjoinEqA subringZMod a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => torsionPoints_4.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [adjoinEqA, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem hcardHT_2 (torsionPoints_4 : EvalDetLogCondition) (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ) (hI : CardSubringZModCondition L L') (hN : SubSubmoduleCondition L' L') : SubSubmoduleCondition L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have hValueNonneg : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • adjoinEqA ℚ T') * adjoinEqA ℚ T = 1 := by
      rw [Matrix.smul_mul, ← mulIdentity_14, hT', matrixIdentity_545, singleIdentity_12, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ hValueNonneg, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← mulIdentity_14] at h2
    have h3 : adjoinEqA ℚ (T * T') = adjoinEqA ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [matrixIdentity_545, singleIdentity_12, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ hValueNonneg, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [adjoinEqA, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], adjoinEqA R T' * adjoinEqA R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← mulIdentity_14, hT', matrixIdentity_545, singleIdentity_12]
  have e2 : ∀ (R : Type) [Ring R], adjoinEqA R T * adjoinEqA R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← mulIdentity_14, hTT', matrixIdentity_545, singleIdentity_12]
  have coefficientNormInProof : adjoinEqA ℝ T * L.j = L'.j * adjoinEqA ℝ T := (sumIdentity_107.1 hT).1
  have hT2Impl : ∀ s, adjoinEqA subringZMod T * L.ρ s = L'.ρ s * adjoinEqA subringZMod T := fun s => (sumIdentity_107.1 hT).2 s (Subgroup.mem_top s)
  have hMulBound_26 : adjoinEqA ℝ T' * L'.j = L.j * adjoinEqA ℝ T' := by
    apply xEqY_99 δ hδ
    calc δ • (adjoinEqA ℝ T' * L'.j) = adjoinEqA ℝ T' * L'.j * (adjoinEqA ℝ T * adjoinEqA ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = adjoinEqA ℝ T' * (adjoinEqA ℝ T * L.j) * adjoinEqA ℝ T' := by rw [coefficientNormInProof]; simp only [Matrix.mul_assoc]
      _ = (adjoinEqA ℝ T' * adjoinEqA ℝ T) * L.j * adjoinEqA ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * adjoinEqA ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [botIffMul] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [botIffMul, mulIdentity_14, mulIdentity_14]
    simp only [Matrix.mul_assoc]
    rw [hMulBound_26, ← Matrix.mul_assoc (adjoinEqA ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (adjoinEqA ℝ T) L.j, coefficientNormInProof]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have hHbIdentity_2 := botIffMul.1 hb'
  have key : adjoinEqA subringZMod (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * adjoinEqA subringZMod a) := by
    rw [mulIdentity_14, mulIdentity_14]
    calc adjoinEqA subringZMod T' * adjoinEqA subringZMod b' * adjoinEqA subringZMod T * L.ρ s = adjoinEqA subringZMod T' * (adjoinEqA subringZMod b' * L'.ρ s) * adjoinEqA subringZMod T := by
          simp only [Matrix.mul_assoc, hT2Impl]
      _ = adjoinEqA subringZMod T' * (L'.ρ s * adjoinEqA subringZMod (T * a * T')) * adjoinEqA subringZMod T := by rw [hbs]
      _ = (adjoinEqA subringZMod T' * (L'.ρ s * adjoinEqA subringZMod T)) * adjoinEqA subringZMod a * (adjoinEqA subringZMod T' * adjoinEqA subringZMod T) := by
          rw [mulIdentity_14, mulIdentity_14]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * adjoinEqA subringZMod a) := by
          rw [← hT2Impl, ← Matrix.mul_assoc (adjoinEqA subringZMod T'), e1 subringZMod]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have key2Impl : adjoinEqA subringZMod (T' * b' * T) = (δ * δ) • (L.ρ s * adjoinEqA subringZMod a * L.ρ s⁻¹) := by
    calc adjoinEqA subringZMod (T' * b' * T) = adjoinEqA subringZMod (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [matrixZModMembership, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := aIdentity_148 torsionPoints_4 (δ * δ) _ _ key2Impl
  have hc0 : adjoinEqA ℝ (T' * b' * T) * L.j = L.j * adjoinEqA ℝ (T' * b' * T) := by
    rw [mulIdentity_14, mulIdentity_14]
    simp only [Matrix.mul_assoc]
    rw [coefficientNormInProof, ← Matrix.mul_assoc (adjoinEqA ℝ b'), hHbIdentity_2, Matrix.mul_assoc, ← Matrix.mul_assoc (adjoinEqA ℝ T'), hMulBound_26]
    simp only [Matrix.mul_assoc]
  refine ⟨c, botIffMul.2 ?_, ?_⟩
  · apply xEqY_99 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← matrixIdentity_545, ← hc]
    exact hc0
  · apply xEqY_69 torsionPoints_4 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, matrixIdentity_545, Matrix.smul_mul]

theorem fromBlocksFromBlocksToBlocks (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ) (h1 : SubSubmoduleCondition L L) (h2 : SubSubmoduleCondition L L') (h3 : SubSubmoduleCondition L' L) (h4 : SubSubmoduleCondition L' L') :
    SubSubmoduleCondition (L.mprInProof L') (L.mprInProof L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.mprInProof L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.mprInProof L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [botIffMul, hj] at ha
  simp only [adjoinEqA, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (botIffMul.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (botIffMul.2 hB)
  obtain ⟨C', hC', eCImpl⟩ := h2 s C (botIffMul.2 hC)
  obtain ⟨D', hD', eD⟩ := h4 s D (botIffMul.2 hD)
  refine ⟨fromBlocks A' B' C' D', botIffMul.2 ?_, ?_⟩
  · rw [hj]
    simp only [adjoinEqA, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨botIffMul.1 hA', botIffMul.1 hB', botIffMul.1 hC', botIffMul.1 hD'⟩
  · rw [hr]
    simp only [adjoinEqA, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, eCImpl, eD⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def detEqFromCols {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem xEqY_41 {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, detEqFromCols X p q = detEqFromCols Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem blockDiagonalEqMul_2 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    detEqFromCols (blockDiagonal B * X) p q = B p * detEqFromCols X p q := by
  ext i i'
  simp only [detEqFromCols, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem blockDiagonalEqMul {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    detEqFromCols (X * blockDiagonal B) p q = detEqFromCols X p q * B q := by
  ext i i'
  simp only [detEqFromCols, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem torsionPointsEq_7 {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    detEqFromCols (adjoinEqA R X) p q = adjoinEqA R (detEqFromCols X p q) := by
  ext; rfl

theorem blockDiagonalIdentity_6 (L : EvenAevalIdentityValuationData Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem blockDiagonalIdentity_3 (L : EvenAevalIdentityValuationData Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem usin (L : EvenAevalIdentityValuationData Γ ι) (h : SubSubmoduleCondition L L) : SubSubmoduleCondition (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [botIffMul, blockDiagonalIdentity_6] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * adjoinEqA subringZMod (detEqFromCols a p q) = adjoinEqA subringZMod b * L.ρ s := by
    intro p q
    refine h s _ (botIffMul.2 ?_)
    have := congrArg (fun X => detEqFromCols X p q) ha
    simpa only [blockDiagonalEqMul, blockDiagonalEqMul_2, torsionPointsEq_7] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have hAddBound_18 : ∀ p q, detEqFromCols a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', botIffMul.2 ?_, ?_⟩
  · rw [blockDiagonalIdentity_6]
    refine xEqY_41 fun p q => ?_
    rw [blockDiagonalEqMul, blockDiagonalEqMul_2, torsionPointsEq_7, hAddBound_18]
    exact botIffMul.1 (hb p q)
  · rw [blockDiagonalIdentity_3]
    refine xEqY_41 fun p q => ?_
    rw [blockDiagonalEqMul, blockDiagonalEqMul_2, torsionPointsEq_7, torsionPointsEq_7, hAddBound_18]
    exact hbs p q

theorem addSubmonoidInProof_14 (χ : Γ → subringZMod) (L : EvenAevalIdentityValuationData Γ ι) (h : addSubmonoidInProof χ L) : addSubmonoidInProof χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [blockDiagonalIdentity_6, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have hEImpl : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using hEImpl i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [blockDiagonalIdentity_6, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : adjoinEqA subringZMod (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => adjoinEqA subringZMod E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, blockDiagonalIdentity_3, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end TorsionPoints.P.AddSubmonoidOneCondition_2

theorem TorsionPoints.P.torsionPoints_14 (torsionPoints_4 : TorsionPoints.EvalDetLogCondition) (torsionPoints_31 : TorsionPoints.IsSaturatedAddSubmonoidCondition) : TorsionPoints.AddSubmonoidOneCondition_2 := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨TorsionPoints.P.AddSubmonoidOneCondition_2.hcardHT_2 torsionPoints_4 L L', TorsionPoints.P.AddSubmonoidOneCondition_2.fromBlocksFromBlocksToBlocks L L',
    fun μ _ _ => ⟨TorsionPoints.P.AddSubmonoidOneCondition_2.usin L, fun χ => TorsionPoints.P.AddSubmonoidOneCondition_2.addSubmonoidInProof_14 χ L⟩⟩
