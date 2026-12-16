module
public import P.SerreUniformityBounds.ModularFormValueBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

variable {p : ℕ}

private def zMod_219 (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

private theorem zModIdentity_340 (u v : Fin 2 → ZMod p) (g : SL(2, ZMod p)) :
    zMod_219 (u ᵥ* g.1) (v ᵥ* g.1) = zMod_219 u v := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [zMod_219, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

private theorem xEqY_67 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : zMod_219 a b ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (ha : a ᵥ* X = a ᵥ* Y) (hb : b ᵥ* X = b ᵥ* Y) : X = Y := by
  have ha0 := congrFun ha 0
  have ha1Impl := congrFun ha 1
  have hb0Impl := congrFun hb 0
  have hb1 := congrFun hb 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ha0 ha1Impl hb0Impl hb1
  simp only [zMod_219] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 0 - Y 0 0) = 0 := by
      linear_combination b 1 * ha0 - a 1 * hb0Impl
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 1 - Y 0 1) = 0 := by
      linear_combination b 1 * ha1Impl - a 1 * hb1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 0 - Y 1 0) = 0 := by
      linear_combination a 0 * hb0Impl - b 0 * ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 1 - Y 1 1) = 0 := by
      linear_combination a 0 * hb1 - b 0 * ha1Impl
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

private noncomputable def matrixMvPolynomial_12 (a b : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (zMod_219 a b)⁻¹ • !![a 0 * b 1 + a 1 * b 0, 2 * a 1 * b 1; -2 * a 0 * b 0,
    -(a 1 * b 0 + a 0 * b 1)]

private theorem aIdentity_120 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : zMod_219 a b ≠ 0) : a ᵥ* matrixMvPolynomial_12 a b = a := by
  have key := mul_inv_cancel₀ hd
  simp only [zMod_219] at key
  ext i
  fin_cases i
  · simp [matrixMvPolynomial_12, zMod_219, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 0 * key
  · simp [matrixMvPolynomial_12, zMod_219, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 1 * key

private theorem keyMulInvCancelEq [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : zMod_219 a b ≠ 0) : b ᵥ* matrixMvPolynomial_12 a b = -b := by
  have key := mul_inv_cancel₀ hd
  simp only [zMod_219] at key
  ext i
  fin_cases i
  · simp [matrixMvPolynomial_12, zMod_219, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 0) * key
  · simp [matrixMvPolynomial_12, zMod_219, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 1) * key

private def subgroupZMod_98 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Subgroup SL(2, ZMod p) where
  carrier := {g | g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · left
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.neg_mul, Matrix.mul_assoc]
    · left
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rcases hg with hg | hg
    · left
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * J) * (g⁻¹).1 := by rw [hg]
        _ = J * (g⁻¹).1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · right
      have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * -(g.1 * J) * (g⁻¹).1 := by rw [hg']
        _ = -(J * (g⁻¹).1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

open Classical in
private theorem zModIdentity_363 [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : zMod_80 ρ (subgroupZMod_98 J) φ = zMod_28 ρ J φ := by
  unfold zMod_80 zMod_28 zMod_21
  congr 1
  ext g
  simp [subgroupZMod_98]

section PrimeNeZeroCondition

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} [Fact p.Prime]

open Classical in
private theorem existsIsUnitEval {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    {T : Fin 2 → AlgebraMapCarrier W} (he : InjectiveRangeCondition W p e) (hT : AddOrderOfAddSubgroupCondition W p T) :
    ∃ a b : Fin 2 → ZMod p, e a = T 0 ∧ e b = T 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ zMod_219 a b ≠ 0 := by
  obtain ⟨hordImpl, hind, -⟩ := hT
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hmem : ∀ i, T i ∈ e.range := fun i =>
    he.2 _ (by rw [← hordImpl i]; exact addOrderOf_nsmul_eq_zero _)
  obtain ⟨a, ha⟩ := hmem 0
  obtain ⟨b, hb⟩ := hmem 1
  have hNeInProof : ∀ i, T i ≠ 0 := fun i h => hp1 (by rw [← hordImpl i, h, addOrderOf_zero])
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · rintro rfl
    exact hNeInProof 0 (by rw [← ha, map_zero])
  · rintro rfl
    exact hNeInProof 1 (by rw [← hb, map_zero])
  · intro hd
    apply hind
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hNeInProof 0 (by rw [← ha, map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, b = m • a := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := by
          intro h1
          apply ha0
          ext i
          fin_cases i
          · exact h0
          · exact h1
        refine ⟨b 1 / a 1, ?_⟩
        have hb0Impl : b 0 = 0 := by
          simp only [zMod_219, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
          exact hd.resolve_left h1
        ext i
        fin_cases i
        · simp [hb0Impl, h0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨b 0 / a 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have : b 1 * a 0 = a 1 * b 0 := by
            simp only [zMod_219] at hd
            linear_combination hd
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination this
    rw [← hb, ← ha, hm, ← ZMod.natCast_zmod_val m, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

open Classical in
private theorem gMemSubgroupZMod {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    {T : Fin 2 → AlgebraMapCarrier W} (he : InjectiveRangeCondition W p e) (hT : AddOrderOfAddSubgroupCondition W p T)
    {a b : Fin 2 → ZMod p} (ha : e a = T 0) (hb : e b = T 1) (hd : zMod_219 a b ≠ 0)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p))
    (hσ : ∀ v, pointsAlgebraicClosure W σ (e v) = e (v ᵥ* g.1)) : g ∈ subgroupZMod_98 (matrixMvPolynomial_12 a b) := by
  have mulLeAdd : ∀ (i : Fin 2) (u : Fin 2 → ZMod p), e u = T i →
      ∃ (j : Fin 2) (z : ℤ), u ᵥ* g.1 = z • ![a, b] j := by
    intro i u hu
    obtain ⟨j, hj⟩ := hT.2.2 σ i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    refine ⟨j, z, he.1 ?_⟩
    rw [← hσ, hu, ← hz, map_zsmul]
    congr 1
    fin_cases j
    · simpa using ha.symm
    · simpa using hb.symm
  obtain ⟨j, z, hz⟩ := mulLeAdd 0 a ha
  obtain ⟨j', z', hz'⟩ := mulLeAdd 1 b hb
  have hPowIdentity_9 := zModIdentity_340 a b g
  have hInrEqEval := aIdentity_120 hd
  have hJb := keyMulInvCancelEq hd
  change _ ∨ _
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz hz' <;>
    rw [← Int.cast_smul_eq_zsmul (ZMod p)] at hz hz'
  · exfalso
    apply hd
    rw [← hPowIdentity_9, hz, hz']
    simp only [zMod_219, Pi.smul_apply, smul_eq_mul]
    ring
  · left
    apply xEqY_67 hd
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hInrEqEval, hz, Matrix.smul_vecMul, hInrEqEval]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hJb, hz', Matrix.smul_vecMul, hJb,
        Matrix.neg_vecMul, hz', smul_neg]
  · right
    apply xEqY_67 hd
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz,
        Matrix.smul_vecMul, hJb, hInrEqEval, hz, smul_neg]
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz',
        Matrix.smul_vecMul, hInrEqEval, hJb, Matrix.neg_vecMul, hz', neg_neg]
  · exfalso
    apply hd
    rw [← hPowIdentity_9, hz, hz']
    simp only [zMod_219, Pi.smul_apply, smul_eq_mul]
    ring

end PrimeNeZeroCondition

private def arithmeticInProof_50 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem corollariesEqArithmetic_2 : corollariesInProof_4 = arithmeticInProof_50 160 := rfl

private theorem powBoundInProof_1609 (k : ℕ) (hk : 20 ≤ k) : 2 ^ 2 ^ 20 ≤ arithmeticInProof_50 k := by
  unfold arithmeticInProof_50
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private theorem powLeP_3 (h : corollariesInProof_4 ≤ p) : 2 ^ 2 ^ 20 ≤ p := by
  rw [corollariesEqArithmetic_2] at h
  exact (powBoundInProof_1609 160 (by norm_num)).trans h

open Classical in
public theorem hTypePowLePowRight : CorollariesCondition_374 := by
  intro hTypeInProof_17 hS F _ _ W p n s k _ κ ρ T hΔ hp hType signThresholdEffective_3 finrankInProof_25 hT
  have hbig : 2 ^ 2 ^ 20 ≤ p := powLeP_3 hp
  have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have memComplSingletonIff : 20 ≤ p := ((by norm_num : (20 : ℕ) ≤ 2 ^ 5).trans h5).trans hbig
  refine or_iff_not_imp_right.mpr fun hz => ?_
  push Not at hz
  obtain ⟨ι, τ, μ, hmodImpl, hNeInProof⟩ := hz
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, infinitePlaceInProof_41⟩ :=
    hTypeInProof_17 F W p n s k κ ρ ι τ μ hΔ memComplSingletonIff hType signThresholdEffective_3 finrankInProof_25 hmodImpl
  obtain ⟨a, b, ha, hb, ha0, hb0Impl, hd⟩ := existsIsUnitEval he hT
  have hsum : zMod_28 ρ (matrixMvPolynomial_12 a b) (expInProof_4 κ τ) ≠ 0 := by
    refine hNeInProof (matrixMvPolynomial_12 a b) a b 1 one_ne_zero ha0 hb0Impl ?_ ?_ ?_ ?_
    · simpa using aIdentity_120 hd
    · simpa using keyMulInvCancelEq hd
    · rw [← ha]
      exact infinitePlaceInProof_41 a ha0
    · rw [← hb]
      exact infinitePlaceInProof_41 b hb0Impl
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hsum
  rw [Pi.zero_apply] at hx
  exact hS F W p n s k κ ρ ι τ μ e f ζ (subgroupZMod_98 (matrixMvPolynomial_12 a b)) x hΔ hp hType signThresholdEffective_3
    finrankInProof_25 hmodImpl he hf hζ hσ (gMemSubgroupZMod he hT ha hb hd)
    (by rwa [zModIdentity_363])

end Corollaries
