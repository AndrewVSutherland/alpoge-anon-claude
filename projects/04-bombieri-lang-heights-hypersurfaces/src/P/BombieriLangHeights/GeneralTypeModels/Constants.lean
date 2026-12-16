import P.BombieriLangHeights.GeneralTypeModels.Birational

noncomputable section

namespace Arithmetic.ProjectiveHeights

open IntermediateField Module

section ValuationNatAbsCondition

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivationInProof_21 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
    Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    change δ ((c : K) * x) = (c : K) * δ x
    rw [δ.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem derivationInProof_61 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : derivationInProof_21 L δ h a = δ a := rfl

theorem valueEqZero_105 [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def constantsImpl (δ : Derivation F K K) : IntermediateField F K where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz, ha, hb]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := δ.map_zero
  algebraMap_mem' c := δ.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz_inv, ha]

theorem dEqZero_4 [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := constantsImpl δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using valueEqZero_105 (derivationInProof_21 _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end ValuationNatAbsCondition

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def matrixInProof_638 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem matrixNeZero_39 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (matrixInProof_638 b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hvImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply dEqZero_4 hz
    intro j
    have := congrFun hvImpl j
    simpa [matrixInProof_638, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def evalIdentity_3 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (matrixInProof_638 b z)⁻¹ i l • b l

theorem matrixIdentity_956 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    matrixInProof_638 (evalIdentity_3 b z) u = (matrixInProof_638 b z)⁻¹ * matrixInProof_638 b u := by
  ext i j
  simp [matrixInProof_638, evalIdentity_3, Matrix.mul_apply]

theorem matrixEqOne_59 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : matrixInProof_638 (evalIdentity_3 b z) z = 1 := by
  rw [matrixIdentity_956]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (matrixNeZero_39 b hz))

theorem matrixIdentity_596 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (matrixInProof_638 (evalIdentity_3 b z) u).det = ((matrixInProof_638 b z).det)⁻¹ * (matrixInProof_638 b u).det := by
  rw [matrixIdentity_956, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end Arithmetic.ProjectiveHeights
