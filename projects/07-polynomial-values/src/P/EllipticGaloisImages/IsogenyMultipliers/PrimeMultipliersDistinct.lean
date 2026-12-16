module
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.MultipliersDistinct
public import P.EllipticGaloisImages.IsogenyMultipliers.MIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.ZModIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.ZModEqMatrix
public import P.EllipticGaloisImages.IsogenyMultipliers.RangeMembership
public import P.EllipticGaloisImages.IsogenyMultipliers.EqOrNeIsAlgebraicZero
public import P.EllipticGaloisImages.IsogenyMultipliers.MulIdentity

@[expose] public section

namespace Corollaries

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma matrixZModEqM (heImpl : InjectiveRangeCondition_3 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : matrixZMod_9 e e' f = M := by
  ext i j
  have := congrFun (heImpl.1 ((matrixZModIdentity_8 (e₁ := e) heImpl f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma matrixZModIdentity_64 (heImpl : InjectiveRangeCondition_3 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    matrixZMod_9 e e' (-f) = -matrixZMod_9 e e' f := by
  refine matrixZModEqM heImpl _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, matrixZModIdentity_8 heImpl, AddMonoidHom.neg_apply]

end Helpers

theorem primeMultipliersDistinct (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) (hcong : IhCondition W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : CorollariesCondition_2 (W₁.map σ) L₁) (hL₂ : CorollariesCondition_2 (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ multipliersInProof L₁ L₂) (hα0 : α ≠ 0) (hcmImpl : PeriodPairLatticeCondition_4 W₁ σ)
    (hbig : ZModMatrixCondition W₁ p) : PeriodPairLatticeCondition_9 W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, hValueNeZero_43, hgen⟩ := multipliersDistinct (hcmImpl L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have hLtInProof_10 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (mulMemLattice_2 τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (mulMemLattice_2 τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ hValueNeZero_43 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := zModIdentity_97 hU hF W₁ W₂ hΔ₁ hValueNeZero_20 σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := mulIdentity_203 hF hL₁ hL₂ hβ₀
  have hu0 : matrixZMod_9 e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((multipliersIff hF hL₁ hL₂ he₁ hΨ).1
      ((matrixZModIff he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ hValueNeZero_43 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → matrixZMod_9 e₁ e₂ Ψ * matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          matrixZMod_9 e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -matrixZMod_9 e₁ e₂ Ψ * matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          matrixZMod_9 e₁ e₂ Ψ) := by
    intro τ hτ
    have hHasSumEqBy := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have hMulLeLam : ∀ z, Ψ (toAffinePoint_3 (W₁.map σ) L₁ z) = toAffinePoint_3 (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact matrixZModIdentity_13 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ hHasSumEqBy hβ₀ hΨ hMulLeLam
    · intro h
      have hMulLeLam : ∀ z, (-Ψ) (toAffinePoint_3 (W₁.map σ) L₁ z) =
          toAffinePoint_3 (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (toAffinePoint_13 hF hL₂) (β₀ * z)).symm
      have := matrixZModIdentity_13 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ hHasSumEqBy hβ₀ hΨ hMulLeLam
      rwa [matrixZModIdentity_64 he₂] at this
  obtain ⟨e, he, hEqOneOrNegOneOfMulEqOne_2⟩ := zModEqMatrix_3 hU hF W₁ hΔ₁ σ hp hbig
  have hQP :
      matrixZMod_9 e₁ e (AddMonoidHom.id _) * matrixZMod_9 e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← matrixZModIdentity_20 he₁ he]
    exact matrixZModEqM he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (matrixZMod_9 e₁ e₂ Ψ)
      ((matrixZMod_9 e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        matrixZMod_9 e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, hLe_10, hRingHomIdentity_5, hact⟩ := hEqOneOrNegOneOfMulEqOne_2 g
    have hR : matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) (hfix W₁ τ hRingHomIdentity_5)) =
        matrixZMod_9 e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          matrixZMod_9 e₁ e (AddMonoidHom.id _) := by
      have h1 : toAffinePoint_11 (τ : ℂ →+* ℂ) (hfix W₁ τ hRingHomIdentity_5) = (AddMonoidHom.id _).comp
          ((toAffinePoint_11 (τ : ℂ →+* ℂ) hLe_10).comp (AddMonoidHom.id _)) := rfl
      rw [h1, matrixZModIdentity_20 he he₁, matrixZModIdentity_20 he he,
        matrixZModEqM he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) (hfix W₁ τ hRingHomIdentity_5))
    set u := matrixZMod_9 e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases hLtInProof_10 τ hRingHomIdentity_5 with h | h
    · have h' := (hrel τ hRingHomIdentity_5).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ hRingHomIdentity_5).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := mIdentity_27 hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have memComplSingletonIff : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have hEqOneOrNegOneOfMulEqOne : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases hLtInProof_10 τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have hAddNeZero_3 : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have hR0Impl : R = 0 := (smul_eq_zero.1 hAddNeZero_3).resolve_left (mul_ne_zero memComplSingletonIff hc0)
    have hkerImpl := (matrixZModIff he₁ _).1 hR0Impl (Pi.single 0 1)
    have hptImpl : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact injectiveInProof_15 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [hkerImpl, map_zero])
    have := congrFun (he₁.1 hptImpl) 0
    simp at this
  have halg := eqOrNeIsAlgebraicZero hU hF F W₁ W₂ σ β₀ hΔ₁ hValueNeZero_20 ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (rangeMembership_8 σ halg hEqOneOrNegOneOfMulEqOne)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact hValueNeZero_43 (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end Corollaries
