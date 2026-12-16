module
public import P.EllipticGaloisImages.FrameGaloisAction.XIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.JInvInvariantNe
public import P.EllipticGaloisImages.FrameGaloisAction.AddOrderOfEqDet
public import P.EllipticGaloisImages.LatticeIsogenies.IsUnit
public import P.EllipticGaloisImages.LatticeIsogenies.MulMemLattice
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsLatticeCondition
public import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem addSubgroupMembership_12 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hValuationIdentity_3 : NullCondition X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, NullCondition X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          toAffinePoint_11 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := derivWeierstrassPDerivWeierstrass
  obtain ⟨hLatticeIff_6, caImpl, hAnalyticAtEqBy, hca, hLatticeIff_8⟩ := latticeIff_5 f hΔ a
  obtain ⟨hMulEqMulLeMulLeft, cbImpl, hPairConditionIdentity, hcb, hLatticeIff_7⟩ := latticeIff_5 f hΔ b
  have hAevalEqBy := latticeIffAdd hLatticeIff_8
  have hmemB := latticeIffAdd hLatticeIff_7
  set μ := detInProof_2 X₀ (f.τ a) with fractionalIdeal_5
  have hμ0 : μ ≠ 0 := valueNeZero_58 hValuationIdentity_3
  obtain ⟨hμ₁, hμ₂⟩ := mulIdentity_724 hValuationIdentity_3
  have hkeyImpl : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, hAddIdentity_9⟩ : ∃ β, β = cbImpl / caImpl * μ := ⟨_, rfl⟩
  have filterInProof_54 : β ≠ 0 := hAddIdentity_9 ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have hmult : β ∈ multipliersInProof hLatticeIff_6 hMulEqMulLeMulLeft := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (hAevalEqBy ω).mp hω
    refine (hmemB _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← hkeyImpl m k, hAddIdentity_9]
    field_simp
  have hHP_3 : ∀ γ ∈ multipliersInProof hLatticeIff_6 hMulEqMulLeMulLeft, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | hValueNonneg_24
    · exact ⟨0, by simp⟩
    have hγ' : γ * caImpl / cbImpl ∈ multipliersInProof (periodPair_3 (f.τ a)) (periodPair_3 (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := latticeIffAdd_2.mp hω
      obtain ⟨u, v, huv⟩ := (hmemB _).mp (hγ _ ((hAevalEqBy _).mpr ⟨m, k, rfl⟩))
      refine latticeIffAdd_2.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, hXIdentity_7⟩ := nullConditionIdentity_2 hγ' (div_ne_zero (mul_ne_zero hValueNonneg_24 hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [mulIdentity_735, ← fractionalIdeal_5, eq_div_iff hcb] at hXIdentity_7
    have hγ : γ = k * μ * cbImpl / caImpl := by
      rw [hXIdentity_7]
      field_simp
    rw [hγ, hAddIdentity_9]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ caImpl * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = caImpl * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ hMulEqMulLeMulLeft.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [hmemB]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc caImpl * ((u : ℂ) + v * f.τ b) = caImpl / cbImpl * (cbImpl * (u + v * f.τ b)) := by field_simp
        _ = caImpl / cbImpl * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [hAddIdentity_9]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, hAddIdentity_9]
      field_simp
  let φ := (toAffinePoint_13 hF hAnalyticAtEqBy).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have hDetNeZero_2 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine isUnitInProof_59 hValuationIdentity_3 hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have hkerImpl : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change toAffinePoint_3 _ hLatticeIff_6 (ℓ w) = 0 ↔ _
    rw [latticeIff_2 hF hAnalyticAtEqBy, hAevalEqBy]
    constructor
    · rintro ⟨m, k, hmkImpl⟩
      rw [hℓ, div_eq_iff hμ0] at hmkImpl
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← hkeyImpl m k]
        exact mul_left_cancel₀ hca (hmkImpl.trans (by ring))
      obtain ⟨h0, h1⟩ := (addIff_21 (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, hkeyImpl]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, hordImpl, hcyc⟩ := addOrderOfEqDet (hDetNeZero_2 ▸ hValuationIdentity_3.1) hprim φ hkerImpl
  refine ⟨φ w₀, hordImpl.trans hDetNeZero_2, fun τ h _ hInjectiveEqRingHom ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact hInjectiveEqRingHom y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := hHP_3 _ (mulMemLattice_2 τ hF h hτ₂ hAnalyticAtEqBy hPairConditionIdentity hmult)
  obtain ⟨m, hm⟩ := hHP_3 _ (mulMemLattice_2 τ.symm hF (hsymm h) (hsymm hτ₂) hAnalyticAtEqBy hPairConditionIdentity hmult)
  have injRingHom : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ filterInProof_54 h1
  have hpmImpl : ∀ z, τ β * z ∈ hMulEqMulLeMulLeft.lattice ↔ β * z ∈ hMulEqMulLeMulLeft.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one injRingHom with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := latticeEqWeierstrassP hMulEqMulLeMulLeft filterInProof_54
  obtain ⟨s, hs⟩ := existsLatticeCondition (L := hLatticeIff_6) (L' := L') fun ω hω ↦ (hL' ω).mpr (hmult ω hω)
  obtain ⟨L'', s'', hInlEqBy_2, hs'', e, he⟩ := lIdentity_10 τ hF h hτ₂ hAnalyticAtEqBy hPairConditionIdentity filterInProof_54 hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (latticeIff_2 hF hAnalyticAtEqBy _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = toAffinePoint_3 _ hLatticeIff_6 t := by
      change toAffinePoint_3 _ hLatticeIff_6 (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, addIdentity_42 hF hAnalyticAtEqBy,
        (latticeIff_2 hF hAnalyticAtEqBy _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((hpmImpl _).mp ((hInlEqBy_2 _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end Corollaries.LargeModPImage
