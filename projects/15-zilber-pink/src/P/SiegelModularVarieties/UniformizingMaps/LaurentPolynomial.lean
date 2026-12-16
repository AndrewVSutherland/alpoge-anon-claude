import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.DerivationLeArithmeticAction
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem homeomorphRefl : MvPolynomialCondition_11 := by
  intro G d e _ _ h S Γ L hS
  let φ : inrIdentitySubmodule G d e ≃ₜ inrIdentitySubmodule G d e :=
    (Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr L.toHomeomorph)
  refine ⟨hS.ne, ?_, ?_, fun finsuppStrictBound hw0 => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hS.mem p hp
  · rintro γ hγ _ ⟨p, hp, rfl⟩
    exact ⟨_, hS.intermediateFieldAlgebraicNumbers γ hγ p hp, rfl⟩
  · obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hS.loc finsuppStrictBound hw0
    refine ⟨r, hr, (fun σ w => ((σ w).1, L (σ w).2)) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨fun w hw => (analyticAt_fst.comp ((hB σ hσ).1 w hw)).prod
        ((L.analyticAt _).comp (analyticAt_snd.comp ((hB σ hσ).1 w hw))), fun w hw => ⟨_, (hB σ hσ).2 w hw, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hw
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hw
      exact ⟨γ, hγ, _, ⟨σ, hσ, rfl⟩, by simp only [h1, inrIdentity]⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨W, hW, hi⟩ := hS.inj p hp
    refine ⟨φ '' W, φ.isOpenMap.image_mem_nhds hW, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, q1Impl, hq1Impl, e1⟩ _ ⟨⟨q', hq', rfl⟩, q2Impl, hq2Impl, e2⟩ hh
    obtain rfl : q1Impl = q := φ.injective e1
    obtain rfl : q2Impl = q' := φ.injective e2
    rw [hi ⟨hq, hq1Impl⟩ ⟨hq', hq2Impl⟩ hh]

def laurentPolynomial {G : ℕ} (τ : Pt G) : matrixSymplecticGroup G ℂ →ₗ[ℂ] Pt G where
  toFun := ev τ
  map_add' := fun a b => by simp only [ev, Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun c a => by simp only [ev, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem fromRowsIdentity_12 {G : ℕ} {τ : Pt G} {y : matrixSymplecticGroup G ℂ} (h : y.toBlocks₁₂ = τ * y.toBlocks₂₂) :
    y * fromRows (0 : Pt G) (1 : Pt G) = fromRows τ (1 : Pt G) * y.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks y, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, fromRows_mul, Matrix.one_mul, h]

theorem fromRowsIdentity_6 {G : ℕ} {τ : Pt G} {y : matrixSymplecticGroup G ℂ} (hd : y.det ≠ 0) (h : y.toBlocks₁₂ = τ * y.toBlocks₂₂) :
    ∃ k : Pt G, fromRows τ (1 : Pt G) = y * fromRows (0 : Pt G) (1 : Pt G) * k := by
  have h1 : fromCols (0 : Pt G) (1 : Pt G) * y⁻¹ * fromRows τ (1 : Pt G) * y.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, ← fromRowsIdentity_12 h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hd.isUnit,
      fromCols_mul_fromRows]
    simp
  exact ⟨_, by rw [fromRowsIdentity_12 h, Matrix.mul_assoc, mul_eq_one_comm.1 h1, Matrix.mul_one]⟩

theorem linearCombinationInl : InrLinearIndependentCondition := by
  refine fun G => ⟨fun d1 d2 _ _ z τ ω t h0 hs hi => ?_, fun σ τ A y x hd h1 h2 hx => ?_⟩
  · let φ := Fintype.linearCombination ℂ fun i : d1 => ev τ (ω (.inl i))
    refine ⟨LinearMap.range φ, ?_, fun b hb => ?_⟩
    · have hk : ∀ j, t j ∘ Sum.inl ∈ LinearMap.ker φ := fun j => by
        have := congrArg (laurentPolynomial τ) (hs j)
        rw [map_sum, map_zero, Fintype.sum_sum_type] at this
        simp only [map_smul, show ∀ i, laurentPolynomial τ (ω (.inr i)) = 0 from h0, smul_zero, Finset.sum_const_zero,
          add_zero] at this
        exact this
      have h1 : Fintype.card (Fin z) ≤ Module.finrank ℂ (LinearMap.ker φ) :=
        (finrank_span_eq_card hi).symm.trans_le
          (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hk)))
      have h2 := φ.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card] at h2
      rw [Fintype.card_fin] at h1
      omega
    · refine Submodule.span_le (p := (LinearMap.range φ).comap (laurentPolynomial τ)) |>.2 ?_ hb
      rintro _ ⟨i | i, rfl⟩
      · rw [Fintype.range_linearCombination]
        exact Submodule.subset_span ⟨i, rfl⟩
      · show ev τ _ ∈ LinearMap.range φ
        rw [h0]
        exact Submodule.zero_mem _
  · rw [det_mul, mul_ne_zero_iff] at hd
    obtain ⟨k, hk⟩ := fromRowsIdentity_6 hd.2 h1
    obtain ⟨k', hk'⟩ := fromRowsIdentity_6 (by rw [det_mul]; exact mul_ne_zero hd.1 hd.2) h2
    have e0 : fromCols (1 : Pt G) (-τ) * fromRows τ (1 : Pt G) = 0 := by rw [fromCols_mul_fromRows]; simp
    have e1 : x * fromRows σ (1 : Pt G) = fromRows σ (1 : Pt G) * (x * fromRows σ (1 : Pt G)).toRows₂ := by
      unfold ev at hx
      rw [Matrix.mul_assoc, ← fromRows_toRows (x * fromRows σ (1 : Pt G)), fromCols_mul_fromRows, Matrix.one_mul,
        Matrix.neg_mul, add_neg_eq_zero] at hx
      rw [fromRows_mul, Matrix.one_mul, ← hx, fromRows_toRows]
    have e2 : A⁻¹ * fromRows τ (1 : Pt G) = fromRows σ (1 : Pt G) * (y.toBlocks₂₂ * k') := by
      rw [hk', Matrix.mul_assoc A, Matrix.mul_assoc A, nonsing_inv_mul_cancel_left _ _ hd.1.isUnit, fromRowsIdentity_12 h1,
        Matrix.mul_assoc]
    have e3Impl : A * fromRows σ (1 : Pt G) = fromRows τ (1 : Pt G) * ((A * y).toBlocks₂₂ * k) := by
      rw [← Matrix.mul_assoc, ← fromRowsIdentity_12 h2, Matrix.mul_assoc A, Matrix.mul_assoc A, ← hk]
    unfold ev
    rw [Matrix.mul_assoc, Matrix.mul_assoc (A * x), e2, ← Matrix.mul_assoc (A * x), Matrix.mul_assoc A x, e1,
      ← Matrix.mul_assoc A, e3Impl]
    simp only [← Matrix.mul_assoc, e0, Matrix.zero_mul]

end OptimalSubvarieties.UniformizingMaps
