import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace hsurjContDiffOn

variable {N r n : ℕ}

theorem bijectiveStalkMap (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (hvImpl : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) : Function.Bijective (A.prod B) := by
  choose v hvImpl using hvImpl
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hA a
    refine ⟨x + ∑ i, (b i - B x i) • v i, ?_⟩
    have h1 : A (x + ∑ i, (b i - B x i) • v i) = a := by simp [map_sum, (hvImpl _).1, hx]
    have h2 : B (x + ∑ i, (b i - B x i) • v i) = b := by
      ext j
      simp [map_sum, (hvImpl _).2, Finset.sum_apply, Pi.single_apply]
    simp [h1, h2]
  refine ⟨?_, hs⟩
  have hr : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ ((Fin r → ℂ) × (Fin n → ℂ)) := by
    simp [Module.finrank_prod, hrn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _))).mpr hs

theorem isomorphicImpl_2 (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (hvImpl : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) :
    ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = A.prod B := by
  refine ⟨(LinearEquiv.ofBijective ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _)
    (bijectiveStalkMap A B hrn hA hvImpl)).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  rfl

end hsurjContDiffOn

theorem hsurjContDiffOn : IsOpenContDiffOnCondition_3 := by
  intro N r n F ζ y₀ W₀ hrn monicInProof_36 hy₀ hF hζ hsurj hvImpl
  obtain ⟨Φ, depInProof_147⟩ : ∃ Φ : (Fin N → ℂ) → (Fin r → ℂ) × (Fin n → ℂ), Φ = fun y => (F y, ζ y) :=
    ⟨_, rfl⟩
  have hContinuousLinearEquiv : ∀ y, Φ y = (F y, ζ y) := fun y => by rw [depInProof_147]
  have hContDiffOnEqProdMk : ContDiffOn ℂ 1 Φ W₀ := depInProof_147 ▸ hF.prodMk hζ
  have hContDiffAtIdentity_13 : ∀ y ∈ W₀, ContDiffAt ℂ 1 Φ y := fun y hy => hContDiffOnEqProdMk.contDiffAt (monicInProof_36.mem_nhds hy)
  have hFderivIdentity_5 : ∀ y ∈ W₀, fderiv ℂ Φ y = (fderiv ℂ F y).prod (fderiv ℂ ζ y) := fun y hy => by
    rw [depInProof_147]
    exact DifferentiableAt.fderiv_prodMk
      ((hF.contDiffAt (monicInProof_36.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hζ.contDiffAt (monicInProof_36.mem_nhds hy)).differentiableAt one_ne_zero)
  obtain ⟨Φ', latticeInProof_18⟩ : ∃ Φ' : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (Φ' : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ y₀ := by
    rw [hFderivIdentity_5 y₀ hy₀]
    exact hsurjContDiffOn.isomorphicImpl_2 _ _ hrn hsurj hvImpl
  have mvPowerSeriesConstantCoeff_4 : HasFDerivAt Φ (Φ' : (Fin N → ℂ) →L[ℂ] _) y₀ := by
    rw [latticeInProof_18]
    exact ((hContDiffAtIdentity_13 y₀ hy₀).differentiableAt one_ne_zero).hasFDerivAt
  set e := (hContDiffAtIdentity_13 y₀ hy₀).toOpenPartialHomeomorph Φ mvPowerSeriesConstantCoeff_4 one_ne_zero with measurableEquivPiFinSuccAbove
  have he : (e : (Fin N → ℂ) → _) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  set W := e.source ∩ (W₀ ∩ fderiv ℂ Φ ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (M₁ := Fin N → ℂ) (M₂ := (Fin r → ℂ) × (Fin n → ℂ)) (σ₁₂ := RingHom.id ℂ))) with spaceInProof_39
  have isOpenInProof_31 : IsOpen W := e.open_source.inter
    ((hContDiffOnEqProdMk.continuousOn_fderiv_of_isOpen monicInProof_36 le_rfl).isOpen_inter_preimage monicInProof_36
      ContinuousLinearEquiv.isOpen)
  set U := (fun w : Fin n → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)
    with continuousLinearEquivInProof
  have hUo : IsOpen U :=
    (e.isOpen_inter_preimage_symm isOpenInProof_31).preimage (continuous_const.prodMk continuous_id)
  have hfd : ∀ w ∈ U, ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ (e.symm (0, w)) ∧
      HasFDerivAt e (E : (Fin N → ℂ) →L[ℂ] _) (e.symm (0, w)) := by
    intro w hw
    obtain ⟨E, hE⟩ := hw.2.2.2
    refine ⟨E, hE, ?_⟩
    rw [he, hE]
    exact ((hContDiffAtIdentity_13 _ hw.2.2.1).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, W, fun w => e.symm (0, w), hUo, isOpenInProof_31,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hy₀, Φ', latticeInProof_18⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨E, -, hE⟩ := hfd w hw
    have hc : ContDiffAt ℂ 1 e (e.symm (0, w)) := by rw [he]; exact hContDiffAtIdentity_13 _ hw.2.2.1
    exact ((e.contDiffAt_symm hw.1 hE hc).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy hMvPolynomialEqZero_3
    have hValueNonneg_46 : e y = (0, ζ y) := by rw [he, hContinuousLinearEquiv, hMvPolynomialEqZero_3]
    refine ⟨ζ y, ?_, ?_⟩
    · show (0, ζ y) ∈ e.target ∧ e.symm (0, ζ y) ∈ W
      rw [← hValueNonneg_46, e.left_inv hy.1]
      exact ⟨e.map_source hy.1, hy⟩
    · show e.symm (0, ζ y) = y
      rw [← hValueNonneg_46, e.left_inv hy.1]
  · intro w hw
    have h1 := e.right_inv hw.1
    rw [he, hContinuousLinearEquiv] at h1
    obtain ⟨hHouseEqHouseIntCast, hInjInProof⟩ := Prod.mk.inj h1
    refine ⟨hw.2, hHouseEqHouseIntCast, hInjInProof, ?_⟩
    intro u v hVolumeIdentity hZModEqBy
    obtain ⟨E, hContinuousLinearEquiv_2, hE⟩ := hfd w hw
    have hψ : HasFDerivAt (fun w : Fin n → ℂ => e.symm (0, w))
        ((E.symm : ((Fin r → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin N → ℂ)).comp
          ((0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)).prod (ContinuousLinearMap.id ℂ _))) w :=
      (e.hasFDerivAt_symm hw.1 hE).comp w ((hasFDerivAt_const 0 w).prodMk (hasFDerivAt_id w))
    rw [hψ.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have hVolumeBound : E v = (E : (Fin N → ℂ) →L[ℂ] _) v := rfl
    rw [hVolumeBound, hContinuousLinearEquiv_2, hFderivIdentity_5 _ hw.2.2.1, ContinuousLinearMap.prod_apply, hVolumeIdentity, hZModEqBy]

end Arithmetic.RegularForms
