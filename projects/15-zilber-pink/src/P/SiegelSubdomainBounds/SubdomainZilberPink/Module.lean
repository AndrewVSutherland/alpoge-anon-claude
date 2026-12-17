import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition
set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.SubfieldOverCondition
open Matrix SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ψ : matrixSymplecticGroup g ℚ →+* matrixSymplecticGroup g ℝ := (Rat.castHom ℝ).mapMatrix
theorem injectiveInProof_170 : Function.Injective (ψ (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
theorem algebraMapIdentity_157 (q : ℚ) (a : matrixSymplecticGroup g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem subgroupEquiv_2 {𝔥 : Lie g} {u v : matrixSymplecticGroup g ℝ} (u1 : u * v = 1) (h : matrixInProof_2 𝔥 u) (h' : matrixInProof_2 𝔥 v) :
    ∃ φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥, ∀ A : 𝔥, u * ψ A.1 * v = ψ (φ A).1 := by
  have primrecGtUnpair := mul_eq_one_comm.1 u1
  choose B hB e using fun A : 𝔥 => h A.1 A.2
  have e' : ∀ A, ψ (B A) = u * ψ A.1 * v := fun A => by rw [show u * ψ A.1 = ψ (B A) * u from e A, mul_assoc, u1, mul_one]
  let f : 𝔥 →ₗ⁅ℚ⁆ 𝔥 :=
    { toFun := fun A => ⟨B A, hB A⟩
      map_add' := fun a b => Subtype.ext (injectiveInProof_170 (by
        change ψ (B (a + b)) = ψ (B a + B b)
        rw [map_add, e', e', e', ← add_mul, ← mul_add, ← map_add]; rfl))
      map_smul' := fun q a => Subtype.ext (injectiveInProof_170 (by
        change ψ (B (q • a)) = ψ (q • B a)
        rw [algebraMapIdentity_157, e', e', ← smul_mul_assoc, ← mul_smul_comm, ← algebraMapIdentity_157]; rfl))
      map_lie' := fun {a b} => Subtype.ext (injectiveInProof_170 (by
        change ψ (B ⁅a, b⁆) = ψ (B a * B b - B b * B a)
        rw [e', show (⁅a, b⁆ : 𝔥).1 = a.1 * b.1 - b.1 * a.1 from rfl, map_sub, map_sub, map_mul, map_mul, map_mul,
          map_mul, e', e']
        linear_combination (norm := noncomm_ring) u * ψ b.1 * primrecGtUnpair * ψ a.1 * v - u * ψ a.1 * primrecGtUnpair * ψ b.1 * v)) }
  refine ⟨LieEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (injectiveInProof_170 ?_), fun a => ?_⟩, fun A => (e' A).symm⟩
  · have : u * ψ a.1 * v = u * ψ b.1 * v := (e' a).symm.trans ((congrArg (fun x : 𝔥 => ψ x.1) hab).trans (e' b))
    linear_combination (norm := noncomm_ring) v * this * u - primrecGtUnpair * (ψ a.1 - ψ b.1) * (v * u) - (ψ a.1 - ψ b.1) * primrecGtUnpair
  · obtain ⟨b, hb, e⟩ := h' a.1 a.2
    refine ⟨⟨b, hb⟩, Subtype.ext (injectiveInProof_170 ((e' _).trans ?_))⟩
    rw [mul_assoc, ← show v * ψ a.1 = ψ b * v from e, ← mul_assoc, u1, one_mul]

theorem normalizingGroupAutomorphyData (l1 : coefficientNormImpl) : LieSubmoduleSubmoduleCondition_9 := by
  classical
  rintro act actInlInr g 𝔥 Γ hspImpl hNeInProof hn ⟨F, hF⟩ ⟨N₀, inlInr_2, hN⟩
  obtain ⟨a1, a2, a3, a4Impl⟩ := act g
  have upTop : ∀ τ ∈ pNeEval g, ∀ A, OfRealFromRowsCondition τ A ↔ A = ofRealIdentity τ := fun τ hτ => ((l1 g).1 τ hτ).2.2.2.2
  have auxTerm : ∀ u : Γ, u.1.1 * u⁻¹.1.1 = 1 := fun u => congrArg (fun x : Γ => x.1.1) (mul_inv_cancel u)
  have rat : ∀ u : Γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (θ : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ), (∀ A : 𝔥, θ (ψ A.1) = ψ (φ A).1) ∧
      ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∀ Y, OfRealFromRowsCondition τ Y → OfRealFromRowsCondition (elimPos_3 u.1.1 τ) (θ Y) := fun u => by
    obtain ⟨φ, hφ⟩ := subgroupEquiv_2 (auxTerm u) (hn _ u.2) (hn _ u⁻¹.2)
    refine ⟨φ, LinearMap.mulLeftRight ℝ (u.1.1, u⁻¹.1.1), hφ, fun τ hτ Y hY => ?_⟩
    obtain ⟨b1Impl, b2Impl, -⟩ := (a4Impl _ u.1.2).2.2 τ hτ.1
    rw [upTop _ b1Impl, b2Impl, (upTop τ hτ.1 Y).1 hY, inv_eq_right_inv (auxTerm u)]
    rfl
  let ι : submoduleAddSubmonoid g →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨matrixInProof_65 δ, a2 δ⟩) fun _ _ =>
    Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ))
  let H : Subgroup Γ := ι.range.comap Γ.subtype
  have hH : ∀ (u : Γ) (δ : submoduleAddSubmonoid g), u.1.1 = matrixInProof_65 δ → u ∈ H := fun u δ e => ⟨δ, Subtype.ext e.symm⟩
  have rep : ∀ (u : Γ) (δ : submoduleAddSubmonoid g), u.1.1 = matrixInProof_65 δ →
      InlCondition 𝔥 (fun u : Γ => elimPos_3 u.1.1) (fun u τ => (ofRealToBlocks u.1.1 τ).det) 1 u δ := fun u δ e τ _ => by
    dsimp only
    rw [e, (a1 δ τ).1, (a1 δ τ).2, pow_one]
    exact ⟨rfl, rfl⟩
  haveI : Finite (Γ ⧸ H) := Finite.of_surjective (fun v : F => ((v.1⁻¹ : Γ) : Γ ⧸ H)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, hvImpl, δ, e⟩ := hF u⁻¹
    exact ⟨⟨v, hvImpl⟩, (QuotientGroup.eq.2 (hH _ δ e)).symm⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨τ₀, t1, Y, t2, t3Impl⟩ := id hNeInProof
  choose n n0 hc using fun v : Γ => actInlInr g 𝔥 τ₀ ⟨t1, hspImpl, (upTop τ₀ t1 Y).1 t3Impl ▸ t2⟩ v.1.1 v.1.2 (hn _ v.2)
  refine ⟨hspImpl, hNeInProof, one_pos, fun τ hτ => ⟨a3 τ, fun γ => ⟨⟨((a4Impl _ γ.1.2).2.2 τ hτ.1).1, ?_⟩, fun δ => ?_⟩⟩,
    fun γ => ⟨(a4Impl _ γ.1.2).1.mono fun _ h => h.1, fun p q => ((a4Impl _ γ.1.2).2.1 p q).mono fun _ h => h.1⟩, rat,
    fun γ τ hτ => ?_, H.normalCore, N₀ * ∏ v ∈ F, n v, inferInstance, inferInstance,
    mul_pos inlInr_2 (Finset.prod_pos fun v _ => n0 v), fun γ hγ => ?_, fun δ hδ hSupportHouseEqBy => ?_⟩
  · obtain ⟨φ, θ, h1, h2⟩ := rat γ
    obtain ⟨Y, y1Impl, y2⟩ := hτ.2
    refine ⟨θ Y, (Submodule.span_le (p := (submoduleInProof_2 𝔥).comap θ)).2 ?_ y1Impl, h2 τ hτ Y y2⟩
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨_, (φ ⟨A, hA⟩).2, (h1 ⟨A, hA⟩).symm⟩
  · obtain ⟨b1Impl, b2Impl⟩ := ((a4Impl _ γ.1.2).2.2 τ hτ.1).2.2.2 _ δ.1.2
    exact ⟨b1Impl, (congrArg det b2Impl).trans (det_mul _ _)⟩
  · rw [pow_one, pow_one]
    exact ((a4Impl _ γ.1.2).2.2 τ hτ.1).2.2.1
  · obtain ⟨δ, e⟩ := H.normalCore_le hγ
    exact ⟨δ, rep γ δ (congrArg Subtype.val e).symm⟩
  · obtain ⟨γ, e⟩ := hN δ (fun p q => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hδ p q)) hSupportHouseEqBy
    refine ⟨γ, fun b => ?_, rep γ δ e⟩
    obtain ⟨v, hvImpl, ε, e1⟩ := hF b
    obtain ⟨δ', e2⟩ := hc v δ (fun p q => (Int.natCast_dvd_natCast.2
      ((Finset.dvd_prod_of_mem n hvImpl).mul_left _)).trans (hδ p q)) hSupportHouseEqBy
    have m1 := hH _ ε e1
    have prodEqMul := hH (v * γ * v⁻¹) δ' (by
      change v.1.1 * γ.1.1 * v⁻¹.1.1 = _
      rw [show γ.1.1 = matrixInProof_65 δ from e, e2, mul_assoc, auxTerm, mul_one])
    convert H.mul_mem (H.mul_mem m1 prodEqMul) (H.inv_mem m1) using 1
    group
end SubdomainZilberPink.SubfieldOverCondition
