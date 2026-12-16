module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CharZeroMvPolynomialCondition_6
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem mapOneMapZeroGt {ω : LogForms ρ} {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (f : L →ₐ[k] L') {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.AevalCondition o x) :
    ω.AevalCondition o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [← comp_aeval_apply, h.2.2 i, map_zero]⟩

theorem zMemAlgebraMap_2 {C : Type} [Field C] [CharZero C] {z : AlgebraicClosure C}
    (h : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C, τ z = z) :
    z ∈ (algebraMap C (AlgebraicClosure C)).range := by
  haveI : IsGalois C (AlgebraicClosure C) := {}
  have := (InfiniteGalois.mem_bot_iff_fixed z).mpr h
  rwa [IntermediateField.mem_bot] at this

theorem toAlgHomEqAlgebraicClosure [CharZero k] (hρ : Homogeneous ρ) {ω : LogForms ρ} (G : ω.GroupLaw) {C C₁ : Type}
    [Field C] [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    (P : G.Point C₁) : ∃ Q : G.Point C, G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) Q =
      ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P := by
  classical
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  set S := ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P with hS
  have hfix : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C,
      G.map hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) S = S := fun τ => by
    let e : (C₁ →ₐ[C] AlgebraicClosure C) ≃ (C₁ →ₐ[C] AlgebraicClosure C) :=
      { toFun := fun σ => (τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        invFun := fun σ => (τ.symm : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        left_inv := fun σ => AlgHom.ext fun c => by simp
        right_inv := fun σ => AlgHom.ext fun c => by simp }
    rw [hS, map_sum]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [G.hIdentity hρ]
    rfl
  obtain ⟨o', z, hz, hLogLeZ⟩ := LogForms.Point.existsPointSmul hρ (S : ω.Point (AlgebraicClosure C))
  have hAlgebraicClosure : ∀ l (τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C), τ (z l) = z l := fun l τ => by
    have h1 := G.pointGtHIdentityGt hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) hLogLeZ
    rw [hfix τ] at h1
    obtain ⟨u, -, hu⟩ := hLogLeZ.existsAlgebraMapRange h1
    have hu1 : u = 1 := by
      have := congrFun hu o'
      simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_algHom, Pi.smul_apply, smul_eq_mul, hz.2.1,
        map_one, mul_one] at this
      exact this.symm
    have := congrFun hu l
    simpa [hu1] using this
  have hmem : S ∈ (G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C))).range := by
    rw [G.powerSeriesIff_2 hρ _ hLogLeZ hz.2.1]
    intro l
    obtain ⟨c, hc⟩ := zMemAlgebraMap_2 (hAlgebraicClosure l)
    exact ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hQ⟩

theorem cardEqValue [CharZero k] (hρ : Homogeneous ρ) {ω : LogForms ρ} (G : ω.GroupLaw) {C C₁ : Type} [Field C]
    [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    {o : Fin (r + 1)} {x : Fin (r + 1) → C₁} (hx : ω.AevalCondition o x) :
    ∃ (s : Finset (C₁ →ₐ[C] AlgebraicClosure C)) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < s.card ∧
      ω.AevalCondition o' y ∧ ∀ (D : Derivation k (AlgebraicClosure C) (AlgebraicClosure C)) a,
        ω.value a o' (fun l => algebraMap C (AlgebraicClosure C) (y l)) D =
          ∑ σ ∈ s, ω.value a o (fun l => σ (x l)) D := by
  classical
  obtain ⟨P, hP⟩ := LogForms.Point.existsPoint (ω := ω) hρ hx.2.2 ⟨o, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := toAlgHomEqAlgebraicClosure hρ G (C := C) (P : G.Point C₁)
  obtain ⟨o', y, hy, complexInProof_11⟩ := LogForms.Point.existsPointSmul hρ (Q : ω.Point C)
  haveI : Nonempty (C₁ →ₐ[C] AlgebraicClosure C) := ⟨IsAlgClosed.lift⟩
  refine ⟨Finset.univ, o', y, Finset.univ_nonempty.card_pos, hy, fun D a => ?_⟩
  have hQ' := G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) complexInProof_11
  refine (G.evalIdentity_11 hρ a D hQ' (mapOneMapZeroGt _ hy)).symm.trans ?_
  rw [hQ, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact G.evalIdentity_11 hρ a D (G.pointGtHIdentityGt hρ (σ.restrictScalars k) hP) (mapOneMapZeroGt (σ.restrictScalars k) hx)

end Corollaries.LogCotangent.CharZeroMvPolynomialCondition_6
