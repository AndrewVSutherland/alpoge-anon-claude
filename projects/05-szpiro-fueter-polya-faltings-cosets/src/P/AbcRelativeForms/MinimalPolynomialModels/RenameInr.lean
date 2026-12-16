module
public import P.AbcRelativeForms.MinimalPolynomialModels.ExistsSubring

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial SpecIntCastMemTheory

private theorem renameInr_4 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : MatrixDerivationCondition X b P) : MatrixDerivationCondition X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [supportCoeff, supportCoeff, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem renameInr_5 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : NatDegreeCoeffCondition X b q) :
    NatDegreeCoeffCondition X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact renameInr_4 hX hb (h.2 k)⟩

private theorem aevalIdentity_430 {s d X b : ℕ} {K : intermediateFieldInProof_17 s} {𝒟 : IntermediateFieldDerivationCoordData K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : RootParPosEmptyData 𝒟 (equivReflElim ζ x) X b S) (h0 : ∀ φ, 𝒯.finsuppMembership φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : SubringProdCondition Γ) {T : Fin s → A} {v : ArithmeticSubmoduleMatrixCarrier_2 d s S → A}
    (hT : ∀ i, (algebraMapMvPolynomial K i, T i) ∈ Γ) (hvImpl : ∀ φ, (𝒯.finsuppMembership φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (equivRefl_3 𝒯.root i) = T i) ∧ v (inrFinsuppMembership 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (equivRefl_3 (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (equivRefl_3 β i)) → aeval y (𝒯.P β) = 0 ∧
      v (inrFinsuppMembership β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (inrFinsuppMembership β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (inrFinsuppMembership β 2) * v (equivRefl_3 (𝒯.par β) (𝒯.pos β)) * v (inrFinsuppMembership β 1) =
        -(v (inrFinsuppMembership (𝒯.par β) 2) * v (equivRefl_3 β (𝒯.pos β)) * v (inrFinsuppMembership β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => cIdentity_17 hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (elimInProof_37 (equivReflElim ζ x) β.1 i, v (equivRefl_3 β i)) ∈ Γ := fun β i => by
    have e : 𝒯.finsuppMembership (equivRefl_3 β i) = elimInProof_37 (equivReflElim ζ x) β.1 i := by
      unfold equivRefl_3 elimInProof_37
      cases β.1 i <;> rfl
    exact e ▸ hvImpl _
  have primrecGtUnpair_2 : ∀ β : S, ((∏ i, elimInProof_37 (equivReflElim ζ x) β.1 i) / 𝒟.det (elimInProof_37 (equivReflElim ζ x) β.1),
    v (inrFinsuppMembership β 2)) ∈ Γ := fun β => hvImpl (inrFinsuppMembership β 2)
  have rtImpl : elimInProof_37 (equivReflElim ζ x) 𝒯.root.1 = algebraMapMvPolynomial K := by
    rw [𝒯.optionEquivLeftEqZero_2]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun rtImpl i), ?_, fun β hβ y y0Impl y1Impl => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (hvImpl _) (hvImpl _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (hvImpl _) (hvImpl _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := mvPolynomialMemA_2 hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (algebraMapMvPolynomial K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (primrecGtUnpair_2 _) h1 (by rw [rtImpl, IntermediateFieldDerivationCoordData.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, e3Impl, e4, e5⟩ := 𝒯.edge β hβ
  have p1 : elimInProof_37 (equivReflElim ζ x) (𝒯.par β).1 (𝒯.pos β) = algebraMapMvPolynomial K (𝒯.pos β) := by
    rw [elimInProof_37, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), elimInProof_37 (equivReflElim ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), elimInProof_37 (equivReflElim ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [elimInProof_37, elimInProof_37, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (elimRoot (equivReflElim ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← y0Impl] at this
    · exact y1Impl i ▸ fr β i
  have u0 : (intermediateFieldElim (aeval (elimRoot (equivReflElim ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (inrFinsuppMembership β 0)) ∈ Γ :=
    hvImpl (inrFinsuppMembership β 0)
  have u1 : (intermediateFieldElim (aeval (elimRoot (equivReflElim ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (inrFinsuppMembership β 1)) ∈ Γ := hvImpl (inrFinsuppMembership β 1)
  rw [intermediateFieldElim, if_neg (inv_ne_zero e3Impl)] at u0
  rw [intermediateFieldElim, if_neg (inv_ne_zero e4)] at u1
  refine ⟨hΓ _ (e2 ▸ mvPolynomialMemA_2 arg _), eq (mul u0 (mvPolynomialMemA_2 arg _)) one (inv_mul_cancel₀ e3Impl),
    eq (mul u1 (mvPolynomialMemA_2 arg _)) one (inv_mul_cancel₀ e4),
    eq (mul (mul (primrecGtUnpair_2 β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (primrecGtUnpair_2 _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.matrixNeZero_3 β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq e3Impl e5, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (elimInProof_37 (equivReflElim ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem renameInr : IntermediateFieldFrameCondition_2 := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (mvPolynomialFractionRing_2 s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := equivRefl_3
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => inrFinsuppMembership β 0
    u' := fun β => inrFinsuppMembership β 1
    primrecGtUnpair_2 := fun β => inrFinsuppMembership β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    finrankBound_2 := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    finiteDimensionalLePow := by simp [𝒯.optionEquivLeftEqZero_2]
    step := fun β hβ => ?_ }, ⟨renameInr_4 hX h₂ R.small.1, renameInr_5 hX h₂ R.small.2.2.1,
      fun φ => ⟨renameInr_5 hX h₂ (R.small.2.2.2 φ).1, renameInr_5 hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => renameInr_4 hX h₁ (𝒯.matrixNeZero_3 β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [equivRefl_3, equivRefl_3, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [emptyEqAeval, emptyEqEval, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, hvImpl⟩ := existsSubring_7 R a1 a2 a3
    obtain ⟨i1Impl, i2Impl, i3Impl, i4Impl⟩ := aevalIdentity_430 𝒯 h0 hΓ hT hvImpl
    exact ⟨c1, fun φ => ⟨i1Impl φ, c2 φ⟩, i2Impl, i3Impl, fun β hβ => i4Impl β hβ _ rfl fun _ => rfl⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
