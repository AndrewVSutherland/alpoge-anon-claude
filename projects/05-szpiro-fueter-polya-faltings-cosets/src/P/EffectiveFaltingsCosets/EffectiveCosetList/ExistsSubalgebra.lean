module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeEval
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AppEqRel
public import P.EffectiveFaltingsCosets.EffectiveCosetList.LamIffSum
public import P.EffectiveFaltingsCosets.EffectiveCosetList.ValueEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm GPointConditionCondition_2

theorem algOfSizeIff {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH0 ?_, boundedDegree_138.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem subalgebraEqZero_4 {G : ℕ → ℕ} (hT : BallEtaleSizedIteratesData G) (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {submoduleBinaryPolynomial : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g₁ submoduleBinaryPolynomial o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {finiteIndexInProof : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.CharZeroPointLamGData g₂ θ (R • submoduleBinaryPolynomial) o' finiteIndexInProof C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (hkill : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, AlgOfSize e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, AlgOfSize e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ subalgebraInProof_9 : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), NatDegreeBoundedDegreeCondition (G (G e)) subalgebraInProof_9 ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (subalgebraInProof_9.coeff k) ≠ 0) ∧
      subalgebraInProof_9.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact aevalEqZero_73 hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => algOfSizeIff eT (hsy q.1 q.2)) (Ψ.η l) (algOfSizeIff eT (hη l))
    fun D hD => valueEqZero_692 S Ψ hR C Γ y hkill D (fun j l => hD (j, l)) l

theorem existsSubalgebra_4 {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : CharZeroIntermediateFieldCondition e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (hAMembership : ∀ i, W i ∈ A)
    (hEqInProof_52 : ∀ i, φ ⟨W i, hAMembership i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, AlgOfSize e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose leadingCoeffInProof_4 leadingCoeffInProof_2 leadingCoeffInProof_3 hSumEqDivLeIff using fun l => aevalNeEval_2 hind (hη l)
  let mvPolynomialAeval_75 : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, hAMembership t⟩ : A)).toRingHom
  have hMem_27 : (algebraMap A Ω).comp mvPolynomialAeval_75 = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [mvPolynomialAeval_75]) (fun t => by simp [mvPolynomialAeval_75])
  have hAlgebraMapIdentity_57 : ∀ q, φ (mvPolynomialAeval_75 q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp mvPolynomialAeval_75 = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [mvPolynomialAeval_75]) (fun t => by simp [mvPolynomialAeval_75, hEqInProof_52])
    exact RingHom.congr_fun h q
  refine appEqRel A φ hunit η (fun l => (leadingCoeffInProof_4 l).map mvPolynomialAeval_75)
    (fun l => by rw [Polynomial.eval₂_map, hMem_27]; exact hSumEqDivLeIff l) fun l => ?_
  have hNeInProof : mvPolynomialAeval_75 (leadingCoeffInProof_4 l).leadingCoeff ≠ 0 := fun h0 => leadingCoeffInProof_3 l (by
    have h := RingHom.congr_fun hMem_27 (leadingCoeffInProof_4 l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero mvPolynomialAeval_75 hNeInProof, hAlgebraMapIdentity_57]
  intro h0
  refine hgen.2 ⟨(leadingCoeffInProof_4 l).leadingCoeff, fun h1 => leadingCoeffInProof_3 l ?_, (leadingCoeffInProof_2 l).2 _, h0⟩
  rw [h1, map_zero]

end Corollaries.LogCotangent.GCondition_2
