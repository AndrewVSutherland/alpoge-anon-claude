import P.ShafarevichVarieties.NonIsotrivialFamilies.DerivationOver
import P.ShafarevichVarieties.SmallHeightTwists.GeneralLinearGroupAlgebraicClosure

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace ProjectiveVarieties
theorem SymplecticGroupSubDepCondition.mapSumMapMonomialGt {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : elimInr_3 s n d → A) : map f (elimInrMonomial x) = elimInrMonomial fun α => f (x α) := by
  simp only [elimInrMonomial, map_sum, map_monomial]
theorem SymplecticGroupSubDepCondition.starIdentity (constantCoeffEqAdd : AevalCondition_4) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : elimInr_3 s n d → K) (y : elimInr_3 s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (prodEqMul : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (elimInr s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (aevalInProof g.val (map j (elimInrMonomial x))).coeff α ∧ (aevalInProof G.val (map f (elimInrMonomial y))).coeff α = ψ (z α) ∧ (α ∉ elimInr_3 s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.logLeNatAbs A g m1 prodEqMul
  choose m hm using h
  obtain ⟨v, hvImpl⟩ : ∃ v : elimInr_3 s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (elimInrMonomial v) = map j (elimInrMonomial x) := by
    rw [SymplecticGroupSubDepCondition.mapSumMapMonomialGt A.subtype v, SymplecticGroupSubDepCondition.mapSumMapMonomialGt j x]
    exact congrArg elimInrMonomial (funext fun α => congrArg Subtype.val (hvImpl α))
  have a2 : map ψ (elimInrMonomial v) = map f (elimInrMonomial y) := by
    rw [SymplecticGroupSubDepCondition.mapSumMapMonomialGt ψ v, SymplecticGroupSubDepCondition.mapSumMapMonomialGt f y]
    exact congrArg elimInrMonomial (funext fun α => (congrArg ψ (hvImpl α)).trans (hm α))
  have e1 := ((constantCoeffEqAdd s n A (elimInrMonomial v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((constantCoeffEqAdd s n A (elimInrMonomial v)).2.2.2.2.2.1 _ ψ).1 G.val
  have e4 : (aevalInProof G.val (elimInrMonomial v)).support ⊆ elimInr_3 s n d := ((constantCoeffEqAdd s n A (elimInrMonomial v)).2.2.2.1 d ((constantCoeffEqAdd s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', e3Impl⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [e3Impl, a2] at e2
  generalize aevalInProof G.val (elimInrMonomial v) = P at e1 e2 e4
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (e4 q)⟩
attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial in
theorem genAlgebraicClosureMap : AevalCondition_4 → SmoothHypersurfaces.UnivFilterCondition → SmoothHypersurfaces.NumberFieldExpCondition → SmoothHypersurfaces.PolynomialMvPolynomialCondition_8 → CharZeroAlgebraicClosureCondition := by
  intro constantCoeffEqAdd sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (elimInr_3 s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ elimInr_3 s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ elimInr_3 s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, addMembership, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at addMembership
  obtain ⟨G, z, hz⟩ := SymplecticGroupSubDepCondition.starIdentity constantCoeffEqAdd (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ addMembership.2.1 addMembership.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ elimInr_3 s n d
  · have k := SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.sMemEval (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) addMembership.1 hP (z α) (hQ α).1 (addMembership.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.up SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.aevalIff (SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.ackMembership H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ elimInr_3 s n d, c α))))
end ProjectiveVarieties
