import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.ExtRatLeadingCoeff

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace SmoothHypersurfaces
theorem FinsuppAntidiagExtRatTheory.mapSumMapMonomialGt {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : finsuppAntidiagUniv n d → A) : map f (submoduleSubfieldZMod_3 x) = submoduleSubfieldZMod_3 fun α => f (x α) := by
  simp only [submoduleSubfieldZMod_3, map_sum, map_monomial]
theorem FinsuppAntidiagExtRatTheory.hom {n d : ℕ} {A : Type} [CommRing A] (x : finsuppAntidiagUniv n d → A) : (submoduleSubfieldZMod_3 x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (FinsuppAntidiagExtRatTheory.asIdealEqP.1 α.2)
theorem FinsuppAntidiagExtRatTheory.starIdentity (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : finsuppAntidiagUniv n d → K) (y : finsuppAntidiagUniv n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (prodEqMul : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : FilterExpCondition_2 n → A), ∀ α, (z α : Ω) = (subst g.val (map j (submoduleSubfieldZMod_3 x))).coeff α ∧ (subst G.val (map f (submoduleSubfieldZMod_3 y))).coeff α = ψ (z α) ∧ (α ∉ finsuppAntidiagUniv n d → z α = 0) := by
  obtain ⟨G, hG⟩ := FinsuppAntidiagExtRatTheory.logLeNatAbs A g m1 prodEqMul
  choose m hm using h
  have e1 := ((constantCoeffEqAdd n A (submoduleSubfieldZMod_3 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((constantCoeffEqAdd n A (submoduleSubfieldZMod_3 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, FinsuppAntidiagExtRatTheory.mapSumMapMonomialGt] at e1
  rw [FinsuppAntidiagExtRatTheory.mapSumMapMonomialGt, funext hm] at e2
  have e3Impl : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (submoduleSubfieldZMod_3 fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [FinsuppAntidiagExtRatTheory.mapSumMapMonomialGt]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [e3Impl, FinsuppAntidiagExtRatTheory.mapSumMapMonomialGt, ← e2, coeff_map]
  · exact ((constantCoeffEqAdd n A _).2.2.1 G.val d (FinsuppAntidiagExtRatTheory.hom _)).coeff_eq_zero (mt FinsuppAntidiagExtRatTheory.asIdealEqP.2 a)
theorem FinsuppAntidiagExtRatTheory.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : CardNatAbsCondition H x) (l : H ≤ H') : CardNatAbsCondition H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem FinsuppAntidiagExtRatTheory.aevalIff {L : Type} [Field L] : CardNatAbsCondition (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem genAlgebraicClosureMap : MvPolynomialIsHomogeneousCondition_3 → UnivFilterCondition → NumberFieldExpCondition → PolynomialMvPolynomialCondition_8 → CharZeroAlgebraicClosureCondition := by
  intro constantCoeffEqAdd sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (finsuppAntidiagUniv n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ finsuppAntidiagUniv n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ finsuppAntidiagUniv n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, addMembership, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at addMembership
  obtain ⟨G, z, hz⟩ := FinsuppAntidiagExtRatTheory.starIdentity constantCoeffEqAdd j (algebraMap F L) x y g A ψ addMembership.2.1 addMembership.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ finsuppAntidiagUniv n d
  · have k := FinsuppAntidiagExtRatTheory.sMemEval j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) addMembership.1 hP (z α) (hQ α).1 (addMembership.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact FinsuppAntidiagExtRatTheory.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (FinsuppAntidiagExtRatTheory.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact FinsuppAntidiagExtRatTheory.up FinsuppAntidiagExtRatTheory.aevalIff (FinsuppAntidiagExtRatTheory.ackMembership H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ finsuppAntidiagUniv n d, c α))))
end SmoothHypersurfaces
