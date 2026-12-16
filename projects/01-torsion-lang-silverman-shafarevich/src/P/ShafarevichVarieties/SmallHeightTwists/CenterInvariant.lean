import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.ToFunInvFun

set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces
open OfInjOnFinsuppAntidiagTheory

theorem OfInjOnFinsuppAntidiagTheory.algebIdentity (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {R K : Type} [CommRing R] [Field K] (f : R →+* K) (O : ValuationSubring K)
    (hO : ∀ x, f x ∈ O) (F : MvPolynomial (Fin n) R) (hF : IsSmoothForm F) : MvPolynomialSubtypeCondition O (map f F) := by
  refine ⟨map (f.codRestrict O hO) F, ?_, ((constantCoeffEqAdd n R F).2.2.2.2.2.1 O _).2.2.2.2 hF⟩
  rw [map_map]; rfl

theorem OfInjOnFinsuppAntidiagTheory.centerInvariant (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (ilImpl : CharZeroValuationSubringCondition) (ta : NumberFieldMvPolynomialCondition_11) (normedFieldEqNorm : ValuationSubringMvPolynomial_5) (la : NumberFieldHeightOneSpectrum_3) {n d : ℕ} (hd : 3 ≤ d)
    {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (H : ℝ) (G : MvPolynomial (Fin n) K) :
    ∃ U : Set (MvPolynomial (Fin n) K), U.Finite ∧ ∀ (F : MvPolynomial (Fin n) (S.integer K)) (g : GL (Fin n) K),
      F.IsHomogeneous d → IsSmoothForm F → subst g.val (map (algebraMap (S.integer K) K) F) = G →
      (∀ α, DerivationMvPolynomialCondition H (G.coeff α)) → ∃ u : GL (Fin n) (S.integer K), map (algebraMap (S.integer K) K) (subst (u⁻¹).val F) ∈ U := by
  obtain ⟨c', hc'⟩ := ta n d (Module.finrank ℚ K) (by omega)
  by_cases hG : G.IsHomogeneous d ∧ IsSmoothForm G ∧ ∀ α, DerivationMvPolynomialCondition H (G.coeff α)
  swap
  · refine ⟨∅, Set.finite_empty, fun F g h1 h2 h3 h4 => (hG ⟨?_, ?_, h4⟩).elim⟩
    · rw [← h3]; exact (constantCoeffEqAdd n K _).2.2.1 _ _ (h1.map _)
    · rw [← h3]; exact (constantCoeffEqAdd n K _).2.2.2.2.1 g (((constantCoeffEqAdd n (S.integer K) F).2.2.2.2.2.1 K _).2.2.2.2 h2)
  obtain ⟨b, D, hb, hD, -, t1, t2, -⟩ := hc' K G (max H 1) le_rfl (le_max_right _ _) hG.1 hG.2.1 fun α =>
    ⟨⟨1, one_pos, by rw [Nat.cast_one]; exact le_max_right _ _, by rw [Nat.cast_one, one_mul]; exact (hG.2.2 α).1⟩,
      fun ι => ((hG.2.2 α).2 ι).trans (le_max_left _ _)⟩
  obtain ⟨T, hT⟩ := la n (d * D) K S (Nat.mul_pos (by omega) hD)
  refine ⟨(fun g₀ : GL (Fin n) K => subst g₀.val (C ((b : K) ^ d) * G)) '' T, T.finite_toSet.image _,
    fun F g h1 h2 h3 _ => ?_⟩
  obtain ⟨g', hg'⟩ := evalIff (b : K) (Nat.cast_ne_zero.2 hb.ne') g
  have h1Impl := h1.map (algebraMap (S.integer K) K)
  have e : subst g'.val (map (algebraMap (S.integer K) K) F) = C ((b : K) ^ d) * G := by
    rw [← h3, hg']; exact (constantCoeffEqAdd n K _).2.2.2.1 _ _ d h1Impl
  have loc : ∀ v ∉ S, ∀ i j, ((d * D : ℕ) : K) * g'.val i j ∈ (v.valuation K).valuationSubring ∧
      ((d * D : ℕ) : K) * (g'⁻¹).val i j ∈ (v.valuation K).valuationSubring := by
    intro v hvImpl
    have hO : ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ (v.valuation K).valuationSubring :=
      fun x => S.integer_valuation_le_one K x hvImpl
    obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := normedFieldEqNorm n d K (v.valuation K).valuationSubring _ h1Impl
    refine toNNRealSubmodule g' _ hd (natCast_mem _ _) (fun α => ⟨?_, ?_⟩) ?_ ?_
    · rw [coeff_map]; exact hO _
    · rw [e]
      exact (ilImpl.1 K 1 _ one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact t1 α⟩ _ (by rw [Nat.cast_one, map_one])
    · rw [Nat.cast_mul]; exact n2Impl _ _ (natCast_mem _ _) (n1 (algebIdentity constantCoeffEqAdd _ _ hO F h2))
    · rw [Nat.cast_mul, mul_comm]
      refine (normedFieldEqNorm n d K _ _ ((constantCoeffEqAdd n K _).2.2.1 _ _ h1Impl)).2.1 _ _ (natCast_mem _ _) ?_
      rw [e]; exact t2 _
  obtain ⟨g₀, hg₀, u, hu⟩ := hT g'⁻¹ fun i j =>
    ⟨fun v hvImpl => (loc v hvImpl i j).2, fun v hvImpl => by rw [inv_inv]; exact (loc v hvImpl i j).1⟩
  refine ⟨u, g₀, hg₀, ?_⟩
  show subst g₀.val (C ((b : K) ^ d) * G) = _
  rw [((constantCoeffEqAdd n (S.integer K) F).2.2.2.2.2.1 K _).1, ← e, (constantCoeffEqAdd n K _).2.1, toFunInvFun _ g' g₀ u hu]

theorem measureToFinsetMap : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_11 → ValuationSubringMvPolynomial_5 → NumberFieldHeightOneSpectrum_3 → NumberFieldFinrankCondition_6 → MatrixHcritCondition := by
  intro constantCoeffEqAdd ilImpl ta normedFieldEqNorm la measureInProof_2 n d hd K _ _ S hS
  have hN : 0 < ∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal := Finset.prod_pos fun w _ =>
    Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have sub : ∀ O : ValuationSubring K, O.valuation ((∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 →
      ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ O := by
    intro O hO x
    rcases (ilImpl.2 K).1 O with rfl | ⟨v, rfl⟩
    · exact ValuationSubring.mem_top _
    · exact S.integer_valuation_le_one K x fun hvImpl => (ilImpl.2 K).2 hS.toFinset v (hS.mem_toFinset.2 hvImpl) hO
  generalize (∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal) = N at hN sub
  obtain ⟨c, hc⟩ := measureInProof_2 n d (Module.finrank ℚ K) hd
  have hc := hc K rfl N
  generalize (c * ((N : ℝ) * |(discr K : ℝ)|) ^ c : ℝ) = H at hc
  choose U hU hU' using centerInvariant constantCoeffEqAdd ilImpl ta normedFieldEqNorm la (n := n) hd S H
  have hf := mvPolynomialMembership_23 (n := n) d _ (NumberField.Embeddings.finite_of_norm_le K ℂ H)
  refine ⟨_, (hf.biUnion fun G _ => hU G).preimage
    (map_injective (algebraMap (S.integer K) K) Subtype.val_injective).injOn, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := hc (map (algebraMap (S.integer K) K) F) hN (h1.map _) fun O hO => algebIdentity constantCoeffEqAdd _ O (sub O hO) F h2
  obtain ⟨u, hu⟩ := hU' _ F g h1 h2 rfl hg
  refine ⟨subst (u⁻¹).val F, Set.mem_iUnion₂.2 ⟨_, ⟨(constantCoeffEqAdd n K _).2.2.1 _ _ (h1.map _), hg⟩, hu⟩, u, ?_⟩
  rw [(constantCoeffEqAdd n (S.integer K) F).2.1, u.inv_mul, (constantCoeffEqAdd n (S.integer K) F).1]

end SmoothHypersurfaces
