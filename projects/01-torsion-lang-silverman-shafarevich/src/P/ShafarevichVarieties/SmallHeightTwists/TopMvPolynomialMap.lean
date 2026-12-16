import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.AlgebraicClosureExistsDegreeEqOfMemLifts

set_option autoImplicit false
open MvPolynomial NumberField
namespace SmoothHypersurfaces
open matrixCondition_9
theorem topMvPolynomialMap : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → MvPolynomialIsHomogeneousCondition_6 → CharZeroMvPolynomialCondition_9 → NumberFieldExpCondition → CharZeroAlgebraicClosureCondition → CharZeroIntermediateFieldCondition_30 := by
  intro eeImpl constantCoeffEqAdd gi fb baseSuppIdentity sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := eeImpl n d
  obtain ⟨ψ, valuationLtOne⟩ : ∃ ψ : Fin e.s → MvPolynomial (finsuppAntidiagUniv n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : finsuppAntidiagUniv n d → F), O.valuation (d : F) = 1 →
      (MvPolynomialSubtypeCondition O (submoduleSubfieldZMod_3 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (submoduleSubfieldZMod_3 X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (submoduleSubfieldZMod_3 y) (hom y) h).trans (and_congr comapIffValuation_2 (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((constantCoeffEqAdd n _ (submoduleSubfieldZMod_3 X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have fderivEqAdd : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuationIff_5.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ inlInr_2 go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((valuationLtOne F ⊤ y (fderivEqAdd (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (fderivEqAdd (Nat.cast_ne_zero.2 inlInr_2.ne')))).2
    exact (z ⟨l, mt (h _) (valuationIff_5.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuationIff_5]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, zModIff o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, iooCarrier, smImpl⟩ := (valuationLtOne K ⊤ x (fderivEqAdd (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => fderivEqAdd⟩
  replace smImpl := ((constantCoeffEqAdd n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 smImpl
  rw [iooCarrier] at smImpl
  obtain ⟨p, m, τ, f, g, ind, pairIdentity, al, fr⟩ := fb n d ℚ K (submoduleSubfieldZMod_3 x) _ d3 (hom x) smImpl ((Set.toFinite _).image _) fun T u O o v => ⟨submoduleSubfieldZMod_3 x, 1,
    (valuationLtOne K O x (valuationIff_5.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (constantCoeffEqAdd n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := baseSuppIdentity K _ e.s p m x ψ τ f top z ind pairIdentity fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, toAffinePoint, h3⟩ := ackBound a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr inlInr_2 go h ne => ?_⟩
  obtain ⟨H, H1, l1, l2Impl⟩ := h3 N |(discr F : ℝ)| inlInr_2 (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have finsuppAntidiagIffDegree : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → CardNatAbsCondition A t → CardNatAbsCondition B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => finsuppAntidiagIffDegree (l1 _ (h1 F y (N * d) hr (Nat.mul_pos inlInr_2 (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (valuationLtOne F O y (zModMatrix (mul_comm N d ▸ v))).1 (go O (zModMatrix v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans toAffinePoint, fun α => finsuppAntidiagIffDegree l2Impl (s α)⟩
end SmoothHypersurfaces
