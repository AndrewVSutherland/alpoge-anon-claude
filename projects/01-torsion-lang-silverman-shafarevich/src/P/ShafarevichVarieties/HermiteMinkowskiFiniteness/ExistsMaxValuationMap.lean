import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.Bound

set_option autoImplicit false
open MvPolynomial Matrix IsLocalRing
namespace SmoothHypersurfaces

theorem valuationSubringMvPolynomial.resultantIffRoots (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n d : ℕ} {L : Type} [Field L] (O : ValuationSubring L) {G : MvPolynomial (Fin n) L} {g h : Matrix (Fin n) (Fin n) L}
    (d3 : 3 ≤ d) (hG : G.IsHomogeneous d) (c : MvPolynomialSubtypeCondition O G) (c' : MvPolynomialSubtypeCondition O (subst h G)) (e : h * g = 1) {p : Fin n × Fin n}
    (valuationBound : ∀ i j, O.valuation (g i j) ≤ O.valuation (g p.1 p.2)) {μ : O.ValueGroup} (b : ∀ i j, O.valuation (h i j) ≤ μ) (p1 : 1 < O.valuation (g p.1 p.2)) :
    O.valuation (g p.1 p.2) < μ := by
  have p0 := zero_lt_one.trans p1
  replace c : ∀ α, G.coeff α ∈ O := by
    obtain ⟨G₀, rfl, -⟩ := c
    intro α
    rw [coeff_map]
    exact (G₀.coeff α).2
  obtain ⟨F₀, e0, smImpl⟩ := c'
  obtain ⟨x, ex⟩ : ∃ x : Fin n → O, O.subtype ∘ x = fun i => g i p.2 * (g p.1 p.2)⁻¹ :=
    ⟨fun i => ⟨g i p.2 * (g p.1 p.2)⁻¹, (O.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀]; exact mul_inv_le_one_of_le₀ (valuationBound _ _) zero_le)⟩, rfl⟩
  have hx : ∀ k, O.valuation ((h *ᵥ (O.subtype ∘ x)) k) ≤ (O.valuation (g p.1 p.2))⁻¹ := fun k => by
    rw [ex, show (h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) k = (h * g) k p.2 * (g p.1 p.2)⁻¹ by
      simp [mulVec, dotProduct, mul_apply, Finset.sum_mul, mul_assoc], e, map_mul, map_inv₀, one_apply]
    refine mul_le_of_le_one_left' ?_
    split_ifs <;> simp
  have r : ∀ P : MvPolynomial (Fin n) O, O.valuation (eval (O.subtype ∘ x) (map O.subtype P)) < 1 → eval₂ (residue O) (residue O ∘ x) P = 0 := fun P p => by
    rw [eval_map, ← eval₂_comp] at p
    rw [← eval₂_comp, residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff _).2 p
  have i1Impl : (O.valuation (g p.1 p.2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  have ev : ∀ y : Fin n → L, eval y (subst h G) = eval (h *ᵥ y) G := fun y => by
    have : (aeval y : MvPolynomial (Fin n) L →ₐ[L] L).comp (aeval fun i => ∑ j, C (h i j) * X j) = aeval (h *ᵥ y) :=
      algHom_ext fun i => by simp [mulVec, dotProduct]
    exact AlgHom.congr_fun this G
  refine not_le.1 fun hc => ?_
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 + 1 + 1 := ⟨d - 3, by omega⟩
  have z := smImpl _ (residue O) (residue O ∘ x) (r _ (by
    rw [e0, ev]
    exact (ArithmeticActionSpanBoundCondition.bound O hG c hx).trans_lt (pow_lt_one₀ zero_le i1Impl (by omega)))) fun j => r _ (by
    rw [← pderiv_map, e0, (constantCoeffEqAdd n L G).2.2.2.2.2.2.2.1]
    refine lt_of_le_of_lt (b := O.valuation (g p.1 p.2) * (O.valuation (g p.1 p.2))⁻¹ ^ (d + 1 + 1))
      (O.valuation.map_sum_le fun i _ => (map_mul _ _ _).trans_le (mul_le_mul' ((b i j).trans hc) (ArithmeticActionSpanBoundCondition.bound O hG.pderiv
        (fun α => coeff_pderiv G α ▸ mul_mem (c _) (add_mem (natCast_mem O _) (one_mem O))) hx))) ?_
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ p0.ne', one_mul]
    exact pow_lt_one₀ zero_le i1Impl (by omega))
  refine ((O.valuation_lt_one_iff (x p.1)).1 ((residue_eq_zero_iff _).1 (congrFun z p.1))).ne ?_
  rw [show (x p.1 : L) = g p.1 p.2 * (g p.1 p.2)⁻¹ from congrFun ex p.1, map_mul, map_inv₀, mul_inv_cancel₀ p0.ne']

theorem existsMaxValuationMap : MvPolynomialIsHomogeneousCondition_3 → CosSinDistCondition := by
  intro constantCoeffEqAdd n d L _ O F g d3 hF c c' i j
  have : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  obtain ⟨p, u⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation (g.val p.1 p.2)
  obtain ⟨q, w⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation ((g⁻¹).val p.1 p.2)
  have a := valuationSubringMvPolynomial.resultantIffRoots constantCoeffEqAdd O d3 ((constantCoeffEqAdd n L F).2.2.1 _ d hF) c' (by rwa [(constantCoeffEqAdd n L F).2.1, g.mul_inv, (constantCoeffEqAdd n L F).1]) g.inv_mul (fun i j => u (i, j)) fun i j => w (i, j)
  have b := valuationSubringMvPolynomial.resultantIffRoots constantCoeffEqAdd O d3 hF c c' g.mul_inv (fun i j => w (i, j)) fun i j => u (i, j)
  exact ⟨(O.valuation_le_one_iff _).1 ((u (i, j)).trans (not_lt.1 fun h => (a h).not_gt (b (h.trans (a h))))),
    (O.valuation_le_one_iff _).1 ((w (i, j)).trans (not_lt.1 fun h => (b h).not_gt (a (h.trans (b h)))))⟩

end SmoothHypersurfaces
