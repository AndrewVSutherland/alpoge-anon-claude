import P.SiegelThetaBounds.ThetaMapImages.IsNoetherianRingIsAlgebraicCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open NumberField

theorem chartImpl {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, totalDegreeEqAeval, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem uniformBounds_9 : ValuationCondition_19 := by
  intro uniformPoints_3 fr hJImpl hH D C ζ z m₀ aevalIff_3
  classical
  obtain ⟨a, a0, ho, fx, detIdentity_2⟩ := zeta z.1
  obtain ⟨c, cl⟩ := existsNumberFieldSubalgebra (m₀ := m₀) uniformPoints_3 fr hJImpl hH z aevalIff_3 (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (submoduleSubmoduleZMod (C.r 3) Empty) = m at cl
  have pa := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.mul (.const a)
  obtain ⟨d, hd⟩ := (((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3)).mul ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 hinImpl hs sumBound hpr BinaryPolynomialImpl hk hQ => ?_⟩
  have := hinImpl.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, aevalIdentity_14, r⟩ := detIdentity_2 k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (PostCarrier.instLogDetMax_2 (W := submoduleResidueField C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => logLeC a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => PostCarrier.cardInProof_36
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        IsNoetherianRingIsAlgebraicCondition ζ (totalDegreeEqAeval (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .ackMembership
      (cl y k k₁ η U N v _ _ _ _ t B hinImpl hs le aevalIdentity_14 sumBound hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := submoduleResidueField C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, supportLeLog, g⟩ := hQ p (h p b).1
    obtain ⟨σ, valuationLtOne_6, x, commuteIdentity, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := chartImpl C hinImpl.1 O
    have f := fx O σ (valuationEqOne_16 O vp pp (h p b).2) valuationLtOne_6
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact supportLeLog.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, valuationBound⟩ := Finite.exists_max fun c => O.valuation (totalDegreeEqAeval (C.θ 3) c₀ y c - σ (totalDegreeEqAeval (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, valuationLtOne_6, f, fun _ => rfl, fun e => mv ?_, un, mem, valuationBound⟩
    have q : ∀ c, σ (totalDegreeEqAeval (C.θ 3) c₀ y c) = totalDegreeEqAeval (C.θ 3) c₀ y c := fun c => by
      have := valuationBound c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : snocLast := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨hinImpl.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨hinImpl.2.2.1, eqLocusFieldRingHomEq z f⟩, fun i j => ⟨hinImpl.2.2.2 i j, ?_⟩⟩ commuteIdentity).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end PureShimura.H.U
