module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.NeronModels.ValuativeCriterionExistence
public import P.FaltingsHeightBounds.GoodReduction.HaveIEssFiniteType2

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open NumberField Neron

private theorem regularOn_4 (h : CharZeroAlgebraMapCondition) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra AlgebraicClosureCarrier F] {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} (hψ : IsCompositumAlgebraMapCondition a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : RegularOn L O (natDegreeIdentity L φ x)) :
    RegularOn AlgebraicClosureCarrier O' (natDegreeIdentity AlgebraicClosureCarrier (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K AlgebraicClosureCarrier F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, natDegreeIdentity, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, natDegreeIdentity, neg_add_eq_zero] using this

public theorem dualAlgebraMap_2 : ValuationConditionCondition_52 := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, evalEqFderiv, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, evalEqFderiv, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.dualInProof_11 K (algebraMap K AlgebraicClosureCarrier)).2.1 s
  have actionInProof_13 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap AlgebraicClosureCarrier F (algebraMap K AlgebraicClosureCarrier d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.localRing z, v (ψ y) ≤ 1) → s.v (algebraMap K AlgebraicClosureCarrier c) * t ≤ 1 := by
    rintro v _ z ⟨hvImpl, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨hvImpl, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, actionInProof_13, hvImpl.const]⟩
      (regularOn_4 K₀.dualInProof_13 hψ le (by simpa [natDegreeIdentity, TopFormModel.algebraMapCoeff, mul_smul] using hc z))
    simp only [natDegreeIdentity, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, differentiableOnIdentity, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := ArithmeticAbelianHeightsCondition_12.haveIEssFiniteType_2 K _ _ w O _ m.isTranscendenceBasis hO differentiableOnIdentity
    obtain ⟨ν, v, j, hν, j₀, mapsToIdentity, hvImpl, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.dualInProof_6 K _ _ _).2.2 ((K₀.dualInProof_8 K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.dualInProof_6 AlgebraicClosureCarrier F _ _).2.2 fr.basis).1 (natDegreeIdentity AlgebraicClosureCarrier (ψ m.coeff) fun j => ψ (m.coord j))
    have finrankEqSubmodule : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id AlgebraicClosureCarrier F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 evalEqFderiv
    have fin : valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (finrankEqSubmodule j) mapsToIdentity ⟨hvImpl, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨hvImpl, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [valuationInProof_3, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := valuativeCriterionExistence K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, actionInProof_13, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end Arithmetic.AbelianHeights.SmoothPlaces
