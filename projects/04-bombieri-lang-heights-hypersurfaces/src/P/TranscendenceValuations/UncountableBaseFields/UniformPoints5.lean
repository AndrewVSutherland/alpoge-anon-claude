import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.TrdegIntermediateFields.VanishingIdealIff
set_option autoImplicit false
namespace UniformPoints.ValueGroupValuationLeOneIffTheory.W
open UniformPoints.W UniformBounds Set
open UniformBoundedness.ReductionModP.J (evalInProof)

theorem uniformPoints_63 (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (symGt : UniformPoints.W.SubalgebraValuationCondition_3) (fixedFieldMemIcc : UniformPoints.W.NumberFieldSubmoduleCondition) (log : UniformPoints.W.EncArrCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.W.RangeSubmonoidEndCondition := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι _ ξ top s m g one rel comapIffValuation H
  refine submoduleIff_5.2 fun O hO => ?_
  have s0 : s ≠ 0 := aIdentity (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have inlInr_2 : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, hIsAlgebraicEqIsAlgebraicField, subInProof_48, addBound_2⟩ := comapIffValuation O hO.2
  obtain ⟨hOrd, hValuePos_27, hA⟩ := addBound_2.mem
  obtain ⟨mkSingle, baseSuppIdentity, -⟩ := addBound_2.aevalEqPolynomial
  obtain ⟨J0Impl, hJImpl⟩ := (vEqZero k K fg σ h baseSuppIdentity.tb).2 z D isHomogeneousIdentity
  have h0 : ∀ j, h j ≠ 0 := baseSuppIdentity.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', Pa k σ A O' → (g * ((∏ j, h j) / evalInProof D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (symGt k K fg σ h mkSingle baseSuppIdentity ∅ A β addBound_2).2 O' pa
    obtain ⟨a1, u, i, du, powMemMem⟩ := pa
    obtain ⟨comapInProof, valuationSubringInProof_7, ⟨π, un⟩, mulLePow, -⟩ := uniformBounds k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β hOrd)).eq_or_lt with e | e
    · obtain ⟨w, hOMembership_4, hw⟩ := H O' u h i du (.inl ⟨fun j n => hIsAlgebraicEqIsAlgebraicField (powMemMem j n), range_subset_iff.2 fun j => hIsAlgebraicEqIsAlgebraicField (hA j), c1 e⟩)
      obtain ⟨-, D', f', mvPolynomialIff⟩ := c1 e
      rw [hJImpl D' f' w] at hw
      refine ⟨intermediateFieldBound (t := 1) J0Impl hValuePos_27 hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((valuationLeProd O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (mvPolynomialIff a _ trivial (hOMembership_4 b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [natDegreeBound (h0 j), map_pow, e, one_pow, addBound_2.unit O' comapInProof.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have valueEqZero_14 : IsTranscendenceBasisValuation k O' (Function.update u i β) i := valuationEqOne_6 comapInProof.2 du.1 valuationSubringInProof_7 du.2.2 hValuePos_27 e
      have hUpdateIdentity_4 : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact hIsAlgebraicEqIsAlgebraicField hOrd
        · rw [Function.update_of_ne q]
          exact hIsAlgebraicEqIsAlgebraicField (powMemMem j q)
      have rangeLeStar : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := hIsAlgebraicEqIsAlgebraicField m
        exact ((fixedFieldMemIcc k K fg σ z D isHomogeneousIdentity ι ξ top s _ i one rel (range_subset_iff.2 hUpdateIdentity_4)).2 O' π valueEqZero_14 un).2.1 l a0
      have aevalIdentity_50 := H O' _ h i valueEqZero_14 (.inr fun j => by
        obtain ⟨a, singleIdentity⟩ := hUpdateIdentity_4 j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, singleIdentity]⟩)
      have hw := ((uniformBounds_2 k K fg σ z D isHomogeneousIdentity O' comapInProof).2.1 _ i m g 1 (mulLePow π un) (by rwa [Function.update_self])).1 aevalIdentity_50
      rw [hJImpl mkSingle baseSuppIdentity] at hw
      refine ⟨intermediateFieldBound J0Impl hValuePos_27 hw ((valuationBound_28 O' _ h _ i (uniformBounds k K fg σ O' _ i (mulLePow π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (rangeLeStar β hOrd hValuePos_27), fun j => ?_⟩
      rw [natDegreeBound (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (rangeLeStar _ (hA j) (h0 j))
  have i1Impl := ht2Impl k K fg σ z D isHomogeneousIdentity A (vanishingIdealIff baseSuppIdentity.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 subInProof_48
  have i2Impl := fun j => (natDegreeBound (h0 j)).1 (ht2Impl k K fg σ z D isHomogeneousIdentity A (vanishingIdealIff baseSuppIdentity.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 subInProof_48)
  have b1Impl := (O.valuation_le_one_iff β).2 (subInProof_48 β hOrd)
  rcases valuationIff k K fg σ z D isHomogeneousIdentity O hO with a | ⟨v, i, mvPolynomialInProof_181, un⟩
  · obtain ⟨w, hOMembership_4, hw⟩ := a (evalInProof D h / ∏ j, h j)
    refine ⟨w, hOMembership_4, valuationBound_18 (t := 1) J0Impl P0 hValuePos_27 inlInr_2 i1Impl (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (evalInProof D h))] at hw
  obtain ⟨-, elimInr_5, -, -, valuationIdentity_8, -⟩ := uniformBounds k K fg σ O v i mvPolynomialInProof_181
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨Dv, stepSub, -⟩, r⟩ := vEqZero k K fg σ v mvPolynomialInProof_181.1
    refine ⟨v, elimInr_5, valuationBound_18 J0Impl P0 hValuePos_27 inlInr_2 i1Impl q ?_⟩
    rw [(r z D isHomogeneousIdentity).2 Dv stepSub h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (valuationIdentity_8 Dv stepSub h).1 _
  rcases log k K fg σ z D isHomogeneousIdentity O v h i (s ^ 4) mvPolynomialInProof_181 un (fun j => ⟨subInProof_48 _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (i2Impl j))⟩) with a | ⟨i₀, y, valueEqZero_14, e, r⟩
  · exact ⟨v, elimInr_5, valuationBound_18 (t := 1) J0Impl P0 hValuePos_27 inlInr_2 i1Impl (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ valueEqZero_14 (.inr fun j => ?_)
  obtain ⟨a, singleIdentity⟩ := hIsAlgebraicEqIsAlgebraicField (hA j)
  obtain ⟨b, evalIdentity⟩ := hIsAlgebraicEqIsAlgebraicField (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, evalIdentity, c, e]⟩
  · exact ⟨a, b, by rw [singleIdentity, evalIdentity]; exact r j c⟩

end UniformPoints.ValueGroupValuationLeOneIffTheory.W
