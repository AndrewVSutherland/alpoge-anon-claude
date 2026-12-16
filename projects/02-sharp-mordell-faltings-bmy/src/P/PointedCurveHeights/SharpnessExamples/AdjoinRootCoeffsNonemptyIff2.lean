import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace arithmeticCondition_123
open IsDedekindDomain

section arithmeticAbelianHeights_3
variable {O : Type} [CommRing O] (G₀ : O[X])

def distBound_4 : O[X][X] := X ^ 2 - C G₀

variable {M : Type} [CommRing M] (i : O →+* M) (t z : M)

def lift (h : z ^ 2 = eval₂ i t G₀) : AdjoinRoot (distBound_4 G₀) →+* M :=
  AdjoinRoot.lift (eval₂RingHom i t) z (by simp [distBound_4, h])

lemma liftEqEval_2 (h : z ^ 2 = eval₂ i t G₀) (P Q : O[X]) :
    lift G₀ i t z h (AdjoinRoot.mk _ (C P + C Q * X)) = eval₂ i t P + eval₂ i t Q * z := by
  simp [lift]

lemma liftEqEval (h : z ^ 2 = eval₂ i t G₀) (P : O[X]) :
    lift G₀ i t z h (AdjoinRoot.of _ P) = eval₂ i t P := by
  simp [lift]

lemma liftEqZ (h : z ^ 2 = eval₂ i t G₀) : lift G₀ i t z h (AdjoinRoot.root _) = z := by
  simp [lift]

lemma distBoundMonic : (distBound_4 G₀).Monic := monic_X_pow_sub_C _ two_ne_zero

variable [Nontrivial O]

lemma distBoundIdentity_18 : (distBound_4 G₀).natDegree = 2 := natDegree_X_pow_sub_C

lemma idealBound_2 (r : AdjoinRoot (distBound_4 G₀)) :
    ∃ P Q : O[X], r = AdjoinRoot.mk _ (C P + C Q * X) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨(p %ₘ distBound_4 G₀).coeff 0, (p %ₘ distBound_4 G₀).coeff 1, ?_⟩
  have hNeInProof : distBound_4 G₀ ≠ 1 := by
    intro h; have := distBoundIdentity_18 G₀; rw [h] at this; simp at this
  have hdegImpl : (p %ₘ distBound_4 G₀).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (distBoundMonic G₀) hNeInProof
    rw [distBoundIdentity_18] at this; omega
  have h2 := eq_X_add_C_of_natDegree_le_one hdegImpl
  rw [add_comm, ← h2, AdjoinRoot.mk_eq_mk]
  refine ⟨p /ₘ distBound_4 G₀, ?_⟩
  have := modByMonic_add_div p (distBound_4 G₀)
  linear_combination (-1 : O[X][X]) * this

end arithmeticAbelianHeights_3

section Loc
variable {R K L : Type} [CommRing R] [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)

def intermediateFieldGt : Subring K where
  carrier := {f | ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]; linear_combination (φ b') * h + (φ b) * h'
  mul_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]; linear_combination (f' * φ b') * h + φ a * h'
  neg_mem' := by
    rintro f ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by simp only [map_neg]; linear_combination -h⟩

variable {φ ψ} (hvalImpl : ∀ f : K, f ∈ intermediateFieldGt φ ψ ∨ f⁻¹ ∈ intermediateFieldGt φ ψ)

def valuationSubringInProof_28 : ValuationSubring K := { intermediateFieldGt φ ψ with mem_or_inv_mem' := hvalImpl }

lemma valuationSubringIffMul {f : K} : f ∈ valuationSubringInProof_28 hvalImpl ↔ ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a := Iff.rfl

def adjoinRoot_9 (f : valuationSubringInProof_28 hvalImpl) : L :=
  ψ ((valuationSubringIffMul hvalImpl).1 f.2).choose / ψ ((valuationSubringIffMul hvalImpl).1 f.2).choose_spec.choose

variable (hφ : Function.Injective φ)
include hφ

lemma dIdentity_3 {f : K} {a b a' b' : R} (hb : ψ b ≠ 0) (h : f * φ b = φ a) (hb' : ψ b' ≠ 0)
    (h' : f * φ b' = φ a') : ψ a / ψ b = ψ a' / ψ b' := by
  have : a * b' = a' * b := hφ (by simp only [map_mul, ← h, ← h']; ring)
  rw [div_eq_div_iff hb hb', ← map_mul, this, map_mul]

lemma matrixZModEqCastRingHom (f : valuationSubringInProof_28 hvalImpl) {a b : R} (hb : ψ b ≠ 0) (h : f.1 * φ b = φ a) :
    adjoinRoot_9 hvalImpl f = ψ a / ψ b := by
  have hs := ((valuationSubringIffMul hvalImpl).1 f.2).choose_spec.choose_spec
  exact dIdentity_3 hφ hs.1 hs.2 hb h

def matrixZMod : valuationSubringInProof_28 hvalImpl →+* L where
  toFun := adjoinRoot_9 hvalImpl
  map_one' := by rw [matrixZModEqCastRingHom hvalImpl hφ 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [matrixZModEqCastRingHom hvalImpl hφ 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_mul' f f' := by
    obtain ⟨a, b, hb, h⟩ := (valuationSubringIffMul hvalImpl).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (valuationSubringIffMul hvalImpl).1 f'.2
    rw [matrixZModEqCastRingHom hvalImpl hφ f hb h, matrixZModEqCastRingHom hvalImpl hφ f' hb' h',
      matrixZModEqCastRingHom hvalImpl hφ (f * f') (a := a * a') (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, MulMemClass.coe_mul]
            linear_combination (f'.1 * φ b') * h + φ a * h')]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_add' f f' := by
    obtain ⟨a, b, hb, h⟩ := (valuationSubringIffMul hvalImpl).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (valuationSubringIffMul hvalImpl).1 f'.2
    rw [matrixZModEqCastRingHom hvalImpl hφ f hb h, matrixZModEqCastRingHom hvalImpl hφ f' hb' h',
      matrixZModEqCastRingHom hvalImpl hφ (f + f') (a := a * b' + a' * b) (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, map_add, AddMemClass.coe_add]
            linear_combination (φ b') * h + (φ b) * h')]
    rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring

lemma matrixZModIdentity_27 (a : R) (hm : φ a ∈ valuationSubringInProof_28 hvalImpl) : matrixZMod hvalImpl hφ ⟨φ a, hm⟩ = ψ a := by
  change adjoinRoot_9 hvalImpl _ = _
  rw [matrixZModEqCastRingHom hvalImpl hφ _ (a := a) (b := 1) (by simp) (by simp)]; simp

lemma matrixZModMembership (ℓ : L) (hℓ : ℓ ∈ (matrixZMod hvalImpl hφ).range) : ℓ⁻¹ ∈ (matrixZMod hvalImpl hφ).range := by
  obtain ⟨f, rfl⟩ := hℓ
  obtain ⟨a, b, hb, h⟩ := (valuationSubringIffMul hvalImpl).1 f.2
  change (adjoinRoot_9 hvalImpl f)⁻¹ ∈ _
  rw [matrixZModEqCastRingHom hvalImpl hφ f hb h]
  by_cases ha : ψ a = 0
  · rw [ha, zero_div, inv_zero]; exact zero_mem _
  have hφa : φ a ≠ 0 := fun h0 => ha (by rw [hφ (h0.trans (map_zero φ).symm), map_zero])
  have hm : φ b / φ a ∈ valuationSubringInProof_28 hvalImpl := (valuationSubringIffMul hvalImpl).2 ⟨b, a, ha, div_mul_cancel₀ _ hφa⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  change adjoinRoot_9 hvalImpl _ = _
  rw [matrixZModEqCastRingHom hvalImpl hφ _ ha (div_mul_cancel₀ _ hφa), inv_div]

end Loc

section PlaceImpl
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

abbrev ring : ValuationSubring F := w.maximalIdeal.valuationSubringAtPrime F

lemma isIntegralIff_3 (a : F) : a ∈ ring w ↔ w a ≤ 1 := by
  have : w a ≤ 1 ↔ w.maximalIdeal.valuation F a ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
  rw [this, ring, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

abbrev intermediateFieldResidueField : Type := IsLocalRing.ResidueField (ring w)

instance : Finite (intermediateFieldResidueField w) := by
  have : Finite (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.maximalIdeal.asIdeal (ring w)).toEquiv

abbrev finrankBound : ring w →+* intermediateFieldResidueField w := IsLocalRing.residue _

lemma finrankBoundIff_2 (a : ring w) : finrankBound w a = 0 ↔ w a.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  have h1 := (ring w).mem_nonunits_iff_exists_mem_maximalIdeal (a := a.1)
  rw [(ring w).mem_nonunits_iff_or, isIntegralIff_3] at h1
  by_cases h0 : a.1 = 0
  · have : a = 0 := Subtype.ext h0
    simp [this]
  have hpos : 0 < w a.1 := FinitePlace.pos_iff.2 h0
  rw [map_inv₀, not_le, one_lt_inv₀ hpos] at h1
  constructor
  · intro h
    rcases h1.2 ⟨a.2, h⟩ with h2 | h2
    · exact absurd h2 h0
    · exact h2
  · intro h
    obtain ⟨_, hm⟩ := h1.1 (Or.inr h)
    exact hm

lemma comapEqOne (p q : F[X]) (h : p ≠ 0 ∨ q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ P Q : (ring w)[X],
    p = C c * P.map (ring w).subtype ∧ q = C c * Q.map (ring w).subtype ∧
      (P.map (finrankBound w) ≠ 0 ∨ Q.map (finrankBound w) ≠ 0) := by
  classical
  have hNeInProof : (p.coeffs ∪ q.coeffs).Nonempty := by
    rcases h with h | h
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_left
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_right
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun d => w d) hNeInProof
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with hc | hc <;>
    · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; exact mem_support_iff.1 hn
  have hwc : 0 < w c := FinitePlace.pos_iff.2 hc0
  have hbound : ∀ r : F[X], (∀ n, r.coeff n ≠ 0 → r.coeff n ∈ p.coeffs ∪ q.coeffs) →
      ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring := by
    intro r hr d hd
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hd
    rw [coeff_C_mul]
    have : r.coeff n ≠ 0 := by intro h0; apply mem_support_iff.1 hn; rw [coeff_C_mul, h0, mul_zero]
    change _ ∈ ring w
    rw [isIntegralIff_3, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax _ (hr n this)
  have hp := hbound p (fun n hn => Finset.mem_union_left _ (coeff_mem_coeffs hn))
  have hq := hbound q (fun n hn => Finset.mem_union_right _ (coeff_mem_coeffs hn))
  have back : ∀ r : F[X], r = C c * (C c⁻¹ * r) := fun r => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have one : ∀ (r : F[X]) (hr : ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring) (n : ℕ),
      c = r.coeff n → ((C c⁻¹ * r).toSubring _ hr).map (finrankBound w) ≠ 0 := by
    intro r hr n hn h0
    have h1 : ((C c⁻¹ * r).toSubring _ hr).coeff n = 1 :=
      Subtype.ext (by rw [coeff_toSubring, coeff_C_mul, ← hn, inv_mul_cancel₀ hc0]; rfl)
    have := congrArg (fun P => P.coeff n) h0
    simp only [coeff_map, coeff_zero] at this
    rw [h1, map_one] at this
    exact one_ne_zero this
  refine ⟨c, hc0, (C c⁻¹ * p).toSubring _ hp, (C c⁻¹ * q).toSubring _ hq, ?_, ?_, ?_⟩
  · exact (back p).trans (congrArg _ (map_toSubring _ _ hp).symm)
  · exact (back q).trans (congrArg _ (map_toSubring _ _ hq).symm)
  · rcases Finset.mem_union.1 hc with hc' | hc'
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inl (one p hp n hn)
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inr (one q hq n hn)

end PlaceImpl

lemma evalIdentity_143 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : B) (G : ℤ[X]) :
    eval₂ f t (G.map (Int.castRingHom A)) = eval₂ (Int.castRingHom B) t G := by
  rw [eval₂_map]; congr 1; exact RingHom.ext_int _ _

theorem rangeEqIdeal : ArithmeticCondition_371 := by
  intro b F K _ _ _ _ G N x y w hG hN hH
  have existsSubring_4 := b.orderInProof_4
  have inlEqMvPolynomial := b.normal
  have hNF : (N : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hN; exact zero_ne_one hN
  obtain ⟨ofMulPow_2, hEvalRingHomEqBy, hNatDegreeIdentity_3⟩ := hG F hNF
  have hMulEqLeCeil : (N : intermediateFieldResidueField w) ≠ 0 := by
    rw [← map_intCast (finrankBound w), Ne, finrankBoundIff_2, not_lt]
    have : ((N : ring w) : F) = N := by push_cast; rfl
    rw [this, hN]
  obtain ⟨hAddLeOne_2, hAdjoinRoot_14, hAdjoinRoot_11⟩ := hG (intermediateFieldResidueField w) hMulEqLeCeil
  obtain ⟨L, _, _, submoduleInProof_41, yb, boundedDegree_138⟩ := existsSubring_4 (intermediateFieldResidueField w) (G.map (Int.castRingHom _))
  have hAdjoinRoot_5 := inlEqMvPolynomial F K _ x y ofMulPow_2 hEvalRingHomEqBy hNatDegreeIdentity_3 hH
  have hSubmoduleIdentity_74 := inlEqMvPolynomial (intermediateFieldResidueField w) L _ submoduleInProof_41 yb hAddLeOne_2 hAdjoinRoot_14 hAdjoinRoot_11 boundedDegree_138
  let hLocIdentity_8 : (ring w)[X] := G.map (Int.castRingHom _)
  let i : ring w →+* K := (algebraMap F K).comp (ring w).subtype
  let j : ring w →+* L := (algebraMap (intermediateFieldResidueField w) L).comp (finrankBound w)
  have hy : y ^ 2 = eval₂ i x hLocIdentity_8 := by rw [hH.2.1, aeval_def, evalIdentity_143, evalIdentity_143]
  have hyb : yb ^ 2 = eval₂ j submoduleInProof_41 hLocIdentity_8 := by rw [boundedDegree_138.2.1, aeval_def, evalIdentity_143, evalIdentity_143]
  obtain ⟨φ, hHasDerivAtEqDifferentiableAt⟩ : ∃ φ, φ = lift hLocIdentity_8 i x y hy := ⟨_, rfl⟩
  obtain ⟨ψ, differentiableOnInProof_13⟩ : ∃ ψ, ψ = lift hLocIdentity_8 j submoduleInProof_41 yb hyb := ⟨_, rfl⟩
  have hIdealEqAeval : ∀ P Q : (ring w)[X], φ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval x (P.map (ring w).subtype) + aeval x (Q.map (ring w).subtype) * y := by
    intro P Q; rw [hHasDerivAtEqDifferentiableAt, liftEqEval_2, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hAlgebraMapIdentity_87 : ∀ P Q : (ring w)[X], ψ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval submoduleInProof_41 (P.map (finrankBound w)) + aeval submoduleInProof_41 (Q.map (finrankBound w)) * yb := by
    intro P Q; rw [differentiableOnInProof_13, liftEqEval_2, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hφc : ∀ o : ring w, φ (AdjoinRoot.of _ (C o)) = algebraMap F K o := by
    intro o; rw [hHasDerivAtEqDifferentiableAt, liftEqEval, eval₂_C]; rfl
  have finsuppSingle_55 : ∀ o : ring w, ψ (AdjoinRoot.of _ (C o)) = algebraMap (intermediateFieldResidueField w) L (finrankBound w o) := by
    intro o; rw [differentiableOnInProof_13, liftEqEval, eval₂_C]; rfl
  have hMvPolynomialEqMkQ : φ (AdjoinRoot.of _ X) = x := by rw [hHasDerivAtEqDifferentiableAt, liftEqEval, eval₂_X]
  have hMvPolynomialIdentity_11 : ψ (AdjoinRoot.of _ X) = submoduleInProof_41 := by rw [differentiableOnInProof_13, liftEqEval, eval₂_X]
  have hAdjoinRootIdentity_2 : φ (AdjoinRoot.root _) = y := by rw [hHasDerivAtEqDifferentiableAt, liftEqZ]
  have hIsLocalizationIdentity_2 : ψ (AdjoinRoot.root _) = yb := by rw [differentiableOnInProof_13, liftEqZ]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨P, Q, rfl⟩ := idealBound_2 hLocIdentity_8 r
    rw [hIdealEqAeval] at hr
    obtain ⟨hP, hQ⟩ := hAdjoinRoot_5.2.1 _ _ hr
    rw [Polynomial.map_eq_zero_iff Subtype.val_injective] at hP hQ
    simp [hP, hQ]
  have hPNat : ∀ P Q : (ring w)[X], P.map (finrankBound w) ≠ 0 ∨ Q.map (finrankBound w) ≠ 0 →
      ψ (AdjoinRoot.mk _ (C P + C Q * X)) ≠ 0 := by
    intro P Q h h0
    rw [hAlgebraMapIdentity_87] at h0
    obtain ⟨h1, h2⟩ := hSubmoduleIdentity_74.2.1 _ _ h0
    tauto
  have evalEqNatDegree : ∀ (p q : F[X]) (c : F) (P Q : (ring w)[X]), p = C c * P.map (ring w).subtype →
      q = C c * Q.map (ring w).subtype →
        aeval x p + aeval x q * y = algebraMap F K c * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
    intro p q c P Q hp hq
    rw [hIdealEqAeval, hp, hq]; simp only [map_mul, aeval_C]; ring
  have hvalImpl : ∀ f : K, f ∈ intermediateFieldGt φ ψ ∨ f⁻¹ ∈ intermediateFieldGt φ ψ := by
    intro f
    by_cases hf : f = 0
    · left; rw [hf]; exact zero_mem _
    obtain ⟨⟨p, q, s, hs, hfsImpl⟩, -⟩ := hAdjoinRoot_5.2.2 f
    have hxs : aeval x s ≠ 0 := fun h0 => hH.1 ⟨s, hs, h0⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at hfsImpl
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at hfsImpl
      tauto
    obtain ⟨c₁, hc₁, S₁, S₂, hS₁, hS₂, hMatrixZModEqZMod⟩ := comapEqOne w s 0 (Or.inl hs)
    obtain ⟨c₂, hc₂, P, Q, hP, hQ, primeInProof_32⟩ := comapEqOne w p q hpq
    have e1 := evalEqNatDegree s 0 c₁ S₁ S₂ hS₁ hS₂
    have e2 := evalEqNatDegree p q c₂ P Q hP hQ
    simp only [map_zero, zero_mul, add_zero] at e1
    have hAlgebraMapNeRoot_5 : algebraMap F K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc₁
    have key : f * φ (AdjoinRoot.mk _ (C S₁ + C S₂ * X)) =
        algebraMap F K (c₂ / c₁) * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
      have h3 := hfsImpl
      rw [e1, e2] at h3
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hAlgebraMapNeRoot_5]
      linear_combination h3
    by_cases hc : w (c₂ / c₁) ≤ 1
    · left
      refine ⟨AdjoinRoot.of _ (C ⟨_, (isIntegralIff_3 w _).2 hc⟩) * AdjoinRoot.mk _ (C P + C Q * X),
        AdjoinRoot.mk _ (C S₁ + C S₂ * X), hPNat _ _ hMatrixZModEqZMod, ?_⟩
      rw [map_mul, hφc, key]
    · right
      have hc' : w (c₂ / c₁)⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      refine ⟨AdjoinRoot.of _ (C ⟨_, (isIntegralIff_3 w _).2 hc'⟩) * AdjoinRoot.mk _ (C S₁ + C S₂ * X),
        AdjoinRoot.mk _ (C P + C Q * X), hPNat _ _ primeInProof_32, ?_⟩
      have hcKImpl : algebraMap F K (c₂ / c₁) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero hc₂ hc₁)
      rw [map_mul, hφc]
      change _ = algebraMap F K (c₂ / c₁)⁻¹ * _
      rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hcKImpl, mul_left_comm, ← key, ← mul_assoc,
        inv_mul_cancel₀ hf, one_mul]
  have hmem : ∀ r, φ r ∈ valuationSubringInProof_28 hvalImpl := fun r => (valuationSubringIffMul hvalImpl).2 ⟨r, 1, by simp, by simp⟩
  have hconst : ∀ a : F, algebraMap F K a ∈ valuationSubringInProof_28 hvalImpl ↔ w a ≤ 1 := by
    intro a
    constructor
    · rintro ⟨c, b, hb, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at hlt; linarith
      have hlt' : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have hres : finrankBound w ⟨a⁻¹, (isIntegralIff_3 w _).2 hlt'.le⟩ = 0 := (finrankBoundIff_2 w _).2 hlt'
      have hbc : b = AdjoinRoot.of _ (C ⟨a⁻¹, (isIntegralIff_3 w _).2 hlt'.le⟩) * c := by
        apply hφ
        rw [map_mul, hφc, ← h]
        change _ = algebraMap F K a⁻¹ * _
        rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ha), one_mul]
      apply hb
      rw [hbc, map_mul, finsuppSingle_55, hres, map_zero, zero_mul]
    · intro ha
      have := hmem (AdjoinRoot.of _ (C ⟨a, (isIntegralIff_3 w _).2 ha⟩))
      rwa [hφc] at this
  let ρ := matrixZMod hvalImpl hφ
  have hAlgebraMapIdentity_57 : ∀ r, ρ ⟨φ r, hmem r⟩ = ψ r := fun r => matrixZModIdentity_27 hvalImpl hφ r (hmem r)
  have hsurj : Function.Surjective ρ := by
    let S : Subalgebra (intermediateFieldResidueField w) L :=
      { ρ.range.toSubsemiring with
        algebraMap_mem' := by
          intro c
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, by rw [hAlgebraMapIdentity_57, finsuppSingle_55]⟩ }
    let E : IntermediateField (intermediateFieldResidueField w) L :=
      S.toIntermediateField (fun ℓ hℓ => matrixZModMembership hvalImpl hφ ℓ hℓ)
    have hE : adjoin (intermediateFieldResidueField w) {submoduleInProof_41, yb} ≤ E := by
      rw [adjoin_le_iff]
      rintro ℓ (rfl | rfl)
      · exact ⟨⟨_, hmem (AdjoinRoot.of _ X)⟩, by rw [hAlgebraMapIdentity_57, hMvPolynomialIdentity_11]⟩
      · exact ⟨⟨_, hmem (AdjoinRoot.root _)⟩, by rw [hAlgebraMapIdentity_57, hIsLocalizationIdentity_2]⟩
    rw [boundedDegree_138.2.2] at hE
    intro ℓ
    exact hE (IntermediateField.mem_top (x := ℓ))
  have hx : x ∈ valuationSubringInProof_28 hvalImpl := hMvPolynomialEqMkQ ▸ hmem _
  have aevalInProof_83 : ρ ⟨x, hx⟩ = submoduleInProof_41 := by
    have : (⟨x, hx⟩ : valuationSubringInProof_28 hvalImpl) = ⟨φ (AdjoinRoot.of _ X), hmem _⟩ := Subtype.ext hMvPolynomialEqMkQ.symm
    rw [this, hAlgebraMapIdentity_57, hMvPolynomialIdentity_11]
  have hy' : y ∈ valuationSubringInProof_28 hvalImpl := hAdjoinRootIdentity_2 ▸ hmem _
  have aevalInProof_88 : ρ ⟨y, hy'⟩ = yb := by
    have : (⟨y, hy'⟩ : valuationSubringInProof_28 hvalImpl) = ⟨φ (AdjoinRoot.root _), hmem _⟩ := Subtype.ext hAdjoinRootIdentity_2.symm
    rw [this, hAlgebraMapIdentity_57, hIsLocalizationIdentity_2]
  refine ⟨valuationSubringInProof_28 hvalImpl, intermediateFieldResidueField w, L, inferInstance, inferInstance, inferInstance, ρ, hx, hy',
    inferInstance, hMulEqLeCeil, ⟨hconst, hsurj, ?_, ?_, ?_⟩, ?_⟩
  · ext ℓ
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hwa : w a ≤ 1 := (hconst a).1 (ha ▸ f.2)
      have : f = ⟨φ (AdjoinRoot.of _ (C ⟨a, (isIntegralIff_3 w _).2 hwa⟩)), hmem _⟩ :=
        Subtype.ext (ha.symm.trans (hφc ⟨a, (isIntegralIff_3 w _).2 hwa⟩).symm :)
      rw [this, hAlgebraMapIdentity_57, finsuppSingle_55]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, ⟨o.1, (hφc o).symm⟩, ?_⟩
      rw [hAlgebraMapIdentity_57, finsuppSingle_55]
  · rw [aevalInProof_83]
    rintro ⟨c, hc⟩
    exact boundedDegree_138.1 (hc ▸ isAlgebraic_algebraMap c)
  · rw [aevalInProof_83, hSubmoduleIdentity_74.1, hAdjoinRoot_5.1]
  · rw [aevalInProof_83, aevalInProof_88]
    exact boundedDegree_138

end arithmeticCondition_123

theorem arithmeticCondition_123 : ArithmeticCondition_371 := by
  exact arithmeticCondition_123.rangeEqIdeal

end Arithmetic.MilnorWood.SharpnessExamples
