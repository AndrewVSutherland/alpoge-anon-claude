module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Forms
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.BasisDerivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial ApplyEqIffEqSymmApplyValDivEqDivTheory Arithmetic.V.LastSumUnivCastSuccTheory

namespace AlgebraEqOfMemReplicateTheory
variable {t : ℕ}

private theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

variable (t) in
def unitsAlgebraMap (a : Fin t) : (FractionRingMvPolynomialCarrier_3 t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (FractionRingMvPolynomialCarrier_3 t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem algebraMapIdentity_332 (a : Fin t) :
    (unitsAlgebraMap t a : FractionRingMvPolynomialCarrier_3 t) = algebraMap (MvPolynomial (Fin t) ℚ) (FractionRingMvPolynomialCarrier_3 t) (X a) := rfl

variable (t) in
def replicateInProof : Fin (t + t + 1) → FractionRingMvPolynomialCarrier_3 t := imLmEqReLm (unitsAlgebraMap t)

variable (t) in
def mvPolynomialInProof_901 : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem aevalEqProd_7 {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (mvPolynomialInProof_901 t l)) = (∏ i, (w i : L)) • imLmEqReLm w := by
  refine fEqG_19 ?_ (fun i => ?_) fun i => ?_
  · simp [mvPolynomialInProof_901, map_prod]
  · rw [Pi.smul_apply, consSuccAppendRightEq, smul_eq_mul]
    simp [mvPolynomialInProof_901, castAddSucc, map_prod, mul_comm]
  · rw [Pi.smul_apply, consSuccAppendRightEq_2, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [mvPolynomialInProof_901, natAddSucc, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem aevalEqZero_83 {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (replicateInProof t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (imLmEqReLm w) q = 0 := by
  have hM : aeval (mvPolynomialInProof_901 t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (FractionRingMvPolynomialCarrier_3 t))).1 ?_
    have h1 := comp_aeval_apply (mvPolynomialInProof_901 t) (IsScalarTower.toAlgHom ℚ _ (FractionRingMvPolynomialCarrier_3 t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (FractionRingMvPolynomialCarrier_3 t) p =
        aeval (fun i => (unitsAlgebraMap t i : FractionRingMvPolynomialCarrier_3 t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [aevalEqProd_7, aevalEqAlgebraMap_2 hq, ← replicateInProof, h, mul_zero]
  have h3 := comp_aeval_apply (mvPolynomialInProof_901 t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, aevalEqProd_7, aevalEqAlgebraMap_2 hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem algebraMapMemIntermediateField_2 (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (FractionRingMvPolynomialCarrier_3 t) p ∈
      IntermediateField.adjoin ℚ (Set.range (replicateInProof t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨castAddSucc i, by simp [replicateInProof, algebraMapIdentity_332]⟩)

variable (t) in
theorem formsInProof_4 : (formsImpl ℚ t).IntermediateFieldAdjoinCondition_4 0 (replicateInProof t) := by
  refine ⟨(formsIffAeval (k := ℚ)).2 ⟨rfl, yIdentityEq _, aevalEqZero_61 _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (algebraMapMemIntermediateField_2 p) (algebraMapMemIntermediateField_2 q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (additiveToMul P).existsAlgebraMapRange (LogForms.Point.repInProof P)
    rw [hu, aevalEqAlgebraMap_2 hq, aevalEqZero_83 hq h, mul_zero]

variable (t) in
def mvPolynomialInProof_769 (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (castAddSucc a) + X (natAddSucc a) - X 0 - X 0

theorem mvPolynomialIsHomogeneous_45 (a : Fin t) : (mvPolynomialInProof_769 t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem oneIdentity_419 {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (imLmEqReLm w) (mvPolynomialInProof_769 t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (imLmEqReLm w) (mvPolynomialInProof_769 t a) := by
    simp only [mvPolynomialInProof_769, map_add, map_sub, aeval_X, consSuccAppendRightEq, consSuccAppendRightEq_2, yIdentityEq]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem formsMvPolynomial_2 : (formsImpl ℚ 2).AevalTrdegCondition (FractionRingMvPolynomialCarrier_3 2) (mvPolynomialInProof_769 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (formsIffAeval (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := existsOneNeZeroUnits he h0
  have hw := oneIdentity_419 hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (imLmEqReLm w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : imLmEqReLm w l = 1 := by
      rcases lIdentity_4 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (imLmEqReLm w))) :=
    (IntermediateField.adjoin ℚ (Set.range (imLmEqReLm w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (imLmEqReLm w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have hyqImpl : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [hyqImpl]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (unitsAlgebraMap 2 i : FractionRingMvPolynomialCarrier_3 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (FractionRingMvPolynomialCarrier_3 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def derivationInProof_45 (a : Fin t) : Derivation ℚ (FractionRingMvPolynomialCarrier_3 t) (FractionRingMvPolynomialCarrier_3 t) :=
  (unitsAlgebraMap t a : FractionRingMvPolynomialCarrier_3 t) • basisDerivation_5 t a

theorem derivationIdentity_63 (a : Fin t) : derivationInProof_45 t a (unitsAlgebraMap t a) = unitsAlgebraMap t a := by
  rw [derivationInProof_45, Derivation.smul_apply, algebraMapIdentity_332, basisDerivationIdentity, if_pos rfl, smul_eq_mul, mul_one]

theorem derivationIdentity_51 (a : Fin t) :
    derivationInProof_45 t a (unitsAlgebraMap t a : FractionRingMvPolynomialCarrier_3 t)⁻¹ = -(unitsAlgebraMap t a : FractionRingMvPolynomialCarrier_3 t)⁻¹ := by
  have h0 := (unitsAlgebraMap t a).ne_zero
  rw [Derivation.leibniz_inv, derivationIdentity_63, smul_eq_mul]
  field_simp

theorem formsMemAlgebraMap (a a' : Fin t) :
    (formsImpl ℚ t).value a' 0 (replicateInProof t) (derivationInProof_45 t a) ∈ (algebraMap ℚ (FractionRingMvPolynomialCarrier_3 t)).range := by
  rw [replicateInProof, valueIdentity_10, derivationInProof_45, Derivation.smul_apply]
  simp only [algebraMapIdentity_332, basisDerivationIdentity, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← algebraMapIdentity_332, inv_mul_cancel₀ (unitsAlgebraMap t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem oneLeValuation_8 {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have htermImpl : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := htermImpl c₀ f (hNeInProof 0)
  have h1 := htermImpl c₁ (D f) (hNeInProof 1)
  have h2 := htermImpl c₂ (D (D f)) (hNeInProof 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem powIdentity_17 (O : ValuationSubring (FractionRingMvPolynomialCarrier_3 t)) (hO : ∀ c : ℚ, algebraMap ℚ (FractionRingMvPolynomialCarrier_3 t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = castAddSucc a ∨ b = natAddSucc a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (derivationInProof_45 t a)).foldr (fun D g => D g)
      (aeval (fun l => replicateInProof t l / replicateInProof t b) (mvPolynomialInProof_769 t a))) := by
  set P := (unitsAlgebraMap t a : FractionRingMvPolynomialCarrier_3 t)
  have hP0 : P ≠ 0 := (unitsAlgebraMap t a).ne_zero
  have hP : derivationInProof_45 t a P = P := derivationIdentity_63 a
  have hQ : derivationInProof_45 t a P⁻¹ = -P⁻¹ := derivationIdentity_51 a
  have hf : aeval (fun l => replicateInProof t l / replicateInProof t b) (mvPolynomialInProof_769 t a) =
      P / replicateInProof t b + P⁻¹ / replicateInProof t b - 1 / replicateInProof t b - 1 / replicateInProof t b := by
    simp only [mvPolynomialInProof_769, map_add, map_sub, aeval_X, replicateInProof, consSuccAppendRightEq, consSuccAppendRightEq_2, yIdentityEq]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => replicateInProof t l / replicateInProof t 0) (mvPolynomialInProof_769 t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, replicateInProof, yIdentityEq, div_one, div_one, div_one]
    rw [hf']
    refine oneLeValuation_8 O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => replicateInProof t l / replicateInProof t (castAddSucc a)) (mvPolynomialInProof_769 t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, replicateInProof, consSuccAppendRightEq, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine oneLeValuation_8 O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => replicateInProof t l / replicateInProof t (natAddSucc a)) (mvPolynomialInProof_769 t a) =
        P * P + 1 - P - P := by
      rw [hf, replicateInProof, consSuccAppendRightEq_2, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine oneLeValuation_8 O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem formsMvPolynomial [NeZero t] : (formsImpl ℚ t).ValuationSubringAlgebraMapCondition_8 0 (replicateInProof t) (mvPolynomialInProof_769 t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = castAddSucc a ∨ b = natAddSucc a := by
    rcases lIdentity_4 b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := powIdentity_17 O hO a hb
  exact ⟨a, List.replicate n (derivationInProof_45 t a), fun D hD a' => (List.eq_of_mem_replicate hD) ▸ formsMemAlgebraMap a a', hn⟩

end AlgebraEqOfMemReplicateTheory

open AlgebraEqOfMemReplicateTheory in
theorem existsFormsMvPolynomial : ∃ ξ : Fin (2 + 2 + 1) → FractionRingMvPolynomialCarrier_3 2, (formsImpl ℚ 2).IntermediateFieldAdjoinCondition_4 0 ξ ∧
    (∀ a, (mvPolynomialInProof_769 2 a).IsHomogeneous 1) ∧ (formsImpl ℚ 2).AevalTrdegCondition (FractionRingMvPolynomialCarrier_3 2) (mvPolynomialInProof_769 2) ∧
    (formsImpl ℚ 2).ValuationSubringAlgebraMapCondition_8 0 ξ (mvPolynomialInProof_769 2) :=
  ⟨replicateInProof 2, formsInProof_4 2, mvPolynomialIsHomogeneous_45, formsMvPolynomial_2, formsMvPolynomial⟩

end Corollaries.LogCotangent
