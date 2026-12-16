module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace ValuationComapCondition_2

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def OfEquivEquivCondition (ω : Ω[F⁄AlgebraicClosureCarrier]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D AlgebraicClosureCarrier F (T i)

variable {v T}

theorem wittVector_12 : OfEquivEquivCondition v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem OfEquivEquivCondition.add {ω ω' : Ω[F⁄AlgebraicClosureCarrier]} (h : OfEquivEquivCondition v T ω) (h' : OfEquivEquivCondition v T ω') : OfEquivEquivCondition v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem OfEquivEquivCondition.smul {ω : Ω[F⁄AlgebraicClosureCarrier]} (h : OfEquivEquivCondition v T ω) {c : F} (hc : v c ≤ 1) : OfEquivEquivCondition v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem OfEquivEquivCondition.existsCharZeroIsAlgClosed {ω : Ω[F⁄AlgebraicClosureCarrier]} (h : OfEquivEquivCondition v T ω) : OfEquivEquivCondition v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem sumMembership_4 {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄AlgebraicClosureCarrier]} (h : ∀ i ∈ s, OfEquivEquivCondition v T (ω i)) :
    OfEquivEquivCondition v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => OfEquivEquivCondition.add) wittVector_12 h

variable (v T) in
def subringInProof_178 : Subring F where
  carrier := {f | v f ≤ 1 ∧ OfEquivEquivCondition v T (D AlgebraicClosureCarrier F f)}
  zero_mem' := ⟨by simp, by simpa using wittVector_12⟩
  one_mem' := ⟨by simp, by simpa using wittVector_12⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.existsCharZeroIsAlgClosed⟩

theorem subringIff_34 {f : F} : f ∈ subringInProof_178 v T ↔ v f ≤ 1 ∧ OfEquivEquivCondition v T (D AlgebraicClosureCarrier F f) := Iff.rfl

theorem fMemSubring {f b : F} (hf : v f ≤ 1) (hb : b ∈ subringInProof_178 v T) (hb1 : v b = 1)
    (hfb : f * b ∈ subringInProof_178 v T) : f ∈ subringInProof_178 v T := by
  refine ⟨hf, ?_⟩
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D AlgebraicClosureCarrier F f = b⁻¹ • (D AlgebraicClosureCarrier F (f * b) - f • D AlgebraicClosureCarrier F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb0Impl, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).existsCharZeroIsAlgClosed).smul (by rw [map_inv₀, hb1, inv_one])

theorem subringMembership_96 {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ subringInProof_178 v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem algebraMapMemSubring_3 {c : AlgebraicClosureCarrier} (h : v (algebraMap AlgebraicClosureCarrier F c) ≤ 1) : algebraMap AlgebraicClosureCarrier F c ∈ subringInProof_178 v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact wittVector_12⟩

theorem aevalMemAdjoin {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ subringInProof_178 v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ subringInProof_178 v T) : aeval y p ∈ subringInProof_178 v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem mvPolynomialMemSubring_3 {P : MvPolynomial (Fin g) AlgebraicClosureCarrier} (hT : ∀ i, T i ∈ subringInProof_178 v T)
    (hP : ∀ d, algebraMap AlgebraicClosureCarrier F (P.coeff d) ∈ subringInProof_178 v T) : MvPolynomial.aeval T P ∈ subringInProof_178 v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem kaehlerDifferentialEqSum (p : F[X]) (y : F) : D AlgebraicClosureCarrier F (p.eval y) =
    (p.derivative.eval y) • D AlgebraicClosureCarrier F y + p.sum fun i c => y ^ i • D AlgebraicClosureCarrier F c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_smul, Polynomial.sum_add_index]
    · abel
    · intro i
      simp
    · intro i a b
      rw [map_add, smul_add]
  | monomial n c =>
    rw [eval_monomial, derivative_monomial, eval_monomial, Polynomial.sum_monomial_index]
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      congr 1
      simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc]
    · simp

theorem mvPolynomialAevalX {s : FieldPointAbsoluteValueStrictData} (hplImpl : ArithmeticCondition_4 s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) AlgebraicClosureCarrier, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T) = ⊤) (hG : ContinuousOnPtsCondition s.v v T) : OrthonormalCondition v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra hNeInProof
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNeInProof
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ subringInProof_178 v T := fun i => subringMembership_96 (hmem i)
    have hc : ∀ c : AlgebraicClosureCarrier, s.v c ≤ 1 → algebraMap AlgebraicClosureCarrier F c ∈ subringInProof_178 v T := fun c hc =>
      algebraMapMemSubring_3 (by rw [hplImpl.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := mvPolynomialMemSubring_3 hT fun d => hc _ (hab d).2
    have ha := mvPolynomialMemSubring_3 hT fun d => hc _ (hab d).1
    exact (fMemSubring hx hb hb1 (hxb ▸ ha)).2

theorem algebraMapInProof_122 {E : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [Algebra E F] [IsScalarTower AlgebraicClosureCarrier E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : IsIntegralAlgebraMapCondition E v y) (hT : OrthonormalCondition (v.comap (algebraMap E F)) T) : OrthonormalCondition v (algebraMap E F ∘ T) := by
  obtain ⟨hIsIntegralIdentity_2, hIntermediateFieldEqTop_9, hcoeff, hderImpl⟩ := hy
  set S := subringInProof_178 v (algebraMap E F ∘ T)
  have hcoefImpl : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map AlgebraicClosureCarrier AlgebraicClosureCarrier E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have hmonImpl := minpoly.monic hIsIntegralIdentity_2
    have hn := minpoly.natDegree_pos hIsIntegralIdentity_2
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hmonImpl.coeff_natDegree, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    have h2 : v (y ^ (minpoly E y).natDegree) ≤ v y ^ ((minpoly E y).natDegree - 1) := by
      rw [h1, Valuation.map_neg]
      refine v.map_sum_le fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hi' : i ≤ (minpoly E y).natDegree - 1 := by
        have := Finset.mem_range.1 hi
        omega
      calc v (algebraMap E F ((minpoly E y).coeff i)) * v y ^ i ≤ 1 * v y ^ ((minpoly E y).natDegree - 1) :=
            mul_le_mul' (hcoeff i) (pow_le_pow_right₀ hlt.le hi')
        _ = _ := one_mul _
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  have hDy : OfEquivEquivCondition v (algebraMap E F ∘ T) (D AlgebraicClosureCarrier F y) := by
    have h := kaehlerDifferentialEqSum ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at hderImpl
      simp at hderImpl
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have hAevalIdentity_51 : D AlgebraicClosureCarrier F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D AlgebraicClosureCarrier F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [hAevalIdentity_51]
    refine OfEquivEquivCondition.smul (OfEquivEquivCondition.existsCharZeroIsAlgClosed ?_) (by rw [map_inv₀, hderImpl, inv_one])
    rw [Polynomial.sum_def]
    refine sumMembership_4 _ fun i _ => ?_
    rw [coeff_map]
    exact (hcoefImpl _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, hDy⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom AlgebraicClosureCarrier E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional hIsIntegralIdentity_2
      rw [hIntermediateFieldEqTop_9] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom AlgebraicClosureCarrier E F) =
        IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom AlgebraicClosureCarrier E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := aevalMemAdjoin hyS fun i => hcoefImpl _ (hab i).2
    have ha := aevalMemAdjoin hyS fun i => hcoefImpl _ (hab i).1
    exact (fMemSubring hx hb hb1 (hxb ▸ ha)).2

end ValuationComapCondition_2

public theorem algebraMapInProof_41 : ArithmeticAbelianHeightsCondition_251 := by
  intro _ scaleInProof_5 errInProof_16 numInProof_6
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T hplImpl hy hT
    exact ValuationComapCondition_2.algebraMapInProof_122 (numInProof_6 E F s v y hplImpl hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨hplImpl, hrep⟩ := errInProof_16 AlgebraicClosureCarrier F g T s s.v v (scaleInProof_5 s).1 htop hG
    exact ValuationComapCondition_2.mvPolynomialAevalX hplImpl hrep htop hG

end Arithmetic.AbelianHeights.Dual
