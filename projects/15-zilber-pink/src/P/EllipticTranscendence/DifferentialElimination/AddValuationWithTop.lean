import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation
import P.EllipticTranscendence.DifferentialElimination.AddValuationWithTop2
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.Bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Polynomial IntermediateField

theorem transcendentalInProof_22 {zilberPinkHeightsIdentity K : Type*} [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]
    (ddImpl : Derivation zilberPinkHeightsIdentity K K) {x : K} (hx : ddImpl x ≠ 0) : Transcendental zilberPinkHeightsIdentity x := by
  intro halg
  have hint : IsIntegral zilberPinkHeightsIdentity x := halg.isIntegral
  have hsep : (minpoly zilberPinkHeightsIdentity x).Separable := (minpoly.irreducible hint).separable
  have h := ddImpl.map_aeval (minpoly zilberPinkHeightsIdentity x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval zilberPinkHeightsIdentity x)))

theorem finiteDimensionalInProof_35 {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K] {s x : K}
    (hs : Transcendental zilberPinkHeightsIdentity s) (hK : FiniteDimensional zilberPinkHeightsIdentity⟮s⟯ K) (hx : Transcendental zilberPinkHeightsIdentity x) :
    FiniteDimensional zilberPinkHeightsIdentity⟮x⟯ K := by
  have hbs : IsTranscendenceBasis zilberPinkHeightsIdentity (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin zilberPinkHeightsIdentity {s}) (S := zilberPinkHeightsIdentity⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis zilberPinkHeightsIdentity (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have hsIImpl : IsIntegral zilberPinkHeightsIdentity⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin zilberPinkHeightsIdentity⟮x⟯ {s}
  have h1 : FiniteDimensional zilberPinkHeightsIdentity⟮x⟯ E := IntermediateField.adjoin.finiteDimensional hsIImpl
  have hle : zilberPinkHeightsIdentity⟮s⟯ ≤ E.restrictScalars zilberPinkHeightsIdentity :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower zilberPinkHeightsIdentity⟮s⟯ (E.restrictScalars zilberPinkHeightsIdentity) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars zilberPinkHeightsIdentity) K :=
    Module.Finite.of_restrictScalars_finite zilberPinkHeightsIdentity⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem pEqZero_3 {zilberPinkHeightsIdentity K : Type*} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K] {l : K}
    (hl : Transcendental zilberPinkHeightsIdentity l) (hAlgebraMapNeZero : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : zilberPinkHeightsIdentity[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hAlgebraMapNeZero)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap zilberPinkHeightsIdentity K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap zilberPinkHeightsIdentity K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := zilberPinkHeightsIdentity) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def withTopInProof_2 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem withTopBound_5 (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : withTopInProof_2 w b ≤ withTopInProof_2 w a := by
  unfold withTopInProof_2
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def addValuationWithTop_2 (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (withTopInProof_2 w) (by simp [withTopInProof_2]) (by simp [withTopInProof_2])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (withTopBound_5 w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (withTopBound_5 w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold withTopInProof_2
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem withTopIdentity (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : addValuationWithTop_2 w z = withTopInProof_2 w z := rfl

theorem iffUnfoldWithTop (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ addValuationWithTop_2 w z ↔ w z ≤ 1 := by
  rw [withTopIdentity]; unfold withTopInProof_2
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem normAeval {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K] {s : K}
    (hK : FiniteDimensional zilberPinkHeightsIdentity⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimates.G.AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) s v π →
      0 ≤ v y) :
    ∃ p : zilberPinkHeightsIdentity[X], ((Algebra.norm zilberPinkHeightsIdentity⟮s⟯ y : zilberPinkHeightsIdentity⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin zilberPinkHeightsIdentity {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton zilberPinkHeightsIdentity s⟩ : A) : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin zilberPinkHeightsIdentity {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have hByIdentity_823 : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap zilberPinkHeightsIdentity K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A zilberPinkHeightsIdentity⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension zilberPinkHeightsIdentity⟮s⟯ K
  have hAle : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← iffUnfoldWithTop]
    refine hy (addValuationWithTop_2 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := hAle P (algebraMap zilberPinkHeightsIdentity A c)
      have h2 := hAle P (algebraMap zilberPinkHeightsIdentity A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap zilberPinkHeightsIdentity K c) * P.valuation K (algebraMap zilberPinkHeightsIdentity K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap zilberPinkHeightsIdentity K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [withTopIdentity, withTopInProof_2, this]; simp
    · rw [iffUnfoldWithTop]
      exact hAle P ⟨s, Algebra.self_mem_adjoin_singleton zilberPinkHeightsIdentity s⟩
    · rw [withTopIdentity, withTopInProof_2, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm zilberPinkHeightsIdentity⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have hamem : (a : K) ∈ Algebra.adjoin zilberPinkHeightsIdentity {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hamem
  obtain ⟨p, hp⟩ := hamem
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Polynomial IntermediateField

theorem orderNonneg {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem gamNonpos {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (gam v x 0) ≤ 0 := by
  unfold gam; split_ifs with h
  · exact h.le
  · simp

theorem hfinFiniteDimensional (hG : IsogenyEstimates.G.CharZeroTranscendentalCondition_12) : IsogenyEstimates.M.AlgebraicNumbersIsCMCondition := by
  intro zilberPinkHeightsIdentity K _ _ _ _ s ddImpl l l' hsetImpl hValueNeZero_41 hOneDistinct_3 Ψ hΨ
  obtain ⟨hs, hfin, hdl, hAlgebraMapNeZero, hl1Impl⟩ := hsetImpl
  have hfin' : FiniteDimensional zilberPinkHeightsIdentity⟮s⟯ K := hfin
  have htlImpl : Transcendental zilberPinkHeightsIdentity l := transcendentalInProof_22 ddImpl hdl
  have hLinearIndependentGtAeval : ddImpl l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hAlgebraMapNeZero))) hdl
  have hLinearIndependentEqSubtype := transcendentalInProof_22 ddImpl hLinearIndependentGtAeval
  have depInProof_134 : FiniteDimensional zilberPinkHeightsIdentity⟮l⟯ K := finiteDimensionalInProof_35 hs hfin' htlImpl
  have hFiniteDimensionalIdentity_8 : FiniteDimensional zilberPinkHeightsIdentity⟮l⁻¹⟯ K := finiteDimensionalInProof_35 hs hfin' hLinearIndependentEqSubtype
  have loc : ∀ t : K, Transcendental zilberPinkHeightsIdentity t → FiniteDimensional zilberPinkHeightsIdentity⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimates.G.AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) t v π →
        0 ≤ v (gam v l' 0 * Ψ 0 2 * (gam v l 2)⁻¹) := by
    intro t ht htKImpl v π hvImpl
    obtain ⟨h1, h2⟩ := hG zilberPinkHeightsIdentity K t ht htKImpl v π hvImpl (ddImpl.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine gamNonneg ((π / ddImpl π) • ddImpl) (v := v) (π := π) ?_ hvImpl.2.2 ?_ ?_ hAlgebraMapNeZero hl1Impl hValueNeZero_41 hOneDistinct_3
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := hvImpl.1 (n : zilberPinkHeightsIdentity) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimates.G.AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π hvImpl
    have h := loc l htlImpl depInProof_134 v π hvImpl
    have hl : ¬ v l < 0 := not_lt.2 hvImpl.2.1
    have e : gam v l 2 = 1 := by simp [gam, hl]
    rw [e, inv_one, mul_one] at h
    exact orderNonneg (gamNonpos v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimates.G.AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π hvImpl
    have h := loc l⁻¹ hLinearIndependentEqSubtype hFiniteDimensionalIdentity_8 v π hvImpl
    by_cases hl : v l < 0
    · have e : gam v l 2 = l⁻¹ := by simp [gam, hl]
      rw [e, inv_inv, show gam v l' 0 * Ψ 0 2 * l = gam v l' 0 * (l * Ψ 0 2) by ring] at h
      exact orderNonneg (gamNonpos              v l') h
    · have e : gam v l 2 = 1 := by simp [gam, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (orderNonneg (gamNonpos v l') h)
  obtain ⟨p, hp⟩ := normAeval depInProof_134 hA
  obtain ⟨q, hq⟩ := normAeval hFiniteDimensionalIdentity_8 hB
  have hCoeffIdentity_10 : zilberPinkHeightsIdentity⟮l⁻¹⟯ = zilberPinkHeightsIdentity⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self zilberPinkHeightsIdentity l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self zilberPinkHeightsIdentity l⁻¹)))
  have hHcoordEachIntermediateField : ∀ (hcoordEach NumberFieldLamCondition : IntermediateField zilberPinkHeightsIdentity K), hcoordEach = NumberFieldLamCondition → ∀ z : K,
      ((Algebra.norm hcoordEach z : hcoordEach) : K) = ((Algebra.norm NumberFieldLamCondition z : NumberFieldLamCondition) : K) := by
    rintro hcoordEach NumberFieldLamCondition rfl z; rfl
  rw [hHcoordEachIntermediateField _ _ hCoeffIdentity_10] at hq
  have hmul : ((Algebra.norm zilberPinkHeightsIdentity⟮l⟯ (l * Ψ 0 2) : zilberPinkHeightsIdentity⟮l⟯) : K) =
      l ^ Module.finrank zilberPinkHeightsIdentity⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap zilberPinkHeightsIdentity⟮l⟯ K (AdjoinSimple.gen zilberPinkHeightsIdentity l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := pEqZero_3 htlImpl hAlgebraMapNeZero Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have hn0Impl : Algebra.norm zilberPinkHeightsIdentity⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 hn0Impl

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M

theorem adjoinInProof : IsogenyEstimates.M.AlgebraicNumbersIsCMCondition := AddValuationWithTopTheory.hfinFiniteDimensional IsogenyEstimates.G.adjoinInProof_4

end IsogenyEstimates.M
