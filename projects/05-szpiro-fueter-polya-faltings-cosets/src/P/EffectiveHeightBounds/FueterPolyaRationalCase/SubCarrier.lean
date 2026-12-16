module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace TaylorExpansionCondition_3

def subCarrier (K : Type) [CommRing K] [Algebra ℚ K] : BinaryPolynomialImpl →+* K[X][X] :=
  mapRingHom (mapRingHom (algebraMap ℚ K))

@[simp] theorem subCarrierIdentity_2 (K : Type) [CommRing K] [Algebra ℚ K] : subCarrier K (C X) = C X := by
  simp [subCarrier]

@[simp] theorem subCarrierEqX (K : Type) [CommRing K] [Algebra ℚ K] : subCarrier K X = X := by
  simp [subCarrier]

theorem gEqH {A : Type*} [Semiring A] {u v : BinaryPolynomialImpl →+* A} (h₁ : u (C X) = v (C X))
    (h₂ : u X = v X) : u = v := by
  have hC : u.comp C = v.comp C :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun
      (RingHom.ext_rat ((u.comp C).comp C) ((v.comp C).comp C)) a) h₁
  exact Polynomial.ringHom_ext (fun p => RingHom.congr_fun hC p) h₂

theorem aevalAevalIdentity_26 {K A : Type} [Field K] [Algebra ℚ K] [CommRing A] [Algebra K A]
    (w : BinaryPolynomialImpl →+* A) (a b : A) (ha : w (C X) = a) (hb : w X = b) (g : BinaryPolynomialImpl) :
    aevalAeval a b (subCarrier K g) = w g :=
  RingHom.congr_fun (gEqH (u := (aevalAeval a b : K[X][X] →ₐ[K] A).toRingHom.comp (subCarrier K))
    (v := w) (by simp [ha]) (by simp [hb])) g

theorem subCarrierIdentity {K : Type} [CommRing K] [Algebra ℚ K] (w : BinaryPolynomialImpl →+* K) (a b : K)
    (ha : w (C X) = a) (hb : w X = b) (g : BinaryPolynomialImpl) : (subCarrier K g).evalEval a b = w g :=
  RingHom.congr_fun (gEqH (u := (evalEvalRingHom a b).comp (subCarrier K)) (v := w)
    (by simp [ha]) (by simp [hb])) g

theorem fMemW {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω}
    (hz : IsAlgebraic K z) : z ∈ O := by
  obtain ⟨p, hm, hp⟩ := hz.isIntegral
  let g : K →+* O := (algebraMap K Ω).codRestrict O hO
  have hg : (algebraMap O Ω).comp g = algebraMap K Ω := RingHom.ext fun _ => rfl
  have hint : IsIntegral O z := ⟨p.map g, hm.map g, by rw [eval₂_map, hg]; exact hp⟩
  have hvImpl : O.valuation.Integers O :=
    ⟨Subtype.val_injective, fun x => (O.valuation_le_one_iff x).2 x.2,
      fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).1 h⟩, rfl⟩⟩
  exact (O.valuation_le_one_iff z).1 (hvImpl.mem_of_integral hint)

theorem existsDerivation_26 {K : Type} [Field K] [CharZero K] (m m' : Module ℚ K)
    (D : @Derivation ℚ K K _ _ _ _ _ m) :
    ∃ D' : @Derivation ℚ K K _ _ _ _ _ m', ∀ z, D' z = D z := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

theorem powerSeriesIdentity_61 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {x : K} (hx : D x = 1) : τ x = PowerSeries.C x + PowerSeries.X := by
  ext m
  rw [hτ]
  rcases m with _ | _ | m
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero,
      Function.iterate_fixed (map_zero D)]
    simp [PowerSeries.coeff_X]

theorem powerSeriesIdentity_67 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {t : K} (ht : D t = 0) : τ t = PowerSeries.C t := by
  ext m
  rw [hτ]
  rcases m with _ | m
  · simp
  · rw [Function.iterate_succ_apply, ht, Function.iterate_fixed (map_zero D)]
    simp

theorem evalEvalNeZero_2 {g : BinaryPolynomialImpl} (hg : g ≠ 0) : ∃ a b : ℚ, g.evalEval a b ≠ 0 := by
  by_contra! h
  apply hg
  ext m : 1
  apply Polynomial.funext
  intro a
  have h0 : g.map (evalRingHom a) = 0 := Polynomial.funext fun b => by
    rw [map_evalRingHom_eval, h, eval_zero]
  have := congrArg (fun p => p.coeff m) h0
  simpa [coeff_map] using this

theorem eNeAdjoin (x' y' : E) :
    ∃ p q r : BinaryPolynomialImpl, r ≠ 0 ∧ ι p = x' * ι r ∧ ι q = y' * ι r := by
  obtain ⟨p₁, r₁, hr₁, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomialImpl) x'
  obtain ⟨q₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomialImpl) y'
  have h₁ : algebraMap BinaryPolynomialImpl E r₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₁
  have h₂ : algebraMap BinaryPolynomialImpl E r₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₂
  refine ⟨p₁ * r₂, q₁ * r₁, r₁ * r₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hr₁) (nonZeroDivisors.ne_zero hr₂), ?_, ?_⟩ <;>
  · simp only [ι, map_mul]
    field_simp

theorem notInjective_2 (f : BinaryPolynomialImpl) {x' y' : E} (h : (subCarrier E f).evalEval x' y' = ι f)
    (hNeInProof : (x', y') ≠ (ι (C X), ι X)) : ¬ Function.Injective (ev f) := by
  obtain ⟨p, q, r, hr, hp, hq⟩ := eNeAdjoin x' y'
  have hIsFractionRingDistinct : ι r ≠ 0 := fun h0 => hr (IsFractionRing.injective BinaryPolynomialImpl E (h0.trans (map_zero _).symm))
  have homogeneousComponentMemMove : r * (p - C X * r) ≠ 0 ∨ r * (q - X * r) ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h₁, h₂⟩
    rw [mul_eq_zero, sub_eq_zero] at h₁ h₂
    apply hNeInProof
    have e₁ : x' = ι (C X) := by
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ hr
      · apply mul_right_cancel₀ hIsFractionRingDistinct
        rw [← hp, h₁]
        simp [ι]
    have e₂ : y' = ι X := by
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ hr
      · apply mul_right_cancel₀ hIsFractionRingDistinct
        rw [← hq, h₂]
        simp [ι]
    rw [e₁, e₂]
  obtain ⟨a, b, hra, hab⟩ : ∃ a b : ℚ, r.evalEval a b ≠ 0 ∧
      ((p - C X * r).evalEval a b ≠ 0 ∨ (q - X * r).evalEval a b ≠ 0) := by
    rcases homogeneousComponentMemMove with h0 | h0
    · obtain ⟨a, b, h1⟩ := evalEvalNeZero_2 h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inl h1.2⟩
    · obtain ⟨a, b, h1⟩ := evalEvalNeZero_2 h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inr h1.2⟩
  let M : Submonoid BinaryPolynomialImpl := Submonoid.powers r
  let L := Localization M
  have hInjectiveIdentity_21 : Function.Injective (algebraMap BinaryPolynomialImpl L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have hgEImpl : ∀ s : M, IsUnit (algebraMap BinaryPolynomialImpl E s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hIsFractionRingDistinct).pow m
  have hgQImpl : ∀ s : M, IsUnit (evalEvalRingHom a b s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hra).pow m
  let ψ : L →+* E := IsLocalization.lift (M := M) (S := L) hgEImpl
  let σ : L →+* ℚ := IsLocalization.lift (M := M) (S := L) hgQImpl
  have injectiveInProof_269 : Function.Injective ψ :=
    (IsLocalization.lift_injective_iff hgEImpl).2 fun u v =>
      hInjectiveIdentity_21.eq_iff.trans (IsFractionRing.injective BinaryPolynomialImpl E).eq_iff.symm
  let X' : L := IsLocalization.mk' L p (⟨r, Submonoid.mem_powers r⟩ : M)
  let Y' : L := IsLocalization.mk' L q (⟨r, Submonoid.mem_powers r⟩ : M)
  have hMvPolynomialIdentity_11 : ψ X' = x' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hp)
  have hIsLocalizationIdentity_2 : ψ Y' = y' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hq)
  have locInProof_67 : σ X' = p.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hYBound_2 : σ Y' = q.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hL : (subCarrier L f).evalEval X' Y' = algebraMap BinaryPolynomialImpl L f := by
    apply injectiveInProof_269
    have h1 := subCarrierIdentity (K := E) (ψ.comp ((evalEvalRingHom X' Y').comp (subCarrier L))) x' y'
      (by simp [hMvPolynomialIdentity_11]) (by simp [hIsLocalizationIdentity_2]) f
    rw [IsLocalization.lift_eq]
    exact h1.symm.trans h
  have h1 : f.evalEval (σ X') (σ Y') = σ ((subCarrier L f).evalEval X' Y') :=
    RingHom.congr_fun (gEqH (u := evalEvalRingHom (σ X') (σ Y'))
      (v := σ.comp ((evalEvalRingHom X' Y').comp (subCarrier L))) (by simp) (by simp)) f
  have h2 : σ (algebraMap BinaryPolynomialImpl L f) = f.evalEval a b := IsLocalization.lift_eq hgQImpl f
  have hvalImpl : ev f (σ X', σ Y') = ev f (a, b) := by
    change f.evalEval (σ X') (σ Y') = f.evalEval a b
    rw [h1, hL, h2]
  intro hinj
  have h3 := Prod.ext_iff.1 (hinj hvalImpl)
  simp only [locInProof_67, hYBound_2] at h3
  rw [div_eq_iff hra, div_eq_iff hra] at h3
  rcases hab with h4 | h4
  · apply h4
    simp [evalEval_C, h3.1]
  · apply h4
    simp [h3.2]

end TaylorExpansionCondition_3

open TaylorExpansionCondition_3 in
theorem hcomapEqNatDegree : TaylorExpansionCondition_3 := by
  intro hcomapEq germInProof_21 hPR hQR wittVector_119 hLP f φ hm hC logHeightInProof_8
  obtain ⟨hli, ⟨i₀, hi₀⟩, valuationWithZero_4⟩ := logHeightInProof_8
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ i₀).elim0
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨D₀, hExistsGreatestOfBdd, -, hHcomapEq⟩ := hcomapEq f hd hC
  obtain ⟨D, hD⟩ := existsDerivation_26 (K := E) _ Algebra.toModule D₀
  have hDx : D (ι (C X)) = 1 := by rw [hD, hExistsGreatestOfBdd]
  have hValueEqZero_19 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := fun z => by rw [hD, hHcomapEq]
  let φ' : Fin (n + 1) → BinaryPolynomialImpl := fun i => φ (Fin.cast hn.symm i)
  have linearIndependentInProof_54 : LinearIndependent ℚ⟮ι f⟯ fun i => ι (φ' i) :=
    hli.comp (Fin.cast hn.symm) (Fin.cast_injective _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := germInProof_21 E D ℚ⟮ι f⟯ n (fun i => ι (φ' i)) hValueEqZero_19 linearIndependentInProof_54
  obtain ⟨τ, hτ⟩ := wittVector_119 E D
  have hInlEqBy := powerSeriesIdentity_61 D τ hτ hDx
  have hValuationEqLeMaxRight : τ (ι f) = PowerSeries.C (ι f) :=
    powerSeriesIdentity_67 D τ hτ ((hValueEqZero_19 _).2 (mem_adjoin_simple_self ℚ (ι f)))
  have ltAddIffPosRight : ∀ g : BinaryPolynomialImpl, aevalAeval (τ (ι (C X))) (τ (ι X)) (subCarrier E g) = τ (ι g) := fun g =>
    aevalAevalIdentity_26 (τ.comp (algebraMap BinaryPolynomialImpl E)) _ _ rfl rfl g
  have hη : PowerSeries.constantCoeff (τ (ι X)) = ι X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ]
    simp
  let F : E[X][X] := subCarrier E f - C (C (ι f))
  let Φ : E[X][X] := ∑ i, C (C (c i)) * subCarrier E (φ' i)
  have hAlgebraMapBound_7 : (subCarrier E f).Monic := hm.map _
  have hSupportIdentity_2 : (subCarrier E f).natDegree = n + 1 := by
    rw [← hn]
    exact hm.natDegree_map _
  have coreInProof_96 : F.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hSupportIdentity_2]; omega), hSupportIdentity_2]
  have monicInProof_34 : F.Monic := hAlgebraMapBound_7.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree hAlgebraMapBound_7.ne_zero, hSupportIdentity_2]
    exact_mod_cast Nat.succ_pos n))
  have hF0 : aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) F = 0 := by
    rw [← hInlEqBy]
    simp only [F, map_sub, ltAddIffPosRight, hValuationEqLeMaxRight, aevalAeval_C, aeval_C, PowerSeries.algebraMap_eq, sub_self]
  have hderImpl : (derivative F).evalEval (ι (C X)) (PowerSeries.constantCoeff (τ (ι X))) ≠ 0 := by
    have h1 : derivative F = subCarrier E (derivative f) := by
      simp [F, subCarrier, derivative_map]
    rw [hη, h1, subCarrierIdentity (algebraMap BinaryPolynomialImpl E) (ι (C X)) (ι X) rfl rfl]
    intro h0
    have h2 := derivative_eq_zero.1
      (IsFractionRing.injective BinaryPolynomialImpl E (h0.trans (map_zero _).symm))
    omega
  have hcoeff : ∀ j, PowerSeries.coeff j (aevalAeval (τ (ι (C X))) (τ (ι X)) Φ) =
      (∑ i, c i * D^[j] (ι (φ' i))) / j.factorial := by
    intro j
    simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, ltAddIffPosRight, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, hτ, Finset.sum_div, mul_div_assoc]
  have hordImpl : (aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) Φ).order = n := by
    rw [← hInlEqBy, PowerSeries.order_eq_nat]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcoeff]
      exact div_ne_zero hc₂ (by exact_mod_cast n.factorial_ne_zero)
    · rw [hcoeff, hc₁ j hj, zero_div]
  have hunit : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω]
      (O : ValuationSubring Ω) (x₀ ρ : Ω), (∀ c : E, algebraMap E Ω c ∈ O) → x₀ ∉ O →
      aevalAeval x₀ ρ F = 0 → O.valuation (aevalAeval x₀ ρ Φ / x₀) = 1 := by
    intro Ω _ _ _ _ O x₀ ρ hO hx hF
    have hQ : ∀ g : BinaryPolynomialImpl, aevalAeval x₀ ρ (subCarrier E g) = aevalAeval x₀ ρ g := fun g =>
      aevalAevalIdentity_26 (aevalAeval x₀ ρ : BinaryPolynomialImpl →ₐ[ℚ] Ω).toRingHom x₀ ρ (by simp) (by simp) g
    have hfx : aevalAeval x₀ ρ f = algebraMap E Ω (ι f) := by
      rw [← hQ, ← sub_eq_zero]
      simpa [F] using hF
    have hx0 : x₀ ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    choose γ hCardLePow_3 hDetIdentityEqNormIdentity using fun i : Fin (n + 1) =>
      hPR f (φ' i) hm hd (valuationWithZero_4 _) Ω O x₀ ρ hO hx hfx
    have hValueNonneg_24 : γ ≠ 0 := by
      intro h0
      have h1 := hDetIdentityEqNormIdentity (Fin.cast hn i₀)
      have h2 : φ' (Fin.cast hn i₀) = C X := by
        simp only [φ']
        rw [← hi₀]
        rfl
      rw [h2, aevalAeval_X, div_self hx0, h0, Pi.zero_apply, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have hz0Impl := hc₃ Ω γ hValueNonneg_24 hCardLePow_3
    set z := ∑ i, algebraMap E Ω (c i) * γ i with hz
    have hEIdentity_2 : z ∈ algebraicClosure E Ω := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem _ _)
        ((mem_algebraicClosure_iff (F := E)).2 ((hCardLePow_3 i).tower_top (L := E)))
    have hzO : z ∈ O := fMemW O hO ((mem_algebraicClosure_iff).1 hEIdentity_2)
    have hMemAlgebraicClosureIffIdentity : z⁻¹ ∈ O := fMemW O hO ((mem_algebraicClosure_iff).1 (inv_mem hEIdentity_2))
    have hzvImpl : O.valuation z = 1 :=
      (O.valuation_eq_one_iff ⟨z, hzO⟩).1
        (IsUnit.of_mul_eq_one ⟨z⁻¹, hMemAlgebraicClosureIffIdentity⟩ (Subtype.ext (mul_inv_cancel₀ hz0Impl)))
    have hsplit : aevalAeval x₀ ρ Φ / x₀ = z + ∑ i, algebraMap E Ω (c i) *
        (aevalAeval x₀ ρ (φ' i) / x₀ - γ i) := by
      simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hQ, Finset.sum_div, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : O.valuation (∑ i, algebraMap E Ω (c i) * (aevalAeval x₀ ρ (φ' i) / x₀ - γ i)) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (hO _)) (hDetIdentityEqNormIdentity i)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hzvImpl ▸ hw), hzvImpl]
  have hrank : Module.finrank E (E[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 :=
    (hQR E F Φ monicInProof_34 hunit).trans coreInProof_96
  obtain ⟨x', y', hxy, hNeInProof⟩ := hLP E F Φ (ι (C X)) (τ (ι X)) n hF0 hderImpl hordImpl hrank
  rw [hη] at hNeInProof
  refine notInjective_2 f ?_ hNeInProof
  rw [← sub_eq_zero]
  simpa [F, evalEval_C] using hxy

end Arithmetic.Deduction.RationalValues
