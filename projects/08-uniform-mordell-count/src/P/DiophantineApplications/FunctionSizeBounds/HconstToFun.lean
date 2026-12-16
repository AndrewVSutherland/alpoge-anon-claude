module

public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition7

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open PowerSeries

section Taylor
variable {R E : Type} [CommRing R] [Field E] [CharZero E]

private def powerSeries_3 (δ : R →+ R) (χ : R →+* E) (f : R) : PowerSeries E :=
  PowerSeries.mk fun n => ((n.factorial : E)⁻¹) * χ (δ^[n] f)

omit [CharZero E] in
private theorem powerSeriesEqFactorial (δ : R →+ R) (χ : R →+* E) (f : R) (n : ℕ) :
    coeff n (powerSeries_3 δ χ f) = ((n.factorial : E)⁻¹) * χ (δ^[n] f) :=
  coeff_mk _ _

private theorem powerSeriesDerivative (δ : R →+ R) (χ : R →+* E) (f : R) :
    derivative (R := E) (powerSeries_3 δ χ f) = powerSeries_3 δ χ (δ f) := by
  ext n
  rw [coeff_derivative, powerSeriesEqFactorial, powerSeriesEqFactorial, Function.iterate_succ_apply]
  have h : ((n.factorial : E)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' : ((n : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

omit [CharZero E] in
private theorem powerSeriesIdentity_7 (δ : R →+ R) (χ : R →+* E) (f g : R) :
    powerSeries_3 δ χ (f + g) = powerSeries_3 δ χ f + powerSeries_3 δ χ g := by
  ext n
  simp [powerSeriesEqFactorial, iterate_map_add, mul_add]

private theorem powerSeriesIdentity_5 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f)
    (χ : R →+* E) (f g : R) :
    powerSeries_3 δ χ (f * g) = powerSeries_3 δ χ f * powerSeries_3 δ χ g := by
  ext n
  induction n generalizing f g with
  | zero => simp [coeff_mul, powerSeriesEqFactorial]
  | succ n ih =>
    have hn : ((n : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← coeff_derivative, ← coeff_derivative, powerSeriesDerivative, hδ, powerSeriesIdentity_7,
      map_add, ih, ih, Derivation.leibniz, powerSeriesDerivative, powerSeriesDerivative,
      smul_eq_mul, smul_eq_mul, map_add]

omit [CharZero E] in
private theorem powerSeriesIdentity_78 (δ : R →+ R) (χ : R →+* E) {f : R} (hf : δ f = 0) :
    powerSeries_3 δ χ f = C (χ f) := by
  ext n
  rcases n with _ | n
  · simp [powerSeriesEqFactorial]
  · rw [powerSeriesEqFactorial, Function.iterate_succ_apply, hf, iterate_map_zero, map_zero,
      mul_zero, coeff_C]
    simp

omit [CharZero E] in
private theorem powerSeriesEqAdd_3 (δ : R →+ R) (h1 : δ 1 = 0) (χ : R →+* E) {x : R}
    (hx : δ x = 1) : powerSeries_3 δ χ x = C (χ x) + X := by
  ext n
  rw [powerSeriesEqFactorial, map_add, coeff_C, coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx, h1, iterate_map_zero]
    simp

private def powerSeriesMvPolynomial (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0)
    (χ : R →+* E) : R →+* PowerSeries E where
  toFun := powerSeries_3 δ χ
  map_one' := by rw [powerSeriesIdentity_78 δ χ h1, map_one, map_one]
  map_mul' := powerSeriesIdentity_5 δ hδ χ
  map_zero' := by rw [powerSeriesIdentity_78 δ χ (map_zero δ), map_zero, map_zero]
  map_add' := powerSeriesIdentity_7 δ χ

private def mvPolynomialToSumCoordinateRing {a : PowerSeries E} (ha : constantCoeff a = 0) :
    PowerSeries E →+* PowerSeries E :=
  (substAlgHom (HasSubst.of_constantCoeff_zero' ha)).toRingHom

omit [CharZero E] in
private theorem mvPolynomialToSumCoordinateRing_2 {a : PowerSeries E} (ha : constantCoeff a = 0) (p : PowerSeries E) :
    mvPolynomialToSumCoordinateRing ha p = p.subst a := by
  simp [mvPolynomialToSumCoordinateRing, coe_substAlgHom]

private def mvPolynomialInProof_25 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0)
    (χ : R →+* E) {a : PowerSeries E} (ha : constantCoeff a = 0) : R →+* PowerSeries E :=
  (mvPolynomialToSumCoordinateRing ha).comp (powerSeriesMvPolynomial δ hδ h1 χ)

variable (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0) (χ : R →+* E)
  {a : PowerSeries E} (ha : constantCoeff a = 0)

private theorem mvPolynomialEqPowerSeries (f : R) :
    mvPolynomialInProof_25 δ hδ h1 χ ha f = (powerSeries_3 δ χ f).subst a :=
  mvPolynomialToSumCoordinateRing_2 ha _

private theorem constantCoeffEqAeval (f : R) :
    constantCoeff (mvPolynomialInProof_25 δ hδ h1 χ ha f) = χ f := by
  rw [mvPolynomialEqPowerSeries]
  have := constantCoeff_subst_of_constantCoeff_zero (R := E) ha (powerSeries_3 δ χ f)
  refine this.trans ?_
  rw [← coeff_zero_eq_constantCoeff_apply, powerSeriesEqFactorial]
  simp

private theorem derivativeInProof_23 (f : R) :
    derivative (R := E) (mvPolynomialInProof_25 δ hδ h1 χ ha f) =
      mvPolynomialInProof_25 δ hδ h1 χ ha (δ f) * derivative (R := E) a := by
  rw [mvPolynomialEqPowerSeries, mvPolynomialEqPowerSeries, derivative_subst (HasSubst.of_constantCoeff_zero' ha),
    powerSeriesDerivative]

private theorem mvPolynomialIdentity_588 {f : R} (hf : δ f = 0) :
    mvPolynomialInProof_25 δ hδ h1 χ ha f = C (χ f) := by
  rw [mvPolynomialEqPowerSeries, powerSeriesIdentity_78 δ χ hf, subst_C]
  rfl

private theorem mvPolynomialEqAdd_7 {x : R} (hx : δ x = 1) :
    mvPolynomialInProof_25 δ hδ h1 χ ha x = C (χ x) + a := by
  rw [mvPolynomialEqPowerSeries, powerSeriesEqAdd_3 δ h1 χ hx,
    subst_add (HasSubst.of_constantCoeff_zero' ha), subst_C,
    subst_X (HasSubst.of_constantCoeff_zero' ha)]
  rfl

private theorem derivativeConstantCoeff {x : R} (ψ : R →+* PowerSeries E)
    (h0 : ∀ f, constantCoeff (ψ f) = χ f)
    (hd : ∀ f, derivative (R := E) (ψ f) = ψ (δ f) * derivative (R := E) (ψ x))
    (hx : constantCoeff (ψ x - C (χ x)) = 0) (f : R) :
    ψ f = mvPolynomialInProof_25 δ hδ h1 χ hx f := by
  have hda : derivative (R := E) (ψ x - C (χ x)) = derivative (R := E) (ψ x) := by
    rw [map_sub, derivative_C, sub_zero]
  have key : ∀ n f, coeff n (ψ f - mvPolynomialInProof_25 δ hδ h1 χ hx f) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f
      rcases n with _ | m
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, constantCoeffEqAeval, sub_self]
      · have hm : ((m : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        refine mul_right_cancel₀ hm ?_
        rw [zero_mul, ← coeff_derivative, map_sub, hd, derivativeInProof_23, hda, ← sub_mul,
          coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.1 (by omega), zero_mul]
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact key n f)

end Taylor

section Order
variable {E : Type} [Field E]

private theorem powDvdSub_15 {a b : PowerSeries E} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {L : ℕ} (hab : X ^ L ∣ a - b) (p : PowerSeries E) :
    X ^ L ∣ p.subst a - p.subst b := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hb), sub_eq_zero]
  refine finsum_congr fun d => ?_
  have h := X_pow_dvd_iff.1 (dvd_trans hab (sub_dvd_pow_sub_pow a b d)) n hn
  rw [map_sub, sub_eq_zero] at h
  rw [h]

private theorem mvPolynomialNeZero [CharZero E] {σ : PowerSeries E} (hσ : derivative (R := E) σ ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial E), q.natDegree = n → q ≠ 0 → Polynomial.aeval σ q ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 hn
      rw [Polynomial.aeval_C] at h
      have hc : c ≠ 0 := by
        rintro rfl
        exact hq (map_zero _)
      exact hc ((algebraMap E (PowerSeries E)).injective (h.trans (map_zero _).symm))
    · have hd := congrArg (derivative (R := E)) h
      rw [Derivation.map_aeval, map_zero, smul_eq_mul] at hd
      have h' := (mul_eq_zero.1 hd).resolve_right hσ
      have hn0Impl : q.natDegree ≠ 0 := hn ▸ hpos.ne'
      exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt hn0Impl) _ rfl
        (Polynomial.derivative_ne_zero.2 hn0Impl) h'

end Order

section Point
open scoped IntermediateField.algebraAdjoinAdjoin
open IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def subalgebraInProof_212 (O : pointsImpl F K) : Subalgebra F K :=
  { O.1.toSubring with algebraMap_mem' := O.2.1 }

private theorem zMembership_26 (O : pointsImpl F K) {t : K} (ht : t ∈ O.1) :
    ∀ z ∈ Algebra.adjoin F {t}, z ∈ O.1 := fun _ hz =>
  (Algebra.adjoin_le (s := {t}) (S := subalgebraInProof_212 O) (Set.singleton_subset_iff.2 ht)) hz

private theorem polynomialIdentity_10 (O : pointsImpl F K) {t : K} (ht : t ∈ O.1) {E : Type} [Field E]
    [Algebra F E] (ψ : O.1 →+* PowerSeries E)
    (hC : ∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = C (algebraMap F E c)) (p : Polynomial F) :
    ψ ⟨Polynomial.aeval t p, zMembership_26 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ =
      Polynomial.aeval (ψ ⟨t, ht⟩) (p.map (algebraMap F E)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (⟨Polynomial.aeval t (p + q), zMembership_26 O ht _
        (Polynomial.aeval_mem_adjoin_singleton F t)⟩ : O.1) =
        ⟨_, zMembership_26 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ +
          ⟨_, zMembership_26 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ :=
      Subtype.ext (map_add _ p q)
    rw [this, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n c =>
    have : (⟨Polynomial.aeval t (Polynomial.monomial n c), zMembership_26 O ht _
        (Polynomial.aeval_mem_adjoin_singleton F t)⟩ : O.1) =
        ⟨_, O.2.1 c⟩ * (⟨t, ht⟩ : O.1) ^ n :=
      Subtype.ext (by simp [Polynomial.aeval_monomial])
    rw [this, map_mul, map_pow, hC, Polynomial.map_monomial, Polynomial.aeval_monomial]
    rfl

end Point

open IntermediateField in
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem hconstToFun : NumberFieldPointsCondition_3 := by
  intro hV F K _ _ _ _ 𝓑 O E _ _ _ ht σ hD algebraMapInProof_146
  obtain ⟨φ, hφ, hconst, -⟩ := (hV F K).1 O
  let δ : O.1 →+ O.1 :=
    { toFun := fun f => ⟨𝓑.D f, hD f f.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun f g => Subtype.ext (map_add _ _ _) }
  have hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f := fun f g => Subtype.ext <| by
    change 𝓑.D ((f : K) * g) = (f : K) * 𝓑.D g + (g : K) * 𝓑.D f
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : δ 1 = 0 := Subtype.ext (Derivation.map_one_eq_zero _)
  have hOneIdentity_18 : δ ⟨_, ht⟩ = 1 := Subtype.ext 𝓑.hOneIdentity
  let χ : O.1 →+* E := (algebraMap F E).comp φ
  have hχ : ∀ f, χ f = algebraMap F E (valueImpl O f) := fun f => by simp [χ, hφ]
  have ha : constantCoeff (σ - C (χ ⟨_, ht⟩)) = 0 := by
    rw [map_sub, constantCoeff_C, algebraMapInProof_146, hχ, sub_self]
  have hAddEqSubmodule : mvPolynomialInProof_25 δ hδ h1 χ ha ⟨_, ht⟩ = σ := by
    rw [mvPolynomialEqAdd_7 δ hδ h1 χ ha hOneIdentity_18, add_sub_cancel]
  have hMvPolynomialEqAlgebraMap : ∀ c (h : algebraMap F K c ∈ O.1),
      mvPolynomialInProof_25 δ hδ h1 χ ha ⟨_, h⟩ = C (algebraMap F E c) := by
    intro c h
    rw [mvPolynomialIdentity_588 δ hδ h1 χ ha (Subtype.ext (𝓑.D.map_algebraMap c)), hχ, hconst]
  refine ⟨mvPolynomialInProof_25 δ hδ h1 χ ha, hAddEqSubmodule, fun f => ?_, hMvPolynomialEqAlgebraMap, fun f h => ?_, fun hσ => ?_, ?_⟩
  · rw [constantCoeffEqAeval, hχ]
  · rw [derivativeInProof_23, map_sub, derivative_C, sub_zero]
    rfl
  · refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    by_contra rEqZero
    have hfK : (f : K) ≠ 0 := fun h => rEqZero (Subtype.ext h)
    have : Module.Finite F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have halg : IsAlgebraic (Algebra.adjoin F {𝓑.t}) (f : K) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) (f : K)).restrictScalars _
    obtain ⟨y, hy, r, hr, hyr⟩ :=
      halg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hfK)
    have hIsIntegralEqPolynomial := zMembership_26 O ht r r.2
    let A : Subalgebra (Algebra.adjoin F {𝓑.t}) K :=
      { O.1.toSubring with algebraMap_mem' := fun r => zMembership_26 O ht r r.2 }
    have hyO : y ∈ O.1 := (Algebra.adjoin_le (S := A) (Set.singleton_subset_iff.2 f.2)) hy
    have hr0 : mvPolynomialInProof_25 δ hδ h1 χ ha ⟨r, hIsIntegralEqPolynomial⟩ = 0 := by
      have : (⟨r, hIsIntegralEqPolynomial⟩ : O.1) = f * ⟨y, hyO⟩ := Subtype.ext hyr.symm
      rw [this, map_mul, hf, zero_mul]
    have hr' : (r : K) ∈ (Polynomial.aeval (R := F) 𝓑.t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact r.2
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hr'
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hr (Subtype.ext (by simpa using hp.symm))
    have heq := polynomialIdentity_10 O ht (mvPolynomialInProof_25 δ hδ h1 χ ha) hMvPolynomialEqAlgebraMap p
    rw [hAddEqSubmodule] at heq
    refine mvPolynomialNeZero hσ _ (p.map (algebraMap F E)) rfl (Polynomial.map_ne_zero hp0) ?_
    rw [← heq, ← hr0]
    congr 1
    exact Subtype.ext hp
  · intro ψ' L h0 hd hL f
    have h0Impl : ∀ f, constantCoeff (ψ' f) = χ f := fun f => by rw [h0, hχ]
    have hx : constantCoeff (ψ' ⟨_, ht⟩ - C (χ ⟨_, ht⟩)) = 0 := by
      rw [map_sub, h0Impl, constantCoeff_C, sub_self]
    have heq := derivativeConstantCoeff δ hδ h1 χ ψ' h0Impl (fun f => hd f (hD f f.2)) hx f
    rw [heq, mvPolynomialEqPowerSeries, mvPolynomialEqPowerSeries]
    refine powDvdSub_15 hx ha ?_ _
    rwa [sub_sub_sub_cancel_right]

end Corollaries.Curves
