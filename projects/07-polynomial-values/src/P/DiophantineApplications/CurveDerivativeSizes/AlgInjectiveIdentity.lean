module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition7
public import P.DiophantineApplications.CurveDerivativeSizes.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial KaehlerDifferential IntermediateField ArithmeticConditionCondition_26

section Valuation
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]

private theorem valuationLtOne_203 (alg : Arithmetic.V.SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13) (DifferentiableAtMatrixCondition : Derivation ℚ M M)
    {O : ValuationSubring M} (hE : ∀ a : E, algebraMap E M a ∈ O) {τ : M} (hτ : τ ≠ 0)
    (hσ : O.valuation τ⁻¹ < 1) (hD0 : ∀ a : E, DifferentiableAtMatrixCondition (algebraMap E M a) = 0) (hKaehlerDifferentialIdentity : DifferentiableAtMatrixCondition τ = τ) {m : M}
    (hm : m ∈ O) (halg : IsAlgebraic E⟮τ⟯ m) : O.valuation (τ⁻¹ * DifferentiableAtMatrixCondition m) < 1 := by
  obtain ⟨finiteSet_2, powerSeriesCoeff_13, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) m halg
  have differentiableOnEqExp : Arithmetic.V.SpaceAnalyticAtCondition.ValuationStrictCondition O False DifferentiableAtMatrixCondition m := himp False DifferentiableAtMatrixCondition fun z hz =>
    ⟨(O.valuation_le_one_iff _).2
      (arithmeticMem_2 hE hσ hτ DifferentiableAtMatrixCondition hD0 hKaehlerDifferentialIdentity ((mem_restrictScalars ℚ).1 (powerSeriesCoeff_13 z hz))),
      False.elim⟩
  by_cases hm0 : m = 0
  · simp [hm0]
  have hd : τ⁻¹ * DifferentiableAtMatrixCondition m = τ⁻¹ * (DifferentiableAtMatrixCondition m / m * m) := by rw [div_mul_cancel₀ _ hm0]
  rw [hd, map_mul, map_mul]
  have h1 := differentiableOnEqExp.1
  have h2 := (O.valuation_le_one_iff _).2 hm
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Valuation

section Term
variable {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  {E : Type} [Field E] {M : Type} [Field M] [Algebra E M]

private def linearMapInc (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) : K →+* M :=
  IsFractionRing.lift (g := (ιM : PowerSeries E →+* M).comp φ) fun _ _ h => hinj (hι h)

private theorem isFractionRingLiftAlgebraMapEq_2 (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (f : Q) :
    linearMapInc ιM hι φ hinj (f : K) = ιM (φ f) :=
  IsFractionRing.lift_algebraMap (g := (ιM : PowerSeries E →+* M).comp φ) _ f

private theorem algebraMapIdentity_433 [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM) {Q : ValuationSubring K} (φ : Q →+* PowerSeries E)
    (hinj : Function.Injective φ)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) (c : F) :
    linearMapInc ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := by
  have key : ∀ c (h : algebraMap F K c ∈ Q),
      linearMapInc ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := fun c h => by
    have := isFractionRingLiftAlgebraMapEq_2 ιM hι φ hinj ⟨_, h⟩
    rw [hc] at this
    exact this.trans (ιM.commutes _)
  rcases Q.mem_or_inv_mem (algebraMap F K c) with h | h
  · exact key c h
  · rw [← map_inv₀] at h
    have := key _ h
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

private theorem powerSeriesDerivative_2 [CharZero E] [CharZero M] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    (DifferentiableAtMatrixCondition : Derivation ℚ M M) (hclosedInProof_2 : ∀ r, DifferentiableAtMatrixCondition (ιM r) = ιM (derivationPowerSeries E r)) {Q : ValuationSubring K}
    (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (hQMembership : 𝓑.t ∈ Q)
    (hQMembership_2 : ∀ f ∈ Q, 𝓑.D f ∈ Q) (hderImpl : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, hQMembership_2 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, hQMembership⟩)) (u : K) :
    DifferentiableAtMatrixCondition (linearMapInc ιM hι φ hinj u) = ιM PowerSeries.X *
      (linearMapInc ιM hι φ hinj (𝓑.D u) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, hQMembership⟩))) := by
  set Ψ := linearMapInc ιM hι φ hinj
  have hQ : ∀ f : Q, DifferentiableAtMatrixCondition (Ψ (algebraMap Q K f)) = ιM PowerSeries.X *
      (Ψ (𝓑.D (algebraMap Q K f)) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, hQMembership⟩))) :=
      fun f => by
    change DifferentiableAtMatrixCondition (Ψ (f : K)) = ιM PowerSeries.X * (Ψ ((⟨_, hQMembership_2 f f.2⟩ : Q) : K) * _)
    rw [isFractionRingLiftAlgebraMapEq_2, isFractionRingLiftAlgebraMapEq_2, hclosedInProof_2, powerSeriesIdentity_32, hderImpl, map_mul, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) u
  have hb0Impl : algebraMap Q K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hAlgebraMapNeMapNeZero_11 : Ψ (algebraMap Q K b) ≠ 0 := (map_ne_zero Ψ).2 hb0Impl
  rw [map_div₀ Ψ, Derivation.leibniz_div, 𝓑.D.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [hQ a, hQ b]
  field_simp

private theorem isAlgebraicPowerSeries [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (hQMembership : 𝓑.t ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, hQMembership⟩) = 0)
    (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (linearMapInc ιM hι φ hinj u) := by
  set Ψ := linearMapInc ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set A : IntermediateField E M := E⟮τ⟯
  have hτ := transcendentalRatFunc E ιM hι
  have isIntegralInProof_181 : IsAlgebraic A (Ψ 𝓑.t) := by
    obtain ⟨W, hPolynomialGtAlgebraMap, hW⟩ := halg
    let isLocalizationAway_5 : E[X] →+* A := (aeval (AdjoinSimple.gen E τ)).toRingHom
    have hφA : ∀ p, algebraMap A M (isLocalizationAway_5 p) = aeval τ p := fun p => by
      change algebraMap A M (aeval (AdjoinSimple.gen E τ) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have hInjectiveEqIsLocalization : Function.Injective isLocalizationAway_5 := fun p p' h => by
      apply transcendental_iff_injective.1 hτ
      have := congrArg (algebraMap A M) h
      rwa [hφA, hφA] at this
    have hcomp : (algebraMap A M).comp isLocalizationAway_5 =
        (ιM : PowerSeries E →+* M).comp Polynomial.coeToPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_
      change algebraMap A M (isLocalizationAway_5 p) = ιM (p : PowerSeries E)
      rw [hφA, powerSeriesEqAeval_3 E ιM p]
    refine ⟨W.map isLocalizationAway_5, (Polynomial.map_ne_zero_iff hInjectiveEqIsLocalization).2 hPolynomialGtAlgebraMap, ?_⟩
    have h0 := congrArg (ιM : PowerSeries E →+* M) hW
    rw [Polynomial.hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h0
    rw [show Ψ 𝓑.t = ιM (φ ⟨_, hQMembership⟩) from isFractionRingLiftAlgebraMapEq_2 ιM hι φ hinj ⟨_, hQMembership⟩, aeval_def]
    exact h0
  let C : IntermediateField A M := algebraicClosure A M
  have hCE : ∀ e : E, algebraMap E M e ∈ C := fun e => C.algebraMap_mem ⟨_, A.algebraMap_mem e⟩
  have hCt : Ψ 𝓑.t ∈ C := mem_algebraicClosure_iff.2 isIntegralInProof_181
  have hAddIdentity_11 : ∀ p : F[X], Ψ (aeval 𝓑.t p) ∈ C := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add]; exact C.add_mem hp hp'
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, algebraMapIdentity_433 ιM hι φ hinj hc]
      exact C.mul_mem (hCE _) (pow_mem hCt n)
  have hCF : ∀ r : F⟮𝓑.t⟯, Ψ (algebraMap F⟮𝓑.t⟯ K r) ∈ C := fun r => by
    obtain ⟨p, p', hr⟩ := (IntermediateField.mem_adjoin_simple_iff (F := F) _).1 r.2
    change Ψ (r : K) ∈ C
    rw [hr, map_div₀]
    exact C.div_mem (hAddIdentity_11 p) (hAddIdentity_11 p')
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) u
  let algebraMapCodRestrict_6 : F⟮𝓑.t⟯ →+* C := (Ψ.comp (algebraMap F⟮𝓑.t⟯ K)).codRestrict C hCF
  have hCuImpl : IsAlgebraic C (Ψ u) := by
    refine ⟨p.map algebraMapCodRestrict_6, (Polynomial.map_ne_zero_iff algebraMapCodRestrict_6.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap C M).comp algebraMapCodRestrict_6 = Ψ.comp (algebraMap F⟮𝓑.t⟯ K) := rfl
    rw [this, ← Polynomial.hom_eval₂, ← aeval_def, hpu, map_zero]
  exact hCuImpl.restrictScalars A

private theorem powerSeriesDerivative_7 [CharZero E] [CharZero M] [IsAlgClosed M] [Algebra F E]
    (alg : Arithmetic.V.SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13) (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    (DifferentiableAtMatrixCondition : Derivation ℚ M M) (hclosedInProof_2 : ∀ r, DifferentiableAtMatrixCondition (ιM r) = ιM (derivationPowerSeries E r)) {O : ValuationSubring M}
    (hAlgebraMapMemO_2 : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (hQMembership : 𝓑.t ∈ Q)
    (hQMembership_2 : ∀ f ∈ Q, 𝓑.D f ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (hderImpl : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, hQMembership_2 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, hQMembership⟩))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, hQMembership⟩) = 0)
    {s : K} (hSMemQ : s ∈ Q) (hreg : RelIndexCondition F 𝓑.t s) :
    O.valuation (ιM (φ ⟨s, hSMemQ⟩ * PowerSeries.derivative (R := E) (φ ⟨_, hQMembership⟩))) < 1 := by
  set Ψ := linearMapInc ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set w := ιM (PowerSeries.derivative (R := E) (φ ⟨_, hQMembership⟩))
  have inlInProof_57 : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hι (h.trans (map_zero ιM).symm))
  have hD : ∀ r, DifferentiableAtMatrixCondition (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [hclosedInProof_2, powerSeriesIdentity_32, map_mul]
  have hD0 : ∀ a : E, DifferentiableAtMatrixCondition (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have hKaehlerDifferentialIdentity : DifferentiableAtMatrixCondition τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  have finsuppSingle_53 : ∀ u : K, Ψ u ∈ O → O.valuation (Ψ (𝓑.D u) * w) < 1 := fun u hu => by
    have h := valuationLtOne_203 alg DifferentiableAtMatrixCondition hAlgebraMapMemO_2 inlInProof_57 hσ hD0 hKaehlerDifferentialIdentity hu
      (isAlgebraicPowerSeries 𝓑 ιM hι φ hinj hQMembership hc halg u)
    rwa [powerSeriesDerivative_2 𝓑 ιM hι DifferentiableAtMatrixCondition hclosedInProof_2 φ hinj hQMembership hQMembership_2 hderImpl u, ← mul_assoc,
      inv_mul_cancel₀ inlInProof_57, one_mul] at h
  have hk : ∀ c : F, algebraMap F K c ∈ O.comap Ψ := fun c => by
    rw [ValuationSubring.mem_comap, algebraMapIdentity_433 ιM hι φ hinj hc]
    exact hAlgebraMapMemO_2 _
  simp only [RelIndexCondition, regularDifferentials, Submodule.mem_iInf] at hreg
  have hspanImpl := hreg (O.comap Ψ) hk
  let lam : Ω[K⁄F] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have hlam : lam (s • KaehlerDifferential.D F K 𝓑.t) = s := by simp [lam, 𝓑.hOneIdentity]
  have hImageEqBy : Ψ s = ιM (φ ⟨s, hSMemQ⟩) := isFractionRingLiftAlgebraMapEq_2 ιM hι φ hinj ⟨s, hSMemQ⟩
  suffices h : ∀ ω ∈ Submodule.span F
      {r | ∃ c ∈ O.comap Ψ, ∃ u ∈ O.comap Ψ, r = c • KaehlerDifferential.D F K u},
      O.valuation (Ψ (lam ω) * w) < 1 by
    have := h _ hspanImpl
    rwa [hlam, hImageEqBy, ← map_mul] at this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc', u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D F K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, map_mul Ψ, mul_assoc, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc')
    calc _ ≤ 1 * O.valuation (Ψ (𝓑.D u) * w) := by gcongr
      _ < 1 := by simpa using finsuppSingle_53 u (ValuationSubring.mem_comap.1 hu)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, add_mul]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul Ψ, mul_assoc, map_mul]
    have h1 : O.valuation (Ψ (algebraMap F K c)) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
    calc _ ≤ 1 * O.valuation (Ψ (lam z) * w) := by gcongr
      _ < 1 := by simpa using hz

end Term

theorem algInjectiveIdentity : CharZeroIsAlgClosedCondition_74 := by
  intro alg F K _ _ _ _ 𝓑 E _ _ _ _ q ψ v ht hs hD hsmImpl hc hderImpl hinj halg hsum
  obtain ⟨M, _, _, _, _, ιM, DifferentiableAtMatrixCondition, hι, hclosedInProof_2⟩ := injectiveIdentity_10 E
  obtain ⟨O, hAlgebraMapMemO_2, hσ⟩ := algebraMapNotMemB (transcendentalRatFunc E ιM hι)
  funext b
  change v b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (ψ j ⟨_, hs j b⟩ *
      PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩))) < 1 := by
    intro j
    by_cases hw : PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = 0
    · simp [hw]
    · exact powerSeriesDerivative_7 𝓑 alg ιM hι DifferentiableAtMatrixCondition hclosedInProof_2 hAlgebraMapMemO_2 hσ (ψ j) (hinj j hw) (ht j) (hD j) (hc j)
        (hderImpl j) (halg j) (hs j b) (hsmImpl b)
  have hlt : O.valuation (ιM (PowerSeries.C (v b))) < 1 := by
    rw [← hsum b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (v b)) = algebraMap E M (v b) := ιM.commutes (v b)
  rw [hC, algebraMapEqValuation hAlgebraMapMemO_2 hb] at hlt
  exact lt_irrefl _ hlt

end Corollaries.Curves
