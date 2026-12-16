import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace algebraMapChart

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuationEqOne_11 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem valuationEqOne_145 {Y : Model L K} {b : Fin (Y.M + 1)} {IdealMvPolynomialCondition_5 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.chartImpl b)} (hO1 : (IdealMvPolynomialCondition_5 : Set K) = Y.localRingImpl b c1)
    {α : Y.chartImpl b} (hα : α ∉ c1.asIdeal) : IdealMvPolynomialCondition_5.valuation (α : K) = 1 := by
  refine valuationEqOne_11 (dNeZero hα) ?_ ?_
  · rw [← SetLike.mem_coe, hO1]; exact aMemLocalRing c1 α.2
  · rw [← SetLike.mem_coe, hO1]; exact localRingMembership hα

theorem asIdealMembership_12 {Y : Model L K} {b : Fin (Y.M + 1)} {IdealMvPolynomialCondition_5 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.chartImpl b)} (hO1 : (IdealMvPolynomialCondition_5 : Set K) = Y.localRingImpl b c1)
    {α : Y.chartImpl b} (hlt : IdealMvPolynomialCondition_5.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [valuationEqOne_145 hO1 hn] at hlt
  exact lt_irrefl _ hlt

theorem valuationLtOne_63 {Y : Model L K} {b : Fin (Y.M + 1)} {O IdealMvPolynomialCondition_5 : ValuationSubring K}
    (h : ∀ a ∈ Y.chartImpl b, a ∈ O) {c1 : PrimeSpectrum (Y.chartImpl b)}
    (hc1 : c1.asIdeal ≤ (valuationLtOne_4 O h).asIdeal) (hO1 : (IdealMvPolynomialCondition_5 : Set K) = Y.localRingImpl b c1)
    {x : K} (hx : x ∈ Y.localRingImpl b (valuationLtOne_4 O h)) (hlt : IdealMvPolynomialCondition_5.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : IdealMvPolynomialCondition_5.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, hO1]
    exact aMemLocalRing c1 s.2
  have h1 : IdealMvPolynomialCondition_5.valuation (((⟨_, hsx⟩ : Y.chartImpl b)) : K) < 1 := by
    show IdealMvPolynomialCondition_5.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (asIdealMembership_12 hO1 h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have hvImpl : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, hvImpl, one_mul] at h2

theorem polynomialIdentity_120 {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem aMemAsIdeal_2 {n : ℕ} {Y : Model L K} {b : Fin (Y.M + 1)} {O IdealMvPolynomialCondition_5 : ValuationSubring K}
    (h : ∀ a ∈ Y.chartImpl b, a ∈ O) {c1 : PrimeSpectrum (Y.chartImpl b)}
    (hc1 : c1.asIdeal ≤ (valuationLtOne_4 O h).asIdeal) (hO1 : (IdealMvPolynomialCondition_5 : Set K) = Y.localRingImpl b c1)
    (z : Fin n → K) (transcendentalAlgebraMap_9 : LinearIndependentCondition L O z) (hz : ∀ i, z i ∈ Y.localRingImpl b (valuationLtOne_4 O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.chartImpl b)
    (ha : a ∈ (valuationLtOne_4 O h).asIdeal)
    (hlt : IdealMvPolynomialCondition_5.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : IdealMvPolynomialCondition_5.valuation (a : K) = 1 := valuationEqOne_145 hO1 hac
  set Q := MvPolynomial.finSuccEquiv L n P with hQEqAdd
  have hAevalGtElim : Q ≠ 0 := by
    rw [hQEqAdd]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hAevalGtElim
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ detLog (valuationLtOne_4 O h) :=
    eval₂_mem _ z hz (aMemLocalRing _ a.2)
  have hR1 : IdealMvPolynomialCondition_5.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [polynomialIdentity_120, ← hQEqAdd, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have hR2Impl := valuationLtOne_63 h hc1 hO1 (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hR2Impl
  have hValuationIdentity_21 : O.valuation (ψ (Q'.coeff 0)) = 1 := transcendentalAlgebraMap_9 _ hc0
  have finsuppSingle_53 : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [hValuationIdentity_21, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (localRingSubsetO O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ finsuppSingle_53, hValuationIdentity_21] at hR2Impl
  exact lt_irrefl _ hR2Impl

end algebraMapChart

theorem algebraMapChart : ArithmeticGenusCondition_4 := by
  intro hSC realInProof_52 integralNormalizationInProof L K _ _ _ _ Y p b O z hT hM hO h transcendentalAlgebraMap_9 hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.chartImpl b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := integralNormalizationInProof L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have hscImpl := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.chartImpl b) := (Subalgebra.fg_iff_finiteType _).1 hscImpl.1
  have : IsNoetherianRing (Y.chartImpl b) := Algebra.FiniteType.isNoetherianRing L _
  set c := valuationLtOne_4 O h with hCEqAdd
  obtain ⟨a0, hAsIdeal_2, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! hallImpl
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := evalDistinct_3 Y b y
    refine localRingSubsetO O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (hallImpl _ hm)
    · show s * (α / s) ∈ Y.chartImpl b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨hCardEqGcongr, hminImpl, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 hAsIdeal_2)
  have hpr : hCardEqGcongr.IsPrime := hminImpl.1.1
  have carrierInProof_15 : hCardEqGcongr.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hminImpl)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ hCardEqGcongr := hminImpl.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.chartImpl b) := ⟨hCardEqGcongr, hpr⟩
  obtain ⟨IdealMvPolynomialCondition_5, hdivImpl, hO1⟩ := realInProof_52 L K (n + 1) (Y.chartImpl b) hscImpl hT c1 carrierInProof_15
  have hMatrixEqHO : (IdealMvPolynomialCondition_5 : Set K) = Y.localRingImpl b c1 := hO1
  have hZcLeLog_2 : ∀ q : PrimeSpectrum (Y.chartImpl b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.localRingImpl b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have hk0Impl : k ≠ 0 := by
      intro hk0Impl; rw [hk0Impl, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.chartImpl b
      rwa [hzi, mul_div_cancel₀ _ hk0Impl]
  have hcc1 : c.asIdeal ≤ hCardEqGcongr := by
    intro a ha
    by_cases hIdealEqHa : a = 0
    · rw [hIdealEqHa]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ IdealMvPolynomialCondition_5 := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, hMatrixEqHO]; exact aMemLocalRing c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, hMatrixEqHO]; exact hZcLeLog_2 c1 hle j
    obtain ⟨P, i, hlt, hderImpl⟩ := integralNormalizationInProof L K (n + 1) IdealMvPolynomialCondition_5 _ hT hdivImpl.2.1 hdivImpl.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at hderImpl
      exact zero_ne_one hderImpl
    exact algebraMapChart.aMemAsIdeal_2 h (c1 := c1) hle hMatrixEqHO z transcendentalAlgebraMap_9 (hZcLeLog_2 c le_rfl) P hP a ha hlt
  have hceq : c1 = c := PrimeSpectrum.ext (le_antisymm hle hcc1)
  rw [hceq] at hMatrixEqHO
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => localRingSubsetO O h hx⟩⟩
  rw [← hMatrixEqHO]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem IdealMvPolynomialCondition_5)
  have hinv : x⁻¹ ∈ IdealMvPolynomialCondition_5 := (IdealMvPolynomialCondition_5.mem_or_inv_mem x).resolve_left hx1
  have hlt1 : IdealMvPolynomialCondition_5.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((IdealMvPolynomialCondition_5.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (IdealMvPolynomialCondition_5.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.localRingImpl b c := by rw [← hMatrixEqHO]; exact hinv
  have hlt := algebraMapChart.valuationLtOne_63 h le_rfl hMatrixEqHO hxl hlt1
  have hxO : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' hxO).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end Arithmetic.GeneralTypeModels
