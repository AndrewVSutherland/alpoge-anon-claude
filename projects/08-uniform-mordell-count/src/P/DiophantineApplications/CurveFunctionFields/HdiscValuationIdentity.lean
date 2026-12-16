module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
public import P.DiophantineApplications.CurveFunctionFields.MemOrInvMemHt
public import P.DiophantineApplications.CurveFunctionFields.Submodule
public import P.DiophantineApplications.CurveFunctionFields.MvPolynomialAeval
public import P.DiophantineApplications.CurveFunctionFields.HspanLinearMap

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace DivEqOfEqMulMemToSubalgebraTheory

open Polynomial IntermediateField
open Arithmetic.CurveFunctionFields (ValuationCondition_13 ArithmeticHeightTransferCondition AlgebraMapCondition_8 mvPolynomialInProof_99 finiteDimensionalBas
  mvPolynomialAeval_20)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem valuationIdentity_237 [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : AlgebraMapCondition_8 F K O) (hSMemO : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, ValuationCondition_13 K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_6.isPrincipalIdealRingAdjoin hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have torsionPoints_3 : ∀ c : C, (c : K) ∈ O := fun c ↦
    (Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_6.valuationSubringIffIntegralClosure s c).2 c.2 O hO hSMemO
  let φ : C →+* O := (algebraMap C K).codRestrict O torsionPoints_3
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, hxO⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply hxO
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbpImpl : b ∉ p := by rw [hp, Ideal.mem_bot]; exact hb0Impl
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b hbpImpl, div_one]
    exact (O.valuation_le_one_iff _).2 (torsionPoints_3 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hpowImpl : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R
      p.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have hValuationIdentity : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := hpowImpl a ha0
    obtain ⟨n, hn⟩ := hpowImpl b hb0Impl
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 hb0Impl)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hclt : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := hpowImpl c hc0
  have hSubMemIdeal_2 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have hn0Impl : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at hclt; exact lt_irrefl _ hclt
  have hValueNonneg_24 : O.valuation π ≠ 0 := by
    intro h
    have hCoeffEqPosOfNeZero : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow hn0Impl] at hn
    exact hCoeffEqPosOfNeZero ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne hSubMemIdeal_2 fun h ↦ by
    rw [hn, h, one_pow] at hclt; exact lt_irrefl _ hclt
  exact ⟨π, Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_11.valuationCondition_17 (ψ ϖ).2 hlt
    (fun h ↦ hValueNonneg_24 (by rw [h, map_zero])) hValuationIdentity, hValuationIdentity⟩

private theorem valuationIdentity_202 {O : ValuationSubring K} {π x : K} (hValueNeZero : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have hv0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hValueNeZero
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hv0Impl) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ hv0Impl) hab

private theorem valuationIdentity_25 [CharZero F] {O : ValuationSubring K} (hO : AlgebraMapCondition_8 F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.valuationEqOne_10
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem mvPolynomialIdentity_635 [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = mvPolynomialInProof_99 F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.kaehlerDifferentialEqMvPolynomial ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem kaehlerDifferentialNeZero_3 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : AlgebraMapCondition_8 F K O) {π : K}
    (hπ : ValuationCondition_13 K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have hValuationBound_3 := Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_4.transcendentalInProof_8 hO hπ
  have := Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_7.finiteDimensionalInProof_3 ht hfin hValuationBound_3
  exact (Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.kaehlerDifferentialDistinct hValuationBound_3).1

private theorem valuationEqAeval_4 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : ArithmeticHeightTransferCondition F K t p O) {π : K}
    (hπ : ValuationCondition_13 K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have hq0Impl : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, hwO, hw1, hAevalEqPow⟩ :=
    Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.analyticAtNeAnalyticOrderNatAt hO hp hq0Impl hπ
  refine ⟨m + 1, w, m.succ_pos, hwO, hw1, hAevalEqPow, ?_⟩
  have hDt := (Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.kaehlerDifferentialDistinct (K := K) ht).1
  have integerInProof_25 : D π = mvPolynomialInProof_99 F K t π := by
    rw [mvPolynomialIdentity_635 ht D hDt π, hD, mul_one]
  have hValueNeZero : π ≠ 0 := hπ.2.1
  have hv0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hValueNeZero
  have hs0 : mvPolynomialInProof_99 F K t π ≠ 0 := by
    intro h0
    apply kaehlerDifferentialNeZero_3 ht hfin hO.1 hπ
    rw [Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.kaehlerDifferentialEqMvPolynomial ht hDt π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := mvPolynomialAeval_20 finiteDimensionalBas F K t p O π ht hfin hp hO hπ
  have hClosedBallMembership : mvPolynomialInProof_99 F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 hq0Impl) hValueNeZero
  have hX := Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.valuationEqOne_10 hClosedBallMembership h1 (by rwa [inv_div])
  rw [← integerInProof_25, hAevalEqPow, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq hv0Impl] at hX
  exact hX

private theorem valuationLeMax_3 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : AlgebraMapCondition_8 F K O) {π : K} (hπ : ValuationCondition_13 K O π) {e : ℕ}
    (hkeyImpl : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [mvPolynomialIdentity_635 ht D (kaehlerDifferentialNeZero_3 ht hfin hO hπ) u, map_mul, mul_assoc, hkeyImpl]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (finiteDimensionalBas F K t ht hfin O π hO hπ u hu))

private theorem bMembership_11 (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem evalMemAdjoin (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem evalMemAdjoin_2 (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
    (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) -
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y ∈
        Algebra.adjoin F ({t, y} : Set K) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, derivative_add, eval₂_add, map_add]
    convert Subalgebra.add_mem _ hp hq using 1
    ring
  | monomial n c =>
    have h1 : D (aeval t c) = aeval t (derivative c) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hmem : y ^ n * aeval t (derivative c) ∈ Algebra.adjoin F ({t, y} : Set K) :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t))
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul]
    convert hmem using 1
    ring

private theorem bNeAeval_2 {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (intermediateFieldAdjoin_54 : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have hIsIntegralIdentity_2 : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralIdentity_2.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, intermediateFieldAdjoin_54]
      trivial
    exact h
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff F (c : K)).mp c.2
    rw [IntermediateField.algebraMap_apply, hab]
    by_cases hb : aeval t b = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hb, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨b, fun h => hb (by rw [h, map_zero]), ?_⟩
      rw [mul_div_cancel₀ _ hb]
      exact hadj a
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ + x₂) =
        aeval t b₂ * (aeval t b₁ * x₁) + aeval t b₁ * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hadj b₂) m₁)
      (Subalgebra.mul_mem _ (hadj b₁) m₂)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ * x₂) = (aeval t b₁ * x₁) * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ m₁ m₂

private theorem eLeFinrank {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : ArithmeticHeightTransferCondition F K t p O)
    (hq0Impl : aeval t p ≠ 0) {π : K} (hπ : ValuationCondition_13 K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (hAevalEqPow : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨hOMembership, hValueNeZero, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π hOMembership).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hValuationLtOne : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hValueNeZero
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [hAevalEqPow, map_mul, hw1, mul_one, map_pow]
  have hNeInProof : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij hje heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hFinrankLeFactorial : (d : K) ≠ 0 := by exact_mod_cast hd
    have hDivNeZeroDistinct_6 : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i hValuationLtOne) heq, mul_comm]
    have hvalImpl : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr hFinrankLeFactorial) hcd
    rcases Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.oneLeValuation_7 hO hp hq0Impl (SetLike.coe_mem _) hDivNeZeroDistinct_6
      with h1 | h1
    · rw [hvalImpl] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [hvalImpl, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hValuationLtOne) hlt (by omega)))
  have hli : LinearIndependent F⟮t⟯ fun n : Fin e => π ^ (n : ℕ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hsum' : ∑ n ∈ s, (g n : K) * π ^ (n : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hsum
    rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0)
      (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
    obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
      (fun n => O.valuation ((g n : K) * π ^ (n : ℕ))) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have hgjImpl : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact hNeInProof _ _ _ _ hgn hgjImpl hl j.2
      · exact (hNeInProof _ _ _ _ hgjImpl hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast hgjImpl) (pow_ne_zero _ hValueNeZero) heq
  simpa using hli.fintype_card_le_finrank

private theorem irreducibleLtOne {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : AlgebraMapCondition_8 F K O) (hOMembership_3 : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (NumberFieldIsIntegralCondition.xMemO_7 hfin hO hOMembership_3 (fun p hp => not_lt.mpr (h p hp)) x)

private theorem xMemO_3 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (hSubringGtMvPolynomial : IsModel P t y) (hmonImpl : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : AlgebraMapCondition_8 F K O) (hOMembership_3 : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := hSubringGtMvPolynomial.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hSubringGtMvPolynomial.natDegree_eq ▸ hSubringGtMvPolynomial.natDegree_pos)
  by_cases hallImpl : ∀ x : K, x ∈ O
  · exact hallImpl _
  push Not at hallImpl
  obtain ⟨x₀, hx₀⟩ := hallImpl
  obtain ⟨p, hp, hplt⟩ := irreducibleLtOne hfin hO hOMembership_3 hx₀
  have valuationInProof_92 : ArithmeticHeightTransferCondition F K t p O := ⟨hO, hOMembership_3, hplt⟩
  obtain ⟨π, hπ, hValuationIdentity⟩ := valuationIdentity_237 ht hO hOMembership_3 ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, hwO, hw1, hAevalEqPow, hkeyImpl⟩ := valuationEqAeval_4 ht hfin D hD hp valuationInProof_92 hπ
  have hValuation_11 := kaehlerDifferentialNeZero_3 ht hfin hO hπ
  have hValueNeZero : π ≠ 0 := hπ.2.1
  have hvlt : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hv0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hValueNeZero
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at hkeyImpl
    have integerInProof_25 : O.valuation (D π) = 1 := mul_right_cancel₀ hv0Impl (hkeyImpl.trans (one_mul _).symm)
    rw [mvPolynomialIdentity_635 ht D hValuation_11 f]
    exact mul_mem (finiteDimensionalBas F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp integerInProof_25.le)
  obtain ⟨c, hc⟩ := hdisc
  have hOneBound_27 : aeval t c ∈ O := Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.aevalMemAdjoin hO hOMembership_3 c
  have hAevalEqArithmetic : aeval t P.discr ∈ O := Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.aevalMemAdjoin hO hOMembership_3 _
  have hLe_59 : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr hAevalEqArithmetic) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hOneBound_27)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have hyO : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.aevalMemAdjoin hO hOMembership_3 g)
    have hint : IsIntegral O y := ⟨P.map ψ, hmonImpl.map ψ, by rw [eval₂_map]; exact hSubringGtMvPolynomial.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have intermediateFieldAdjoin_54 : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨hOMembership_3, Set.singleton_subset_iff.mpr hyO⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := hSubringGtMvPolynomial.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), hmonImpl.leadingCoeff, mul_one] at hab
  have logHeightLeFinrank := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, hSubringGtMvPolynomial.root, zero_mul, zero_add, eval₂_C] at logHeightLeFinrank
  have hbO : b.eval₂ φ y ∈ O := intermediateFieldAdjoin_54 (evalMemAdjoin t y b)
  have hUMemO : u ∈ O := intermediateFieldAdjoin_54 (evalMemAdjoin t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation logHeightLeFinrank
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, hLe_59] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr hUMemO) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have hBSubsetO : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨hOMembership_3,
      Set.insert_subset_iff.mpr ⟨hyO, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have hSubsetAdjoinIdentity_11 : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have hSubringIdentityIdentity_5 : D t ∈ B := by rw [hD]; exact B.one_mem
  have hByIdentity_731 : D y ∈ B := by
    have h := evalMemAdjoin_2 D hD y P
    rw [hSubringGtMvPolynomial.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem hSubsetAdjoinIdentity_11) (hsub h)
  have hBMembershipIdentity_7 : D u ∈ B := bMembership_11 D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact hSubringIdentityIdentity_5
      · rw [Set.mem_singleton_iff.mp hs]; exact hByIdentity_731)
    (evalMemAdjoin t y (derivative P))
  have hbal : ∀ z ∈ B, D z ∈ B := fun z hz => bMembership_11 D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact hSubringIdentityIdentity_5
      · exact hByIdentity_731
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem hSubsetAdjoinIdentity_11 2)) hBMembershipIdentity_7) hz
  have hordImpl : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h hCardEqBy_2 hDegIdentity_2
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have listHeightLog : h ≠ 0 := by rintro rfl; rw [map_zero] at hDegIdentity_2; exact pow_ne_zero N hv0Impl hDegIdentity_2.symm
    set g := h / π ^ N with hg
    have hMulEqOne_3 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N hValueNeZero)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hDegIdentity_2, map_pow, div_self (pow_ne_zero _ hv0Impl)]
    have hValuationBound_2 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := finiteDimensionalBas F K t ht hfin O π hO hπ g hValuationBound_2
    have isHomogeneousTotalDegree_4 : D h = π ^ (N - 1) * D π * ((N : K) * g + π * mvPolynomialInProof_99 F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [hMulEqOne_3, Derivation.leibniz, Derivation.leibniz_pow, mvPolynomialIdentity_635 ht D hValuation_11 g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := valuationIdentity_25 hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * mvPolynomialInProof_99 F K π g) = 1 := by
      have hlt : O.valuation (π * mvPolynomialInProof_99 F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) hvlt
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have rationalInProof_3 : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [isHomogeneousTotalDegree_4, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, hkeyImpl, ← pow_succ,
        Nat.sub_add_cancel hN]
    have hLogIdentity_69 : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at rationalInProof_3; exact pow_ne_zero N hv0Impl rationalInProof_3.symm
    obtain ⟨a', b', hab'⟩ := hValuationIdentity (D h) hLogIdentity_69
    have hM := valuationIdentity_202 hValueNeZero hvlt (hBSubsetO _ (hbal h hCardEqBy_2)) hab'
    rw [hM, ← pow_add] at rationalInProof_3
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr hv0Impl) hvlt.ne rationalInProof_3
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (hbal h hCardEqBy_2) hM) dvd_rfl
  obtain ⟨bbImpl, hbbImpl, hAdjoinEq⟩ := bNeAeval_2 hfin hSubringGtMvPolynomial.adjoin_eq π
  obtain ⟨j, hj⟩ := Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.valuationIdentity_88 valuationInProof_92 hp hbbImpl
  have hvImpl : O.valuation (aeval t bbImpl * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, hAevalEqPow, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := hordImpl _ _ (hsub hAdjoinEq) hvImpl
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem valuationIdentity_19 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (hSubringGtMvPolynomial : IsModel P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : AlgebraMapCondition_8 F K O) (hOMembership_3 : t ∈ O) (hrltImpl : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := hSubringGtMvPolynomial.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hSubringGtMvPolynomial.natDegree_eq ▸ hSubringGtMvPolynomial.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have hAevalEqBy_3 : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.valuationEqOne_10 hr0
      (Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.aevalMemAdjoin hO hOMembership_3 r) h] at hrltImpl
    exact lt_irrefl _ hrltImpl
  obtain ⟨p, hp, hplt⟩ := irreducibleLtOne hfin hO hOMembership_3 hAevalEqBy_3
  have valuationInProof_92 : ArithmeticHeightTransferCondition F K t p O := ⟨hO, hOMembership_3, hplt⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.valuationEqOne_26 valuationInProof_92
      ((hp.coprime_iff_not_dvd).mpr h)] at hrltImpl
    exact lt_irrefl _ hrltImpl
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.valuationEqOne_26 valuationInProof_92 ((hp.coprime_iff_not_dvd).mpr hps)
  have hSMemO : aeval t s ∈ O := Arithmetic.CurveFunctionFields.CharZeroValuationSubringCondition_15.aevalMemAdjoin hO hOMembership_3 s
  obtain ⟨π, hπ, hValuationIdentity⟩ := valuationIdentity_237 ht hO hOMembership_3 ⟨_, hAevalEqBy_3⟩
  obtain ⟨e, w, he, hwO, hw1, hAevalEqPow, hkeyImpl⟩ := valuationEqAeval_4 ht hfin D hD hp valuationInProof_92 hπ
  have hValueNeZero : π ≠ 0 := hπ.2.1
  have hvlt : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hv0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hValueNeZero
  set W := w * aeval t s with hW
  have hLeTransIdentity_8 : aeval t (p * s) = π ^ e * W := by rw [map_mul, hAevalEqPow, hW]; ring
  have hW1Impl : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have hWO : W ∈ O := mul_mem hwO hSMemO
  refine ⟨e, π, he, ?_, hValueNeZero, hvlt, ?_, ?_, ?_⟩
  · rw [hSubringGtMvPolynomial.natDegree_eq]
    exact eLeFinrank hfin hp valuationInProof_92 (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 hAevalEqPow
  · intro f hf
    obtain ⟨a, b, hab⟩ := hValuationIdentity f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ hv0Impl, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hv0Impl)]
    exact hab
  · rw [hLeTransIdentity_8, map_mul, hW1Impl, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m hValueNeZero
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ hv0Impl)]
    have hValuationBound_2 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hbal : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ hValueNeZero, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with hcmImpl
    have hAevalIdentity_178 : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', hLeTransIdentity_8, hfg, Derivation.leibniz, hbal, Derivation.leibniz, Derivation.leibniz_pow,
        hcmImpl]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have hByIdentity_809 : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [hcmImpl, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have hlt1 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have hgleImpl := valuationLeMax_3 ht hfin D hO hπ hkeyImpl hValuationBound_2
      have hWleImpl := valuationLeMax_3 ht hfin D hO hπ hkeyImpl hWO
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, hW1Impl, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt hgleImpl hvlt
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hByIdentity_809)).trans
          hWleImpl) hvlt
    rw [hAevalIdentity_178, map_mul, map_zpow₀, ← hvf]
    have rEqZero : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr rEqZero) hlt1

end DivEqOfEqMulMemToSubalgebraTheory

open DivEqOfEqMulMemToSubalgebraTheory in
public theorem hdiscValuationIdentity : LiftCondition_168 := by
  intro _ F K _ _ _ _ P t y r D k O _ hSubringGtMvPolynomial hmonImpl hD hr hdisc hO hOMembership_3
  exact ⟨fun h1 f hf => xMemO_3 D hSubringGtMvPolynomial hmonImpl hD hdisc hO hOMembership_3 h1 hf,
    fun hlt => valuationIdentity_19 D hSubringGtMvPolynomial hD hr hO hOMembership_3 hlt⟩

end Corollaries.Curves
