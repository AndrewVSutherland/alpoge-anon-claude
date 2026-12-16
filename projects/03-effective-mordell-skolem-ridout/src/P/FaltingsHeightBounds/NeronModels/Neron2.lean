module
public import P.FaltingsHeightBounds.NeronModels.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem neron (hT : NumberFieldHeightOneSpectrum_55) (hG : LinearOrderedCommGroupWithZeroInProof) (hD : NumberFieldSubringCondition_6) : LogConditionCondition := by
  intro hU L K _ _ _ _ g l E w R u D ev hl valuationInProof_86 hu hValuationIdentity hfin hR logHeightLeFinrank hValuationEqOne hstab
  obtain ⟨τ, mvPowerSeries_49, hSupportedEqBy, valuationInProof_91⟩ := hT L K g l E w R u D ev hl valuationInProof_86 hR logHeightLeFinrank hValuationEqOne hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 valuationInProof_86
  have hAlgebraMapNeZero : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hLENeZero : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ hAlgebraMapNeZero
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), logHeightLeFinrank _⟩
  let U : Fin g → R := fun i => u i - integerInProof_4 R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have hValueNonneg_38 : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have hTeqImpl : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) hValueNonneg_38
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 hLENeZero
    simp only [U, T, hValueNonneg_38]
    field_simp
    rfl
  have integerInProof_30 : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : integerInProof_4 R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (logHeightLeFinrank _)⟩ := rfl
    simp only [U, map_sub, hSupportedEqBy, this, mvPowerSeries_49 _ _ (logHeightLeFinrank _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (integerInProof_4 R _ hR') U Q) =
      (tendstoDistinct ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    mvPolynomialEqTendstoDistinct R _ hR' U τ mvPowerSeries_49 _ integerInProof_30
  have hValuePos_40 : ∀ Q, (MvPolynomial.eval₂Hom (integerInProof_4 R _ hR') U Q : K) =
      MvPolynomial.aeval T (tendstoDistinct ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    valueNeZero_228 w R hR' hD u e halg τ hLENeZero hε hr
  let ν := valuationMvPolynomial τ hlv valuationInProof_91 hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((hrankHsupp_2 hlv (valuationInProof_91 s)).iffGIdentity.1 h0)
  let valuationInProof_102 := ν.extendToLocalization hS K
  have mvPowerSeries_53 : ∀ r : R, valuationInProof_102 (r : K) = hrankHsupp (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have hvalImpl := algebraMapEqValuation w R τ valuationInProof_102 mvPowerSeries_53 hR' mvPowerSeries_49
  have evalEqNatDegree : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := mvPolynomialIdentity_183 (w.valuation L) hlv hLENeZero P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (integerInProof_4 R _ hR') U Q, ?_, ?_⟩
    · rw [hValuePos_40, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have mvPolynomialInProof_1021 := valuationMvPowerSeries w R τ valuationInProof_102 mvPowerSeries_53 T hAlgebraMapNeZero hvalImpl evalEqNatDegree
  have hequiv := Valuation.isEquiv_valuation_valuationSubring valuationInProof_102
  have hAlgebraicIndependentEqBy_3 : AlgebraicIndependent L T := by
    rw [hTeqImpl]
    exact algebraicIndependentGtAlgebraMap_2 hu _ hLENeZero
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [hTeqImpl, intermediateFieldIdentity_23 _ _ hLENeZero]
    exact hfin
  have kInProof_3 : MvPolynomialAevalCondition_9 w T valuationInProof_102.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((mvPolynomialInProof_1021 P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (mvPolynomialInProof_1021 P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have hValuationSubringIdentity : ∀ x : K, ∃ c : L, valuationInProof_102.valuationSubring.valuation x =
      valuationInProof_102.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := valuationIdentity_38 w R τ valuationInProof_102 mvPowerSeries_53 hlv valuationInProof_91 hinj hvalImpl x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ valuationInProof_102.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ valuationInProof_102.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      valuationInProof_102.valuationSubring.valuation (q.eval x) < 1 ∧
        valuationInProof_102.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      bNeMvPolynomial w R τ valuationInProof_102 mvPowerSeries_53 hlv valuationInProof_91 hinj hvalImpl T mvPolynomialInProof_1021 hAlgebraMapNeZero evalEqNatDegree hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have hValueEqZero_18 : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : valuationInProof_102 β = 1 := by
      simp only [β, map_div₀, hB, hvalImpl]
      exact div_self hvb
    have hα' : valuationInProof_102 α' ≤ 1 := by
      simp only [α', map_div₀, hvalImpl]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (mvPolynomialMemIntermediateField T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, hvalImpl]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, hchart⟩ := hU L K g w valuationInProof_102.valuationSubring T hAlgebraicIndependentEqBy_3 hTfin kInProof_3 hValuationSubringIdentity hres
  exact ⟨O', hchart⟩

end Arithmetic.AbelianHeights.Neron.LogConditionCondition
