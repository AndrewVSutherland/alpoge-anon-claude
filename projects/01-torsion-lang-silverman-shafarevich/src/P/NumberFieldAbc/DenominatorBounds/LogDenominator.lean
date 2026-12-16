import P.EffectiveVojtaInequality.DegreeOneCharPStep.InlIdentity
import P.EffectiveVojtaInequality.DegreeOneCharPStep.DerivationLeAdd
import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticFixedDegree
import P.EffectiveVojtaInequality.DegreeOneTransfer.NumberFieldInfinitePlace

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open AbcStatement (ht)
open Fintype (card)


private theorem mvPolynomialMemBoundedDegree (bGt : EffectiveForm.MvPolynomialBoundedDegreeCondition) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → Bounded g P → Bounded g' P) ∧
      (∀ g, Bounded g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, Bounded g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), Bounded g P → Bounded g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, Bounded g P → Bounded g' Q → Bounded (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded g (f i)) →
        Bounded (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (bGt σ τ g g' P P).1 h hP, fun g => (bGt σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (bGt σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (bGt σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((bGt σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (bGt σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem polynomialInProof_9 (bGt : EffectiveForm.MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : Bounded g q) : EffectiveForm.NatDegreeBoundedDegreeCondition g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (mvPolynomialMemBoundedDegree (τ := σ) bGt).2.1 g

private theorem effectiveFormPolynomial (bGt : EffectiveForm.MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    EffectiveForm.NatDegreeBoundedDegreeCondition g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (mvPolynomialMemBoundedDegree (τ := σ) bGt).2.2.1 g
  · exact (mvPolynomialMemBoundedDegree (τ := σ) bGt).2.1 g

private theorem lenLeAdd {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem logDenominator : EffectiveFormExplicitInequalities_2 := by
  intro logInProof arithmeticInProof denominator bGt merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g evalEqZero_3 hn hy
    hyg hγ hsize hchain F _ _ J c t a b hJImpl hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have hexpImpl : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have hCardEqLeMulOfPosLeft : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have hCardEqLeMulOfPosLeft_2 : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have hCardIdentity_49 : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := mvPolynomialMemBoundedDegree (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) bGt
  obtain ⟨hBGt_4, -, -, -, -, -⟩ := mvPolynomialMemBoundedDegree (σ := γ ⊕ ι) (τ := μ) bGt
  obtain ⟨mono₁, -, -, hMonoInProof_3, -, -⟩ := mvPolynomialMemBoundedDegree (σ := Option γ ⊕ LeadInlCarrier ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) bGt
  have hAevalIdentity_6 : arithmeticFixedDegree_12 n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ arithmeticFixedDegree_12 n g := by rw [hAevalIdentity_6]; nlinarith
  have hgSImpl : g ≤ arithmeticFixedDegree_12 n g := by rw [hAevalIdentity_6]; nlinarith
  have hgIImpl : existsLogCard 0 1 (arithmeticFixedDegree_12 n g) + 4 * g = arithmeticFixedDegree_10 n g := rfl
  have hcover : ∀ j, EffectiveForm.ModelProximityRelations.BoundedDegreeCondition_2 (arithmeticFixedDegree_12 n g) (𝒜.valuationIdentity_6 j) := fun j =>
    ⟨hBGt_4 hgSImpl hsize.1, effectiveFormPolynomial bGt (by omega), fun f i => polynomialInProof_9 bGt (hBGt_4 hgSImpl (hsize.2.1 j f i)),
      fun f => polynomialInProof_9 bGt (hBGt_4 hgSImpl (hsize.2.2.1 j f))⟩
  choose den cof num hden hValuedStrictBound hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.valuationIdentity_6 j) (n * g) 0 (arithmeticFixedDegree_12 n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', hInlIdentity_78, hLamBound_4⟩ := inlIdentity_24 (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (arithmeticFixedDegree_10 n g)
    fun i => hBGt_4 (by omega) (hsize.2.2.2 i)
  have hL := powBoundInProof_270 arithmeticInProof hn hny hyg
  have hsL : arithmeticFixedDegree_16 n y g = (arithmeticFixedDegree_10 n g + 2) ^ 20 + 4 * existsLogCard 0 1 (arithmeticFixedDegree_17 n g) + 4 + arithmeticFixedDegree_11 y +
      g * existsLogCard 0 1 (arithmeticFixedDegree_12 n g) + 2 * arithmeticFixedDegree_10 n g + g * g + 2 * g + 2 := rfl
  have hPowIdentity_340 : arithmeticFixedDegree_10 n g ≤ (arithmeticFixedDegree_10 n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have algebraMapInProof_178 : card μ * existsLogCard 0 1 (arithmeticFixedDegree_12 n g) ≤ g * existsLogCard 0 1 (arithmeticFixedDegree_12 n g) := Nat.mul_le_mul_right _ hμg
  have hCardEqMulLeMulRight : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine numberFieldInfinitePlace logInProof denominator bGt (matrixSubmoduleZMod := fun g => (g + 2) ^ 20) (SubringMvPolynomialCondition := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (arithmeticFixedDegree_10 n g) (arithmeticFixedDegree_17 n g) (arithmeticFixedDegree_16 n y g) (arithmeticFixedDegree_11 y)
    ((arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (arithmeticFixedDegree_8 g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    evalEqZero_3 den cof num ρ' hn hchain hpres hLamBound_4 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (hValuedStrictBound j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, arithmeticFixedDegree_11]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (hInlIdentity_78 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [arithmeticFixedDegree_17]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => derivationLeAdd 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b hJImpl hct hD hβ hρ hza hzb
  · have h : g ≤ arithmeticFixedDegree_10 n g := by omega
    exact ⟨hBGt_4 h hsize.1, fun j f i => hBGt_4 h (hsize.2.1 j f i), fun j f => hBGt_4 h (hsize.2.2.1 j f),
      fun i => hBGt_4 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      arithmeticFixedDegree_11]
    exact lenLeAdd hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => hMonoInProof_3 (algebraMapIdentity_9 j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have herase : (Finset.univ.erase l.1).card * existsLogCard 0 1 (arithmeticFixedDegree_12 n g) ≤ g * existsLogCard 0 1 (arithmeticFixedDegree_12 n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (hMonoInProof_3 _ (hnum l.1 l.2)) (prod _ _ fun j _ => hMonoInProof_3 (algebraMapIdentity_9 j) (hden j)))
    rw [hsL]
    omega
  · rw [arithmeticFixedDegree_17]
    omega

end Arithmetic.FixedDegree
