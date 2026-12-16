import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Points

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.transcendentalIsAlgebraic
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma yMemSubmodule_2 (hov : SubringIsDedekindDomainCondition) (A : Subalgebra E K) (hA : SubalgebraFiniteTypeFiniteTypeQuot A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.isDedekindDomainInProof
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have hsmulImpl : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra hNeInProof
  have hItopImpl : I ≠ ⊤ := fun h => hNeInProof (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hItopImpl
  obtain ⟨a0, ha0, hPowIdentity_154, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ hPowIdentity_154
  obtain ⟨y, s, hIsFractionRingDivSurjective_2, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hIsFractionRingDivSurjective_2
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have hsIImpl : s ∈ I := by
    rw [hI, hsmulImpl]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have e3Impl : (algebraMap A K s : K) = s := rfl
      rw [e2, e3Impl] at e
      field_simp at e
      linear_combination -e
    rw [this, ← hsmulImpl]
    exact hw _ ha0 y
  have hIdealDivisibility : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle hsIImpl))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, hIdealDivisibility⟩
  let W := (v.valuation K).valuationSubring
  have hProjectiveVarietiesBound : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W hProjectiveVarietiesBound
  obtain ⟨s', hToSubringFraction, hgInProof_2, hToSubringFraction_2⟩ := ((hov K A.toSubring hA.isDedekindDomainInProof hA.fraction).2.2 W hProjectiveVarietiesBound).1 _ hW
  have hByIdentity_623 : (⟨s', hToSubringFraction⟩ : A) ∈ I := by
    rw [hI, hsmulImpl]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', hToSubringFraction⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, hToSubringFraction_2⟩
  have hmem : (⟨s', hToSubringFraction⟩ : A) ∈ v.asIdeal := hle hByIdentity_623
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', hToSubringFraction⟩).2 hmem
  have hFraction : s' ∈ W := hProjectiveVarietiesBound hToSubringFraction
  have hunit : IsUnit (⟨s', hFraction⟩ : W) := (W.valuation_eq_one_iff ⟨s', hFraction⟩).2 hgInProof_2
  have hFinitePlaceIdentity_2 : s' ≠ 0 := by
    intro h; rw [h, map_zero] at hgInProof_2; exact zero_ne_one hgInProof_2
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', hFraction⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have hle1 : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hFinitePlaceIdentity_2, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hle1 (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma smoothCurveIdentity (m : ℕ) (c : K) (ω : Ω[K⁄E]) : power E m (c • ω) = c ^ m • power E m ω := by
  unfold power
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end Arithmetic.Parshin.SchemeSetting.transcendentalIsAlgebraic
