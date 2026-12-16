module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open IsLocalRing

private theorem maximalIdealIsPrincipal {S : Type*} [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsNoetherianRing S] [IsIntegrallyClosed S] {B C : S} (hB : B ≠ 0)
    (hMatrixBound_2 : B ∈ maximalIdeal S) (hmC : ∀ w ∈ maximalIdeal S, ∃ g, C * w = B * g)
    (hC : ∀ g, C ≠ B * g) : (maximalIdeal S).IsPrincipal := by
  by_cases h1 : ∀ w ∈ maximalIdeal S, ∃ g ∈ maximalIdeal S, C * w = B * g
  · exfalso
    let L := FractionRing S
    let u : L := algebraMap S L C / algebraMap S L B
    have hAlgebraMapIdentity_8 : algebraMap S L B ≠ 0 := by
      simpa using (IsFractionRing.injective S L).ne hB
    let N : Submodule S L := Submodule.map (Algebra.linearMap S L) (maximalIdeal S)
    have hN : N ≠ ⊥ := by
      intro h
      have : algebraMap S L B ∈ N := Submodule.mem_map_of_mem hMatrixBound_2
      rw [h, Submodule.mem_bot] at this
      exact hAlgebraMapIdentity_8 this
    have hN' : N.FG := (IsNoetherian.noetherian (maximalIdeal S)).map _
    have hu : IsIntegral S u := by
      refine isIntegral_of_smul_mem_submodule N hN hN' u ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨g, hg, hEvalEqZero⟩ := h1 w hw
      refine ⟨g, hg, ?_⟩
      simp only [Algebra.linearMap_apply, smul_eq_mul, u]
      rw [div_mul_eq_mul_div, ← map_mul, hEvalEqZero, map_mul, mul_div_cancel_left₀ _ hAlgebraMapIdentity_8]
    obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.1 hu
    apply hC e
    apply IsFractionRing.injective S L
    rw [map_mul, he, mul_div_cancel₀ _ hAlgebraMapIdentity_8]
  · push Not at h1
    obtain ⟨z, hz, hz'⟩ := h1
    obtain ⟨v, hvImpl⟩ := hmC z hz
    have hvu : IsUnit v := by
      by_contra submoduleZMod_125
      exact hz' v ((mem_maximalIdeal v).2 submoduleZMod_125) hvImpl
    refine ⟨⟨z, le_antisymm ?_ ?_⟩⟩
    · intro w hw
      obtain ⟨g, hg⟩ := hmC w hw
      have : B * (v * w) = B * (z * g) :=
        calc B * (v * w) = (C * z) * w := by rw [hvImpl]; ring
          _ = z * (C * w) := by ring
          _ = z * (B * g) := by rw [hg]
          _ = B * (z * g) := by ring
      have h2 : v * w = z * g := mul_left_cancel₀ hB this
      refine Ideal.mem_span_singleton'.2 ⟨g * ↑hvu.unit⁻¹, ?_⟩
      calc g * ↑hvu.unit⁻¹ * z = (z * g) * ↑hvu.unit⁻¹ := by ring
        _ = (v * w) * ↑hvu.unit⁻¹ := by rw [h2]
        _ = w := by rw [mul_comm v, mul_assoc, IsUnit.mul_val_inv, mul_one]
    · exact (Ideal.span_singleton_le_iff_mem _).2 hz

private theorem heightEqOne {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] {b c : R} (hb : b ≠ 0) (P : Ideal R) [P.IsPrime]
    (hP : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {b}) : P.height = 1 := by
  let S := Localization.AtPrime P
  have hM : P.primeCompl ≤ nonZeroDivisors R := P.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S hM
  have : IsDomain S := IsLocalization.isDomain_localization hM
  have : IsIntegrallyClosed S :=
    isIntegrallyClosed_of_isLocalization (R := R) (S := S) P.primeCompl hM
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hB : algebraMap R S b ≠ 0 := fun h => hb (hinj (by rw [map_zero]; exact h))
  have hBNotMemRoots : b ∈ P := (hP b).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b))
  have hMatrixBound_2 : algebraMap R S b ∈ maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P b).2 hBNotMemRoots
  have hmC : ∀ w ∈ maximalIdeal S, ∃ g, algebraMap R S c * w = algebraMap R S b * g := by
    intro w hw
    obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
    have hr : r ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff S P r t).1 hw
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 ((hP r).1 hr)
    refine ⟨IsLocalization.mk' S e t, ?_⟩
    rw [← IsLocalization.mk'_one (M := P.primeCompl) S c,
      ← IsLocalization.mk'_one (M := P.primeCompl) S b, ← IsLocalization.mk'_mul,
      mul_comm c r, ← he, mul_comm e b, ← IsLocalization.mk'_mul]
  have hC : ∀ g, algebraMap R S c ≠ algebraMap R S b * g := by
    intro g hg
    obtain ⟨e, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl g
    have h1 : algebraMap R S (t * c) = algebraMap R S (b * e) := by
      rw [map_mul, map_mul, ← IsLocalization.mk'_spec S e t, hg]
      ring
    have h2 : t * c = b * e := hinj h1
    exact t.2 ((hP t).2 (Ideal.mem_span_singleton'.2 ⟨e, by rw [h2, mul_comm]⟩))
  have hpr := maximalIdealIsPrincipal hB hMatrixBound_2 hmC hC
  have hnfImpl : ¬ IsField S := by
    rw [isField_iff_maximalIdeal_eq]
    intro h
    rw [h] at hMatrixBound_2
    exact hB hMatrixBound_2
  have isDiscreteValuationRingComap_4 : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hnfImpl).out 1 5).2 hpr
  have h3 := IsLocalization.AtPrime.ringKrullDim_eq_height P S
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h3
  exact_mod_cast h3.symm

private theorem aMemIdeal_3 {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {a b : R} (hb : b ≠ 0)
    (h : ∀ P : Ideal R, P.IsPrime → P.height = 1 → ∃ s ∉ P, s * a ∈ Ideal.span {b}) :
    a ∈ Ideal.span {b} := by
  by_contra ha
  have hx : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hx
  obtain ⟨hPp, c, hc⟩ := isAssociatedPrime_iff.1 hP
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hmem : ∀ r (x : R), r ∈ (⊥ : Submodule R (R ⧸ Ideal.span {b})).colon
      {Ideal.Quotient.mk (Ideal.span {b}) x} ↔ r * x ∈ Ideal.span {b} := by
    intro r x
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hP1 : P.height = 1 := heightEqOne hb P (fun r => by rw [hc, hmem])
  obtain ⟨s, hs, hsa⟩ := h P hPp hP1
  exact hs (hle ((hmem s a).2 hsa))

theorem hnormalLocalization : ArithmeticSchemeSettingCondition_4 := by
  intro hnormal k K _ _ _ _ n A hA q y hy
  let R := Localization.AtPrime q.asIdeal
  have : IsRegularLocalRing R := hA.2.2.1 q
  have hM : q.asIdeal.primeCompl ≤ nonZeroDivisors A := q.asIdeal.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap A R) := IsLocalization.injective R hM
  have : IsDomain R := IsLocalization.isDomain_localization hM
  have : IsNoetherianRing A := by
    have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 hA.1
    exact Algebra.FiniteType.isNoetherianRing k A
  have : IsIntegrallyClosed A := hnormal A hA.2.2.1
  have : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization (R := A) (S := R) q.asIdeal.primeCompl hM
  obtain ⟨a₀, s₀, ha₀, hs₀, realInProof_68, hy₀⟩ := hA.2.1 y
  set β : A := ⟨s₀, hs₀⟩
  have hβ : (β : K) ≠ 0 := realInProof_68
  have houseInProof_10 : (β : K) * y ∈ A := by
    change s₀ * y ∈ A
    rw [hy₀, mul_div_cancel₀ _ realInProof_68]
    exact ha₀
  set α : A := ⟨_, houseInProof_10⟩
  have filterInProof_54 : algebraMap A R β ≠ 0 := by
    intro h
    apply hβ
    rw [← map_zero (algebraMap A R)] at h
    rw [hinj h]; rfl
  have key := aMemIdeal_3 (a := algebraMap A R α) filterInProof_54 (by
    intro P hP hP1
    set p : PrimeSpectrum A := ⟨P.comap (algebraMap A R), Ideal.comap_isPrime _ _⟩
    have hpq : p ≤ q := by
      intro t ht
      by_contra cardLeOfAddLeRight
      have hu : IsUnit (algebraMap A R t) :=
        IsLocalization.map_units R (⟨t, cardLeOfAddLeRight⟩ : q.asIdeal.primeCompl)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)
    have hp1 : p.asIdeal.height = 1 := by
      rw [← hP1]; exact IsLocalization.height_under q.asIdeal.primeCompl P
    obtain ⟨t, ht, intermediateFieldAdjoin_54⟩ := hy p hpq hp1
    refine ⟨algebraMap A R t, ht,
      Ideal.mem_span_singleton'.2 ⟨algebraMap A R ⟨_, intermediateFieldAdjoin_54⟩, ?_⟩⟩
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, α]
    ring)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 key
  obtain ⟨⟨e, u⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl w
  have h1 : algebraMap A R (e * β) = algebraMap A R (α * u) := by
    rw [map_mul, map_mul, ← hw, mul_right_comm, IsLocalization.mk'_spec]
  have h2 : e * β = α * u := hinj h1
  refine ⟨u, u.2, ?_⟩
  have h3 : (e : K) * β = β * y * u := by
    have := congrArg (fun x : A => (x : K)) h2
    simpa using this
  have h4 : (u : K) * y = e := by
    apply mul_left_cancel₀ hβ
    rw [mul_comm (β : K) (e : K), h3]; ring
  rw [h4]; exact e.2

end Arithmetic.V.SchemeSetting
