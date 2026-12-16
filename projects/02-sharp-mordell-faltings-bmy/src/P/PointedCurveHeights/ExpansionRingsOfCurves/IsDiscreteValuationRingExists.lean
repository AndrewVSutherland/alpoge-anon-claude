import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace isDiscreteValuationRingExists_3

variable {K : Type} [Field K]

theorem valuationLtOne_59 {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem valuationEqOne_11 {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem valuationLtOne_200 {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end isDiscreteValuationRingExists_3

theorem isDiscreteValuationRingExists_3 : ModelConditionCondition_27 := by
  intro hb hcg eqnCutSubIff M Γ P₀ T B hB P hP W hWP hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hIsLocalRingIdentity_2 : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have hFPImpl : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hAlgebraMapEqBy_44 : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨hFPImpl _, hFPImpl _⟩
  have hValuationIdentity_109 : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    isDiscreteValuationRingExists_3.valuationEqOne_11 (hinj a ha) (hAlgebraMapEqBy_44 a ha).1 (hAlgebraMapEqBy_44 a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have hValueNeZero : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π hValueNeZero
  have hpP : p ∈ P := (hAlgebraMapEqBy_44 π hValueNeZero).1
  have hAlgebraMapEqBy_13 : p⁻¹ ∈ P := (hAlgebraMapEqBy_44 π hValueNeZero).2
  have hpW : W.valuation p < 1 := hW.2 π hIsLocalRingIdentity_2
  have hdivImpl : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have hPW : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (isDiscreteValuationRingExists_3.valuationLtOne_59 hWP hx).le
  have germ : ∀ Q A, ValuationSubringAbsoluteValueData Γ Q A → DominatesImpl W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have hProjectiveVarietiesBound : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have setInProof_2 : (A : Set M.K) ⊆ P := fun x hx => hWP (hdom.1 hx)
    obtain ⟨huniq, hred⟩ := eqnCutSubIff M Γ Q A (insert P₀ T) hA hB.powDvdIdeal hB.place P
      (Set.mem_insert_of_mem _ hP) setInProof_2
    have hleInProof : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have hdownImpl : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b hMem_21 hQ
      obtain ⟨c, hc, a, haAImpl, ha⟩ := hred ⟨b, hA.le hMem_21⟩ hMem_21 hQ
      obtain ⟨c', rfl⟩ := hdivImpl c hc
      refine ⟨c' • a, A.smul_mem haAImpl c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have hWLePow : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b hMem_21 hsizeInProof_2
      refine lt_of_le_of_ne (hleInProof _ hMem_21) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b hMem_21 h1
      exact hsizeInProof_2.ne (isDiscreteValuationRingExists_3.valuationEqOne_11 h0 (hProjectiveVarietiesBound b hMem_21) (hProjectiveVarietiesBound _ hinv))
    have hValuationIdentity_94 : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => hdownImpl b hb (hWLePow b hb h)
    have hValuationLeOneIffIdentity_9 : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b hMem_21 h; exact ⟨b, hMem_21, by simpa using h⟩
      | succ k ih =>
        intro y hy b hMem_21 h
        have hsizeInProof_2 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact isDiscreteValuationRingExists_3.valuationLtOne_200 (mul_mem (W.pow_mem hValuationLeOneIffIdentity_9 k) hy) hpW
          have h2 := isDiscreteValuationRingExists_3.valuationLtOne_59 hWP h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', hHb_2, hb'⟩ := hValuationIdentity_94 b hMem_21 hsizeInProof_2
        refine ih y hy b' hHb_2 ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact isDiscreteValuationRingExists_3.valuationLtOne_200 hAlgebraMapEqBy_13 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, hValuationIdentity_94, ?_⟩
    intro y hy
    obtain ⟨c, hc, hCNotMemAdjoin, -⟩ := hA.chartImpl
    obtain ⟨hD, -, hDmem⟩ := hb.dimensionInProof_23 M c hc
    have polynomialInProof_117 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (hDmem x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (hAlgebraMapEqBy_44 a ha).2 (setInProof_2 (hCNotMemAdjoin hax))
    obtain ⟨s, boundedDegree_140, hs1, hsy⟩ :=
      ((hb.dimensionInProof_5 M.K _ hD.isDedekindDomainInProof hD.fraction).2.2 P polynomialInProof_117).1 y (hWP hy)
    obtain ⟨a1, ha1Impl, hHDmem⟩ := (hDmem s).1 boundedDegree_140
    obtain ⟨a2, ha2Impl, hHDmem_2⟩ := (hDmem (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha2Impl hπ
    obtain ⟨s2, hs2Impl⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have hMulSmulIdentity : s2 ∈ A := by rw [hs2Impl, mul_smul]; exact A.smul_mem (hCNotMemAdjoin hHDmem) _
    obtain ⟨t1, ht1Impl⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have hSmulMemIdentity_3 : t1 ∈ A := by rw [ht1Impl]; exact A.smul_mem (hCNotMemAdjoin hHDmem_2) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [hs2Impl, ht1Impl, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have hValuationIdentity_128 : P.valuation s2 = 1 := by
      rw [hs2Impl, Algebra.smul_def, map_mul, hValuationIdentity_109 _ (mul_ne_zero u.ne_zero ha1Impl), one_mul]
      exact hs1
    have hPowEqIdeal_4 : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have hallImpl : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, hMulSmulIdentity, by simp⟩
        | succ n ih =>
          obtain ⟨r, hABound_2, hr⟩ := ih
          rcases lt_or_eq_of_le (hleInProof ⟨r, hA.le hABound_2⟩ hABound_2) with hlt | heq
          · obtain ⟨b', hHb_2, hb'⟩ := hdownImpl r hABound_2 hlt
            refine ⟨b', hHb_2, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (isDiscreteValuationRingExists_3.valuationLtOne_200 (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r hABound_2 heq
            exact absurd ⟨n, r, hABound_2, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, setInProof_2 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have hJImpl : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let pAImpl : A := algebraMap M.O A π
      have hCoeffMemComap : (pAImpl : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J pAImpl}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, hJImpl] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply isDiscreteValuationRingExists_3.valuationLtOne_59 hWP
          have e : ((z * pAImpl - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [hCoeffMemComap]
          rw [← e]
          exact hz
        have hPowEqPolynomial_2 : W.valuation ((z : M.K) * p) < 1 := isDiscreteValuationRingExists_3.valuationLtOne_200 (hProjectiveVarietiesBound _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation hPowEqPolynomial_2 hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, hMulSmulIdentity⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, hABound_2, hr⟩ := hallImpl n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, hABound_2⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, hJImpl]
        have e : ((⟨r, hABound_2⟩ * pAImpl ^ n - ⟨s2, hMulSmulIdentity⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [hCoeffMemComap]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hJImpl] at hmem
      exact absurd hValuationIdentity_128 (ne_of_lt hmem)
    obtain ⟨e, r, hABound_2, hr0, hAevalEqBy_3, hr⟩ := hPowEqIdeal_4
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem hSmulMemIdentity_3 hAevalEqBy_3) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine isDiscreteValuationRingExists_3.valuationLtOne_200 ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (hWP hy)) (setInProof_2 hAevalEqBy_3)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, hValuationIdentity_94, hsurj⟩ := germ Q A hA hdom
    have hyWImpl : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, haAImpl, ha⟩ := hsurj y hyWImpl
    have haW : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (isDiscreteValuationRingExists_3.valuationLtOne_59 hWP ha)
    obtain ⟨b', hHb_2, hb'⟩ := hValuationIdentity_94 a haAImpl haW
    refine ⟨π, hIsLocalRingIdentity_2, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (hPW _ (isDiscreteValuationRingExists_3.valuationLtOne_200 hAlgebraMapEqBy_13 ha))
        (hPW _ (isDiscreteValuationRingExists_3.valuationLtOne_200 hAlgebraMapEqBy_13 hb'))) (hdom.1 hHb_2)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨hfVImpl, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' hNormal hPInProof_12 => by
        by_cases h : P' = P₀
        · rw [h] at hPInProof_12
          have h' := huniq P₀ (Set.mem_insert _ _) hPInProof_12
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h hNormal
      exact hA.existsHyperfilterGerm f hfVImpl a ha haf
    · rintro ⟨a, haAImpl, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 haAImpl) (hPW _ ha)

end Arithmetic.SmoothCurve
