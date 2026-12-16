import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace expInj

theorem powIdentity_174 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOctic (c • u) = c ^ 8 * planeOctic u := by
  simp only [planeOctic, octicQuartic, Pi.smul_apply, smul_eq_mul]
  ring

theorem conjIdentityEqZero_3 (j : Fin 3) : pairSwap j 0 = 0 := by
  fin_cases j <;> decide

theorem logHeightIdentity_7 (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {a : Fin 4 → F | a 0 = 1 ∧ logHeight a ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => {x : F | logHeight₁ x ≤ B})
    (fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)).subset ?_
  rintro a ⟨h0, hB⟩
  refine Set.mem_univ_pi.2 fun i => ?_
  show logHeight₁ (a i) ≤ B
  have e : (![a i, 1] : Fin 2 → F) = a ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [h0]
  rw [logHeight₁_eq_logHeight, e]
  exact (logHeight_comp_le _ a).trans hB

theorem conjIdentityIdentity_6 (F : Type) [Field F] [CharZero F] (hD : PrimeCharPCondition) (hC : (ellipticAffinePoints F).Finite)
    (j : Fin 3) :
    {a : Fin 4 → F | a 0 = 1 ∧ IsNondegenerateZeroSum a ∧ planeOctic (a ∘ pairSwap j) = 0}.Finite := by
  let φ : (Fin 4 → F) → Fin 4 → F := fun a => (-32 / a (pairSwap j 3)) • (a ∘ pairSwap j)
  refine Set.Finite.of_finite_image (f := φ) (((hD F).union (hC.image octicParam)).subset ?_) ?_
  · rintro _ ⟨a, ⟨h0, hP, hO⟩, rfl⟩
    by_cases hm : φ a ∈ octicParam '' ellipticAffinePoints F
    · exact Or.inr hm
    · refine Or.inl ⟨?_, ?_, ?_, hm⟩
      · show -32 / a (pairSwap j 3) * a (pairSwap j 3) = -32
        exact div_mul_cancel₀ _ (hP.2.1 _)
      · show ∑ i, -32 / a (pairSwap j 3) * a (pairSwap j i) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp (pairSwap j) a, hP.1, mul_zero]
      · simp only [φ, powIdentity_174, hO, mul_zero]
  · intro a ha b hb hab
    have h0 := congrFun hab 0
    simp only [φ, Pi.smul_apply, Function.comp_apply, conjIdentityEqZero_3, ha.1, hb.1, smul_eq_mul,
      mul_one] at h0
    have hc : (-32 / a (pairSwap j 3)) ≠ 0 := div_ne_zero (by norm_num) (ha.2.1.2.1 _)
    funext i
    have hi := congrFun hab ((pairSwap j).symm i)
    simp only [φ, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul] at hi
    rw [← h0] at hi
    exact mul_left_cancel₀ hc hi

theorem forward (hA : SevenFullHeightBound) (hD : PrimeCharPCondition) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (h : {a : Fin 4 → F | a 0 = 1 ∧ IsNondegenerateZeroSum a ∧ IsSevenFullOutside S a}.Infinite) : (ellipticAffinePoints F).Infinite := by
  intro hC
  apply h
  refine ((logHeightIdentity_7 F (ack 13 28 * count (· ∈ S) +
      ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|))).union
    (Set.finite_iUnion fun j => conjIdentityIdentity_6 F hD hC j)).subset ?_
  rintro a ⟨h0, hP, hF⟩
  rcases hA F S hS a hP hF with ⟨j, hj⟩ | hb
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, h0, hP, hj⟩)
  · exact Or.inl ⟨h0, hb⟩

theorem powIdentity_1131 {F : Type} [Field F] (c : F) : {y : F | y ^ 2 = c}.Finite := by
  classical
  exact ((Polynomial.nthRoots 2 c).toFinset.finite_toSet).subset fun y hy => by
    simpa [Polynomial.mem_nthRoots] using hy

theorem biUnionFiniteSingletonMem {F : Type} [Field F] (X : Set F) (hX : X.Finite) :
    {P : F × F | P ∈ ellipticAffinePoints F ∧ P.1 ∈ X}.Finite := by
  refine (hX.biUnion fun x _ =>
    (Set.finite_singleton x).prod (powIdentity_1131 (x ^ 3 + x + 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hx⟩
  exact Set.mem_biUnion hx (Set.mk_mem_prod rfl hP)

theorem powIdentity_1043 {F : Type} [Field F] (d : F) : {x : F | (x + 1) ^ 4 = d}.Finite := by
  classical
  refine (((Polynomial.nthRoots 4 d).toFinset.finite_toSet).image fun z => z - 1).subset ?_
  intro x hx
  refine ⟨x + 1, ?_, by ring⟩
  simpa [Polynomial.mem_nthRoots] using hx

def supportLeLog {F : Type} [Field F] (x : F) : F :=
  (x - 1) * (x + 1) * ((x + 1) ^ 4 + 16) * ((x - 1) ^ 8 - 64 * (x + 1) ^ 4)

theorem heightOneSpectrumDistinct_4 {F : Type} [Field F] [CharZero F] : {x : F | supportLeLog x = 0}.Finite := by
  let q : Polynomial F := (Polynomial.X - 1) * (Polynomial.X + 1) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 8 - 64 * (Polynomial.X + 1) ^ 4)
  have logHeightLeFinrank : ∀ x, q.eval x = supportLeLog x := by intro x; simp [q, supportLeLog]
  refine (Arithmetic.LevelSeven.Field.equivIdentityAlgebraMap.evalIdentity_293 q ?_).subset ?_
  · rw [logHeightLeFinrank]; norm_num [supportLeLog]
  · intro x hx
    show q.eval x = 0
    rw [logHeightLeFinrank]
    exact hx

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuationLeOne_110 (h2 : v.valuation F 2 = 1) : v.valuation F 3 ≤ 1 := by
  have h3 : (3 : F) = 1 + 2 := by norm_num
  rw [h3]
  exact Valuation.map_add_le _ (by rw [map_one]) h2.le

theorem valuationEqOne_95 (h2 : v.valuation F 2 = 1) : v.valuation F 4 = 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]

theorem valuationEqWithZero_9 (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2) (h2 : v.valuation F 2 = 1)
    (hX : x + 1 ≠ 0) (hm : x ^ 2 + 3 - 2 * y ≠ 0) (hp : x ^ 2 + 3 + 2 * y ≠ 0) :
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 - 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 + 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x + 1) = WithZero.exp (2 * n)) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have h3 := valuationLeOne_110 v h2
  have h4 := valuationEqOne_95 v h2
  have hprodImpl : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hx1 : x - 1 ≠ 0 := fun h => mul_ne_zero hp hm (by rw [hprodImpl, h]; ring)
  have hValuationIdentity_86 : v.valuation F (2 * y) = v.valuation F y := by rw [Valuation.map_mul, h2, one_mul]
  rcases lt_or_ge 1 (v.valuation F x) with hA | hB
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hA
    obtain ⟨cardBound_4, hkx⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hx0
    have hk : 0 < cardBound_4 := by rw [hkx, e0, WithZero.exp_lt_exp] at hA; exact hA
    have hx1Impl : v.valuation F (x + 1) = WithZero.exp cardBound_4 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hA), hkx]
    have hx3 : v.valuation F (x ^ 3) = WithZero.exp (3 * cardBound_4) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hx2 : v.valuation F (x ^ 2) = WithZero.exp (2 * cardBound_4) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hlt : v.valuation F (x + 2) < v.valuation F (x ^ 3) := by
      rw [hx3]
      refine lt_of_le_of_lt (Valuation.map_add_le _ hkx.le (h2.le.trans ?_)) ?_
      · rw [e0, WithZero.exp_le_exp]; omega
      · rw [WithZero.exp_lt_exp]; omega
    have hPolynomialIdentity_6 : v.valuation F (y ^ 2) = WithZero.exp (3 * cardBound_4) := by
      rw [hy, show x ^ 3 + x + 2 = x ^ 3 + (x + 2) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, hx3]
    have hy0 : y ≠ 0 := by rintro rfl; simp at hPolynomialIdentity_6; exact WithZero.exp_ne_zero hPolynomialIdentity_6.symm
    obtain ⟨grpOverEqSpan, uInProof_2⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hy0
    have hyk : 2 * grpOverEqSpan = 3 * cardBound_4 := by
      rw [map_pow, uInProof_2, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hPolynomialIdentity_6
      push_cast at hPolynomialIdentity_6
      exact hPolynomialIdentity_6
    have hsq : v.valuation F (x ^ 2 + 3) = WithZero.exp (2 * cardBound_4) := by
      rw [Valuation.map_add_eq_of_lt_left _
        (lt_of_le_of_lt h3 (by rw [hx2, e0, WithZero.exp_lt_exp]; omega)), hx2]
    have hlt2 : v.valuation F (2 * y) < v.valuation F (x ^ 2 + 3) := by
      rw [hValuationIdentity_86, uInProof_2, hsq, WithZero.exp_lt_exp]; omega
    have hValuationEqBy_56 : v.valuation F (-(2 * y)) < v.valuation F (x ^ 2 + 3) := by
      rwa [Valuation.map_neg]
    refine ⟨⟨cardBound_4 / 2, ?_⟩, ⟨cardBound_4 / 2, ?_⟩, ⟨cardBound_4 / 2, ?_⟩⟩
    · rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hValuationEqBy_56, hsq, WithZero.exp_inj]; omega
    · rw [Valuation.map_add_eq_of_lt_left _ hlt2, hsq, WithZero.exp_inj]; omega
    · rw [hx1Impl, WithZero.exp_inj]; omega
  · have hValuationIdentity_117 : v.valuation F (x + 1) ≤ 1 := Valuation.map_add_le _ hB (by rw [map_one])
    have hMaxBound_3 : v.valuation F y ≤ 1 := by
      by_contra hc
      push Not at hc
      have hy0 : y ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨grpOverEqSpan, uInProof_2⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hy0
      have hk : 0 < grpOverEqSpan := by rw [uInProof_2, e0, WithZero.exp_lt_exp] at hc; exact hc
      have hle : v.valuation F (x ^ 3 + x + 2) ≤ 1 :=
        Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 3) hB) h2.le
      rw [← hy, map_pow, uInProof_2, ← WithZero.exp_nsmul, e0, WithZero.exp_le_exp,
        nsmul_eq_mul] at hle
      push_cast at hle
      omega
    rcases lt_or_eq_of_le hValuationIdentity_117 with hX1 | hX1
    · obtain ⟨kX, realInProof_48⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hX
      have hk : kX < 0 := by rw [realInProof_48, e0, WithZero.exp_lt_exp] at hX1; exact hX1
      have hX2 : v.valuation F ((x + 1) ^ 2) < 1 := by
        rw [map_pow, realInProof_48, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
        push_cast
        omega
      have hcXImpl : ∀ c : F, v.valuation F c ≤ 1 → v.valuation F (c * (x + 1)) < 1 := by
        intro c hc
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hX1
      have hq : v.valuation F ((x + 1) ^ 2 + (-3) * (x + 1) + 4) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ hX2 (hcXImpl _ (by rw [Valuation.map_neg]; exact h3))), h4]
      have hfac : y ^ 2 = (x + 1) * ((x + 1) ^ 2 + (-3) * (x + 1) + 4) := by
        linear_combination hy
      have hy2 : v.valuation F (y ^ 2) = WithZero.exp kX := by
        rw [hfac, Valuation.map_mul, hq, mul_one, realInProof_48]
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact WithZero.exp_ne_zero hy2.symm
      obtain ⟨grpOverEqSpan, uInProof_2⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hy0
      have hyk : 2 * grpOverEqSpan = kX := by
        rw [map_pow, uInProof_2, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy2
        push_cast at hy2
        exact hy2
      have hylt : v.valuation F (2 * y) < 1 := by
        rw [hValuationIdentity_86, uInProof_2, e0, WithZero.exp_lt_exp]; omega
      have hg : ∀ s : F, v.valuation F s < 1 →
          v.valuation F ((x + 1) ^ 2 + (-2) * (x + 1) + s + 4) = 1 := by
        intro s hs
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hX2
            (hcXImpl _ (by rw [Valuation.map_neg]; exact h2.le))) hs), h4]
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨grpOverEqSpan, ?_⟩⟩
      · rw [show x ^ 2 + 3 - 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + -(2 * y) + 4 by ring,
          hg _ (by rwa [Valuation.map_neg])]
        simp
      · rw [show x ^ 2 + 3 + 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + 2 * y + 4 by ring, hg _ hylt]
        simp
      · rw [realInProof_48, WithZero.exp_inj]; omega
    · have hgleImpl : ∀ s : F, v.valuation F s ≤ 1 → v.valuation F (x ^ 2 + 3 + s) ≤ 1 :=
        fun s hs => Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 2) h3) hs
      have hmle : v.valuation F (x ^ 2 + 3 - 2 * y) ≤ 1 := by
        rw [sub_eq_add_neg]; exact hgleImpl _ (by rw [Valuation.map_neg, hValuationIdentity_86]; exact hMaxBound_3)
      have hpleImpl : v.valuation F (x ^ 2 + 3 + 2 * y) ≤ 1 := hgleImpl _ (by rw [hValuationIdentity_86]; exact hMaxBound_3)
      obtain ⟨k1Impl, hk1Impl⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hx1
      have hpowImpl : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) =
          WithZero.exp (4 * k1Impl) := by
        rw [← Valuation.map_mul, hprodImpl, map_pow, hk1Impl, ← WithZero.exp_nsmul, nsmul_eq_mul]
        norm_num
      have honeImpl : v.valuation F (x ^ 2 + 3 + 2 * y) = 1 ∨
          v.valuation F (x ^ 2 + 3 - 2 * y) = 1 := by
        by_contra hc
        push Not at hc
        have hplt := lt_of_le_of_ne hpleImpl hc.1
        have hmlt := lt_of_le_of_ne hmle hc.2
        have hsum : v.valuation F (x ^ 2 + 3) < 1 := by
          have := Valuation.map_add_lt _ hplt hmlt
          rwa [show x ^ 2 + 3 + 2 * y + (x ^ 2 + 3 - 2 * y) = 2 * (x ^ 2 + 3) by ring,
            Valuation.map_mul, h2, one_mul] at this
        have hk1' : k1Impl < 0 := by
          have : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' hpleImpl) hmlt
          rw [hpowImpl, e0, WithZero.exp_lt_exp] at this
          omega
        have hsq1 : v.valuation F ((x - 1) ^ 2) < 1 := by
          rw [map_pow, hk1Impl, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
          push_cast
          omega
        have hlinImpl : v.valuation F (2 * (x - 1)) < 1 := by
          rw [Valuation.map_mul, h2, one_mul, hk1Impl, e0, WithZero.exp_lt_exp]; exact hk1'
        have h1 : v.valuation F ((x - 1) ^ 2 + 2 * (x - 1) + 4) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ (by
            rw [h4]; exact Valuation.map_add_lt _ hsq1 hlinImpl), h4]
        rw [show (x - 1) ^ 2 + 2 * (x - 1) + 4 = x ^ 2 + 3 by ring] at h1
        rw [h1] at hsum
        exact lt_irrefl _ hsum
      rcases honeImpl with h1 | h1
      · refine ⟨⟨k1Impl, ?_⟩, ⟨0, by rw [h1]; simp⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, one_mul] at hpowImpl
        exact hpowImpl
      · refine ⟨⟨0, by rw [h1]; simp⟩, ⟨k1Impl, ?_⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, mul_one] at hpowImpl
        exact hpowImpl

end Val

theorem mulNeZeroSmulApply_3 {F : Type} [Field F] {c : F} (hc : c ≠ 0) {s : Fin 4 → F} (hs : IsNondegenerateZeroSum s) :
    IsNondegenerateZeroSum (c • s) := by
  refine ⟨?_, fun i => mul_ne_zero hc (hs.2.1 i), fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.1, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_ne_zero hc (hs.2.2 i j hij)

theorem fullInProof_2 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fin 4 → F)
    (h8Impl : ∀ v ∉ S, ∀ i, ∃ n : ℤ, v.valuation F (u i) = WithZero.exp (8 * n))
    {c : F} (hc : c ≠ 0) : IsSevenFullOutside S (c • u) := by
  intro v hvImpl k hk i
  obtain ⟨subringInProof_24, hni⟩ := h8Impl v hvImpl i
  obtain ⟨mulIdentity_16, hnk⟩ := h8Impl v hvImpl k
  obtain ⟨toSubringInProof, realInProof_40⟩ := equivIdentityAlgebraMap.valuationEqWithZero_2 v hc
  have hik := hk i
  simp only [Pi.smul_apply, smul_eq_mul, Valuation.map_mul] at hik
  rw [hni, hnk, realInProof_40, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp] at hik
  have hr : (c • u) i / (c • u) k = u i / u k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hr, map_div₀, hni, hnk, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le (show subringInProof_24 ≤ mulIdentity_16 by omega) with h | h
  · left
    rw [h, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem algebIdentity {F : Type} [Field F] [NumberField F] (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2)
    (hb : supportLeLog x ≠ 0) : IsNondegenerateZeroSum (octicParam (x, y)) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = 1 →
        ∀ i, ∃ n : ℤ, v.valuation F (octicParam (x, y) i) = WithZero.exp (8 * n) := by
  simp only [supportLeLog, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨hx1, hX⟩, h3⟩, h4⟩ := hb
  have e0 : octicParam (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have e1 : octicParam (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have e2 : octicParam (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have e3Impl : octicParam (x, y) 3 = -32 := rfl
  have hprodImpl : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hm : x ^ 2 + 3 - 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← hprodImpl, h, mul_zero])
  have hp : x ^ 2 + 3 + 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← hprodImpl, h, zero_mul])
  refine ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun v h2 i => ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, e3Impl]
    linear_combination 8 * hy
  · fin_cases i
    · exact pow_ne_zero 2 hm
    · exact pow_ne_zero 2 hp
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hX)
    · show (-32 : F) ≠ 0
      norm_num
  · have h01Impl : octicParam (x, y) 0 + octicParam (x, y) 1 ≠ 0 := by
      rw [e0, e1]; intro h; apply h3; linear_combination (1 / 2) * h - 4 * hy
    have h23 : octicParam (x, y) 2 + octicParam (x, y) 3 ≠ 0 := by
      rw [e2, e3Impl]; intro h; apply h3; linear_combination (-1 / 2) * h
    have hAddSubgroupBound : octicParam (x, y) 0 + octicParam (x, y) 2 ≠ 0 := by
      rw [e0, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 - 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 - 2 * y) ^ 2) * h
    have h13 : octicParam (x, y) 1 + octicParam (x, y) 3 ≠ 0 := by
      rw [e1, e3Impl]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 - 2 * y) ^ 2 - 32) * h
    have hAddNeZero_2 : octicParam (x, y) 0 + octicParam (x, y) 3 ≠ 0 := by
      rw [e0, e3Impl]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 + 2 * y) ^ 2 - 32) * h
    have h12 : octicParam (x, y) 1 + octicParam (x, y) 2 ≠ 0 := by
      rw [e1, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 + 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 + 2 * y) ^ 2) * h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h01Impl | exact h23 | exact hAddSubgroupBound | exact h13 | exact hAddNeZero_2 | exact h12
      | exact (add_comm _ _).trans_ne h01Impl | exact (add_comm _ _).trans_ne h23
      | exact (add_comm _ _).trans_ne hAddSubgroupBound | exact (add_comm _ _).trans_ne h13
      | exact (add_comm _ _).trans_ne hAddNeZero_2 | exact (add_comm _ _).trans_ne h12
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := valuationEqWithZero_9 v x y hy h2 hX hm hp
    fin_cases i
    · refine ⟨a, ?_⟩
      show v.valuation F ((x ^ 2 + 3 - 2 * y) ^ 2) = _
      rw [map_pow, ha, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨b, ?_⟩
      show v.valuation F ((x ^ 2 + 3 + 2 * y) ^ 2) = _
      rw [map_pow, hb, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨c, ?_⟩
      show v.valuation F (-2 * (x + 1) ^ 4) = _
      rw [Valuation.map_mul, Valuation.map_neg, h2, one_mul, map_pow, hc, ← WithZero.exp_nsmul,
        WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      show v.valuation F (-32) = _
      rw [Valuation.map_neg, show (32 : F) = 2 ^ 5 by norm_num, map_pow, h2, one_pow]
      simp

theorem backward (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS2 : ∀ v ∉ S, v.valuation F 2 = 1) (h : (ellipticAffinePoints F).Infinite) :
    {a : Fin 4 → F | a 0 = 1 ∧ IsNondegenerateZeroSum a ∧ IsSevenFullOutside S a}.Infinite := by
  let G : Set (F × F) := {P | P ∈ ellipticAffinePoints F ∧ supportLeLog P.1 ≠ 0}
  have hG : G.Infinite := by
    intro hGf
    apply h
    refine (hGf.union (biUnionFiniteSingletonMem _ heightOneSpectrumDistinct_4)).subset ?_
    intro P hP
    by_cases hb : supportLeLog P.1 = 0
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl ⟨hP, hb⟩
  let f : F × F → Fin 4 → F := fun P => (octicParam P 0)⁻¹ • octicParam P
  have hmem : ∀ P ∈ G, f P ∈ {a : Fin 4 → F | a 0 = 1 ∧ IsNondegenerateZeroSum a ∧ IsSevenFullOutside S a} := by
    rintro ⟨x, y⟩ ⟨hP, hb⟩
    obtain ⟨hpr, h8Impl⟩ := algebIdentity x y hP hb
    have hc : (octicParam (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    refine ⟨?_, mulNeZeroSmulApply_3 hc hpr, fullInProof_2 S _ (fun v hvImpl => h8Impl v (hS2 v hvImpl)) hc⟩
    show (octicParam (x, y) 0)⁻¹ * octicParam (x, y) 0 = 1
    exact inv_mul_cancel₀ (hpr.2.1 0)
  have hSLeUniv : ∀ a : Fin 4 → F, {P | P ∈ G ∧ f P = a}.Finite := by
    intro a
    refine (biUnionFiniteSingletonMem _ (powIdentity_1043 (16 * a 2 / a 3))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨hP, hb⟩, rfl⟩
    refine ⟨hP, ?_⟩
    obtain ⟨hpr, -⟩ := algebIdentity x y hP hb
    have hc : (octicParam (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    show (x + 1) ^ 4 = 16 * ((octicParam (x, y) 0)⁻¹ * (-2 * (x + 1) ^ 4)) /
      ((octicParam (x, y) 0)⁻¹ * -32)
    have h0 := hpr.2.1 0
    field_simp
    ring
  intro hA
  apply hG
  have himgImpl : (f '' G).Finite := hA.subset (by rintro _ ⟨P, hP, rfl⟩; exact hmem P hP)
  refine (himgImpl.biUnion fun a _ => hSLeUniv a).subset ?_
  intro P hP
  exact Set.mem_biUnion (Set.mem_image_of_mem f hP) ⟨hP, rfl⟩

end expInj

theorem expInj : ArithmeticPlaneOcticCondition_4 := by
  intro hA hD F _ _ S hS hS2
  exact ⟨expInj.forward hA hD F S hS, expInj.backward F S hS2⟩

end Arithmetic.PlaneOctic
