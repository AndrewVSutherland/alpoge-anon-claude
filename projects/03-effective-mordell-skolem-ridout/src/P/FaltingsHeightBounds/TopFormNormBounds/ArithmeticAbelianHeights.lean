module
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition3

@[expose] public section

namespace Arithmetic.AbelianHeights

open Module

section Trace

variable {K N : Type*} [Field K] [Field N]

private lemma comapIffValuation_34 (valuationSubringInProof_120 : ValuationSubring N) (f : K →+* N) (x : K) :
    x ∈ valuationSubringInProof_120.comap f ↔ valuationSubringInProof_120.valuation (f x) ≤ 1 := by
  rw [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]

private lemma isUnitIffValuation (valuationSubringInProof_120 : ValuationSubring N) (f : K →+* N) (b : valuationSubringInProof_120.comap f) :
    IsUnit b ↔ valuationSubringInProof_120.valuation (f b) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (comapIffValuation_34 valuationSubringInProof_120 f _).1 (u : valuationSubringInProof_120.comap f).2
    have h2 := (comapIffValuation_34 valuationSubringInProof_120 f _).1
      ((u⁻¹ : (valuationSubringInProof_120.comap f)ˣ) : valuationSubringInProof_120.comap f).2
    have hmul : (u : valuationSubringInProof_120.comap f) * ((u⁻¹ : (valuationSubringInProof_120.comap f)ˣ) : valuationSubringInProof_120.comap f) = 1 := u.mul_inv
    have h3 := congrArg (fun z : valuationSubringInProof_120.comap f => valuationSubringInProof_120.valuation (f (z : K))) hmul
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h3
    refine le_antisymm h1 ?_
    calc (1 : valuationSubringInProof_120.ValueGroup) = _ := h3.symm
      _ ≤ valuationSubringInProof_120.valuation (f ((u : valuationSubringInProof_120.comap f) : K)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have hb0Impl : (b : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h
      exact zero_ne_one h
    have hinv : (b : K)⁻¹ ∈ valuationSubringInProof_120.comap f := by
      rw [comapIffValuation_34, map_inv₀, map_inv₀, h, inv_one]
    have hm : b * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hb0Impl])
    exact ⟨⟨b, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma asIdealEqIdeal (valuationSubringInProof_120 : ValuationSubring N) (f : K →+* N)
    (hA : IsDiscreteValuationRing (valuationSubringInProof_120.comap f)) :
    ∃ p : K, p ≠ 0 ∧ valuationSubringInProof_120.valuation (f p) < 1 ∧ ∀ c : K, c ≠ 0 → valuationSubringInProof_120.valuation (f c) ≤ 1 →
      ∃ m : ℕ, valuationSubringInProof_120.valuation (f c) = valuationSubringInProof_120.valuation (f p) ^ m := by
  have := hA
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (valuationSubringInProof_120.comap f)
  refine ⟨π, fun h => hπ.ne_zero (Subtype.ext (by simpa using h)), ?_, ?_⟩
  · exact lt_of_le_of_ne ((comapIffValuation_34 valuationSubringInProof_120 f _).1 π.2)
      (fun h => hπ.not_isUnit ((isUnitIffValuation valuationSubringInProof_120 f π).2 h))
  · intro c hc hc1
    have hCNotMemAdjoin : c ∈ valuationSubringInProof_120.comap f := (comapIffValuation_34 valuationSubringInProof_120 f c).2 hc1
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨c, hCNotMemAdjoin⟩ : valuationSubringInProof_120.comap f)) (fun h => hc (by simpa using congrArg Subtype.val h)) hπ
    have hu1 := (isUnitIffValuation valuationSubringInProof_120 f (u : valuationSubringInProof_120.comap f)).1 u.isUnit
    have h3 := congrArg (fun z : valuationSubringInProof_120.comap f => valuationSubringInProof_120.valuation (f (z : K))) hu
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h3
    refine ⟨m, ?_⟩
    calc valuationSubringInProof_120.valuation (f c) = _ := h3
      _ = _ := by rw [hu1, one_mul]

end Trace

section Independence

variable {F N : Type*} [Field F] [Field N] [Algebra F N]

private lemma linearIndependentInProof_34 (valuationSubringInProof_120 : ValuationSubring N) {ι : Type*}
    (x : ι → N) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j (a b : F), a ≠ 0 → b ≠ 0 →
      valuationSubringInProof_120.valuation (algebraMap F N a * x i) = valuationSubringInProof_120.valuation (algebraMap F N b * x j) → i = j) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have htermImpl : ∀ j, g j • x j = algebraMap F N (g j) * x j := fun j => Algebra.smul_def _ _
  set t := s.filter (fun j => g j ≠ 0) with ht
  have hitImpl : i ∈ t := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨k, zeroLeCardDistinct, hExistsMaxImage_2⟩ :=
    t.exists_max_image (fun j => valuationSubringInProof_120.valuation (algebraMap F N (g j) * x j)) ⟨i, hitImpl⟩
  have hk : g k ≠ 0 := (Finset.mem_filter.1 zeroLeCardDistinct).2
  have hInfinitePlaceEqLog_2 : ∑ j ∈ t, algebraMap F N (g j) * x j = 0 := by
    simp_rw [htermImpl] at hsum
    rw [← hsum, ht, Finset.sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, map_zero, zero_mul])
  have hk0Impl : valuationSubringInProof_120.valuation (algebraMap F N (g k) * x k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero _).2 hk) (hx k))
  have hrestImpl : valuationSubringInProof_120.valuation (∑ j ∈ t.erase k, algebraMap F N (g j) * x j) <
      valuationSubringInProof_120.valuation (algebraMap F N (g k) * x k) := by
    refine Valuation.map_sum_lt _ hk0Impl (fun j hj => lt_of_le_of_ne ?_ ?_)
    · exact hExistsMaxImage_2 j (Finset.mem_of_mem_erase hj)
    · intro h
      exact Finset.ne_of_mem_erase hj
        (hd j k (g j) (g k) (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 hk h)
  rw [← Finset.add_sum_erase t _ zeroLeCardDistinct] at hInfinitePlaceEqLog_2
  have := Valuation.map_add_eq_of_lt_left _ hrestImpl
  rw [hInfinitePlaceEqLog_2, map_zero] at this
  exact hk0Impl this.symm

private lemma valuationIdentity_204 (valuationSubringInProof_120 : ValuationSubring N) {x : N} (hx : x ≠ 0) (a b : F)
    (hb : b ≠ 0) (i d : ℕ)
    (h : valuationSubringInProof_120.valuation (algebraMap F N a * x ^ i) = valuationSubringInProof_120.valuation (algebraMap F N b * x ^ (i + d))) :
    valuationSubringInProof_120.valuation (x ^ d) = valuationSubringInProof_120.valuation (algebraMap F N (a / b)) := by
  have hxi : valuationSubringInProof_120.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hx)
  have hb' : valuationSubringInProof_120.valuation (algebraMap F N b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hb)
  simp only [pow_add, map_mul] at h
  rw [← mul_assoc, mul_right_comm (valuationSubringInProof_120.valuation (algebraMap F N b))] at h
  have h2 := mul_right_cancel₀ hxi h
  rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']

private lemma valuationDistinct_17 [FiniteDimensional F N] (valuationSubringInProof_120 : ValuationSubring N) {x : N}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : F, a ≠ 0 ∧ valuationSubringInProof_120.valuation (x ^ k) = valuationSubringInProof_120.valuation (algebraMap F N a) := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F (fun i : Fin (finrank F N + 1) => x ^ (i : ℕ)) := by
    refine linearIndependentInProof_34 valuationSubringInProof_120 _ (fun i => pow_ne_zero _ hx) ?_
    intro i j a b ha hb h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (a / b) (div_ne_zero ha hb)
        (valuationIdentity_204 valuationSubringInProof_120 hx a b hb _ _ h)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (b / a) (div_ne_zero hb ha)
        (valuationIdentity_204 valuationSubringInProof_120 hx b a ha _ _ h.symm)
  have := hli.fintype_card_le_finrank
  simp at this

end Independence

private theorem isDiscreteValuationRingComap_3 {L' N : Type} [Field L'] [Field N]
    [Algebra L' N] (F : IntermediateField L' N) (valuationSubringInProof_120 : ValuationSubring N) [FiniteDimensional F N]
    (hA : IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap F N)))
    (E : IntermediateField L' N) (hFE : F ≤ E) :
    IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap E N)) := by
  classical
  obtain ⟨p, hp0, hp1, hpF⟩ := asIdealEqIdeal valuationSubringInProof_120 (algebraMap F N) hA
  set P : N := algebraMap F N p with hP
  have hP0 : valuationSubringInProof_120.valuation P ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have hpreimageSub : P ∈ E := hFE p.2
  have hF1Impl : ∀ c : F, c ≠ 0 → valuationSubringInProof_120.valuation (algebraMap F N c) < 1 →
      valuationSubringInProof_120.valuation (algebraMap F N c) ≤ valuationSubringInProof_120.valuation P := by
    intro c hc hc1
    obtain ⟨m, hm⟩ := hpF c hc hc1.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [hm, h0, pow_zero] at hc1
      exact absurd hc1 (lt_irrefl 1)
    · rw [hm]
      calc _ ≤ valuationSubringInProof_120.valuation P ^ 1 := pow_le_pow_right_of_le_one' hp1.le hpos
        _ = _ := pow_one _
  have hsep : ∀ γ δ : valuationSubringInProof_120.ValueGroup, valuationSubringInProof_120.valuation P ≤ γ → δ < 1 → γ < δ →
      ∀ a b : F, a ≠ 0 → b ≠ 0 →
        valuationSubringInProof_120.valuation (algebraMap F N a) * γ ≠ valuationSubringInProof_120.valuation (algebraMap F N b) * δ := by
    intro γ δ hγ hδ hMulEqOne_6 a b ha hb h
    have hva : valuationSubringInProof_120.valuation (algebraMap F N a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
    have hc : valuationSubringInProof_120.valuation (algebraMap F N (b / a)) * δ = γ := by
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hva]
    have hc1 : valuationSubringInProof_120.valuation (algebraMap F N (b / a)) < 1 := by
      by_contra hgeImpl
      push Not at hgeImpl
      have : δ ≤ γ := by
        rw [← hc]
        exact le_mul_of_one_le_left' hgeImpl
      exact absurd hMulEqOne_6 (not_lt.2 this)
    have hcp := hF1Impl _ (div_ne_zero hb ha) hc1
    have : γ < valuationSubringInProof_120.valuation P :=
      calc γ = _ := hc.symm
        _ ≤ valuationSubringInProof_120.valuation P * δ := by gcongr
        _ < valuationSubringInProof_120.valuation P := mul_lt_of_lt_one_right (zero_lt_iff.2 hP0) hδ
    exact absurd hγ (not_le.2 this)
  set T : Set valuationSubringInProof_120.ValueGroup :=
    {γ | ∃ y ∈ E, valuationSubringInProof_120.valuation y = γ ∧ valuationSubringInProof_120.valuation P ≤ γ ∧ γ < 1} with hT
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hsTImpl, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank F N + 1)
    have hmem : ∀ γ : s, ∃ y ∈ E, valuationSubringInProof_120.valuation y = γ ∧ valuationSubringInProof_120.valuation P ≤ γ ∧
        (γ : valuationSubringInProof_120.ValueGroup) < 1 :=
      fun γ => hsTImpl γ.2
    choose y isAlgebraicInProof_148 hyv hyp hy1 using hmem
    have hli : LinearIndependent F y := by
      refine linearIndependentInProof_34 valuationSubringInProof_120 y (fun γ h => ?_) ?_
      · have := hyv γ
        rw [h, map_zero] at this
        exact hP0 (le_antisymm (this ▸ hyp γ) zero_le)
      · intro γ δ a b ha hb h
        rw [map_mul, map_mul, hyv, hyv] at h
        rcases lt_trichotomy (γ : valuationSubringInProof_120.ValueGroup) δ with hlt | heq | hgt
        · exact absurd h (hsep _ _ (hyp γ) (hy1 δ) hlt a b ha hb)
        · exact Subtype.ext heq
        · exact absurd h.symm (hsep _ _ (hyp δ) (hy1 γ) hgt b a hb ha)
    have := hli.fintype_card_le_finrank
    simp [hcard] at this
  have hPdimT : valuationSubringInProof_120.valuation P ∈ T := ⟨P, hpreimageSub, rfl, le_rfl, hp1⟩
  obtain ⟨γ₀, ⟨ϖ, hIsUnitEqBy_15, hValuationEqWithZero_2, hPMemSubmoduleDep_2, hSubMemIdeal_2⟩, hmax⟩ := Set.exists_max_image T id hTfin ⟨_, hPdimT⟩
  have hValueNonneg_24 : γ₀ ≠ 0 := fun h => hP0 (le_antisymm (h ▸ hPMemSubmoduleDep_2) zero_le)
  have hValueNeZero_16 : ϖ ≠ 0 := fun h => hValueNonneg_24 (by rw [← hValuationEqWithZero_2, h, map_zero])
  have hValuationEqBy_38 : ∀ y ∈ E, valuationSubringInProof_120.valuation y < 1 → valuationSubringInProof_120.valuation y ≤ γ₀ := by
    intro y hy hy1
    by_cases hAlgebraicNumbersDivisibility : valuationSubringInProof_120.valuation P ≤ valuationSubringInProof_120.valuation y
    · exact hmax _ ⟨y, hy, rfl, hAlgebraicNumbersDivisibility, hy1⟩
    · exact (lt_of_not_ge hAlgebraicNumbersDivisibility).le.trans hPMemSubmoduleDep_2
  have hlowImpl : ∀ y : N, y ≠ 0 → valuationSubringInProof_120.valuation y ≤ 1 → ∃ M : ℕ, γ₀ ^ M ≤ valuationSubringInProof_120.valuation y := by
    intro y hy0 hy1
    obtain ⟨k, hk, a, ha, hya⟩ := valuationDistinct_17 (F := F) valuationSubringInProof_120 hy0
    rw [map_pow] at hya
    obtain ⟨m, hm⟩ := hpF a ha (by rw [← hya]; exact pow_le_one' hy1 k)
    obtain ⟨k', hk', c, hc, hHkValuationDistinct⟩ := valuationDistinct_17 (F := F) valuationSubringInProof_120 hValueNeZero_16
    rw [map_pow, hValuationEqWithZero_2] at hHkValuationDistinct
    have hc1 : valuationSubringInProof_120.valuation (algebraMap F N c) < 1 := by
      rw [← hHkValuationDistinct]
      exact pow_lt_one₀ zero_le hSubMemIdeal_2 hk'.ne'
    have hcP := hF1Impl c hc hc1
    refine ⟨k' * m, ?_⟩
    calc γ₀ ^ (k' * m) = (γ₀ ^ k') ^ m := pow_mul _ _ _
      _ ≤ valuationSubringInProof_120.valuation P ^ m := by rw [hHkValuationDistinct]; gcongr
      _ = valuationSubringInProof_120.valuation y ^ k := by rw [← hm, hya]
      _ ≤ valuationSubringInProof_120.valuation y ^ 1 := pow_le_pow_right_of_le_one' hy1 hk
      _ = valuationSubringInProof_120.valuation y := pow_one _
  have hpowImpl : ∀ y ∈ E, y ≠ 0 → valuationSubringInProof_120.valuation y ≤ 1 → ∃ n : ℕ, valuationSubringInProof_120.valuation y = γ₀ ^ n := by
    intro y isAlgebraicInProof_148 hy0 hy1
    have hex : ∃ M : ℕ, ¬ valuationSubringInProof_120.valuation y ≤ γ₀ ^ (M + 1) := by
      obtain ⟨M, hM⟩ := hlowImpl y hy0 hy1
      exact ⟨M, not_le.2 ((pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hValueNonneg_24) hSubMemIdeal_2
        (Nat.lt_succ_self M)).trans_le hM)⟩
    refine ⟨Nat.find hex, ?_⟩
    set n := Nat.find hex with hn
    have appLeStep : valuationSubringInProof_120.valuation y ≤ γ₀ ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]
        exact hy1
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hpos
        have := Nat.find_min hex (show n' < Nat.find hex by omega)
        rw [not_not] at this
        rw [hn', zero_add]
        exact this
    refine le_antisymm appLeStep (not_lt.1 fun hlt => ?_)
    have hEIdentity_2 : y / ϖ ^ n ∈ E := div_mem isAlgebraicInProof_148 (pow_mem hIsUnitEqBy_15 n)
    have hyz : valuationSubringInProof_120.valuation y = valuationSubringInProof_120.valuation (y / ϖ ^ n) * γ₀ ^ n := by
      have h5 : valuationSubringInProof_120.valuation (y / ϖ ^ n * ϖ ^ n) = valuationSubringInProof_120.valuation y := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hValueNeZero_16)]
      rw [map_mul, map_pow, hValuationEqWithZero_2] at h5
      exact h5.symm
    have hz1Impl : valuationSubringInProof_120.valuation (y / ϖ ^ n) < 1 := by
      by_contra hgeImpl
      push Not at hgeImpl
      have : γ₀ ^ n ≤ valuationSubringInProof_120.valuation y := by
        rw [hyz]
        exact le_mul_of_one_le_left' hgeImpl
      exact absurd hlt (not_lt.2 this)
    have hAlgebraMapDistinct_8 := hValuationEqBy_38 _ hEIdentity_2 hz1Impl
    have hfin : valuationSubringInProof_120.valuation y ≤ γ₀ ^ (n + 1) := by
      rw [hyz, pow_succ']
      gcongr
    exact Nat.find_spec hex hfin
  have hComapIdentity_5 : (⟨ϖ, hIsUnitEqBy_15⟩ : E) ∈ valuationSubringInProof_120.comap (algebraMap E N) :=
    (comapIffValuation_34 valuationSubringInProof_120 _ _).2 (hValuationEqWithZero_2 ▸ hSubMemIdeal_2.le)
  set B := valuationSubringInProof_120.comap (algebraMap E N) with hB
  let w : B := ⟨⟨ϖ, hIsUnitEqBy_15⟩, hComapIdentity_5⟩
  have hwv : valuationSubringInProof_120.valuation (algebraMap E N (w : E)) = γ₀ := hValuationEqWithZero_2
  have hle1 : ∀ b : B, valuationSubringInProof_120.valuation (algebraMap E N (b : E)) ≤ 1 :=
    fun b => (comapIffValuation_34 valuationSubringInProof_120 _ _).1 b.2
  have hirr : Irreducible w := by
    refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [isUnitIffValuation, hwv] at hu
      exact absurd hu hSubMemIdeal_2.ne
    · by_contra hnuImpl
      push Not at hnuImpl
      have ha1Impl : valuationSubringInProof_120.valuation (algebraMap E N (a : E)) < 1 :=
        lt_of_le_of_ne (hle1 a) (fun h => hnuImpl.1 ((isUnitIffValuation valuationSubringInProof_120 _ a).2 h))
      have hb1 : valuationSubringInProof_120.valuation (algebraMap E N (b : E)) < 1 :=
        lt_of_le_of_ne (hle1 b) (fun h => hnuImpl.2 ((isUnitIffValuation valuationSubringInProof_120 _ b).2 h))
      have ha2Impl := hValuationEqBy_38 _ (a : E).2 ha1Impl
      have hb2 := hValuationEqBy_38 _ (b : E).2 hb1
      have h3 := congrArg (fun z : B => valuationSubringInProof_120.valuation (algebraMap E N (z : E))) hab
      simp only [MulMemClass.coe_mul, map_mul] at h3
      rw [hwv] at h3
      have : γ₀ < γ₀ :=
        calc γ₀ = _ := h3
          _ ≤ γ₀ * γ₀ := mul_le_mul' ha2Impl hb2
          _ < γ₀ := mul_lt_of_lt_one_right (zero_lt_iff.2 hValueNonneg_24) hSubMemIdeal_2
      exact lt_irrefl _ this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨w, hirr, fun {x} hx => ?_⟩
  have hxE : ((x : E) : N) ∈ E := (x : E).2
  have hx0 : ((x : E) : N) ≠ 0 := by
    intro h
    apply hx
    ext
    simpa using h
  obtain ⟨n, hn⟩ := hpowImpl _ hxE hx0 (hle1 x)
  have hw0 : (w : E) ≠ 0 := by
    intro h
    apply hValueNeZero_16
    simpa [w] using congrArg (fun e : E => (e : N)) h
  have hn' : valuationSubringInProof_120.valuation (algebraMap E N (x : E)) = γ₀ ^ n := hn
  have hvalImpl : valuationSubringInProof_120.valuation (algebraMap E N ((x : E) / (w : E) ^ n)) = 1 := by
    rw [map_div₀, map_pow, map_div₀, map_pow, hwv, hn', div_self (pow_ne_zero _ hValueNonneg_24)]
  have huB : (x : E) / (w : E) ^ n ∈ B := (comapIffValuation_34 valuationSubringInProof_120 _ _).2 hvalImpl.le
  have hu : IsUnit (⟨_, huB⟩ : B) := (isUnitIffValuation valuationSubringInProof_120 _ _).2 hvalImpl
  refine ⟨n, hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

theorem arithmeticAbelianHeights_22 : CharZeroIntermediateFieldCondition_24 := by
  intro L' N _ _ _ _ F valuationSubringInProof_120 hfin hA E hFE
  exact isDiscreteValuationRingComap_3 F valuationSubringInProof_120 hA E hFE

end Arithmetic.AbelianHeights
