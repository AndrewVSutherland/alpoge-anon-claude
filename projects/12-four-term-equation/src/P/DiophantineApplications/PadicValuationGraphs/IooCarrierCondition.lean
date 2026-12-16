import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace arithmeticHstep

def submoduleInProof_520 (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (P : ValuationSubring L) (π : L)
    (n : ℕ) : Submodule k L where
  carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
    f * (if O = P then π ^ n else 1) ∈ O}
  add_mem' := by
    intro a b ha hb O hO
    simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
  zero_mem' := by
    intro O _
    simp
  smul_mem' := by
    intro c f hf O hO
    simp only [Algebra.smul_def, mul_assoc]
    exact O.mul_mem _ _ (hO c) (hf O hO)

def IooCarrierCondition {L : Type} [Field L] (P : ValuationSubring L) (π : L) : Prop :=
  π ≠ 0 ∧ P.valuation π < 1 ∧ ∀ f : L, f ≠ 0 → ∃ n : ℤ, P.valuation (f * π ^ n) = 1

theorem algebraMapEqF_3 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L) (f : L)
    (hf : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → f ∈ O) :
    ∃ c : k, algebraMap k L c = f := by
  by_contra hNeInProof
  push Not at hNeInProof
  have hnot : f ∉ (integralClosure k L).toSubring := by
    intro hmem
    have hint : IsIntegral k f := hmem
    obtain ⟨c, hc⟩ := hC.2 f hint.isAlgebraic
    exact hNeInProof c hc
  obtain ⟨V, hVarsSubsetV, hfVImpl⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  refine hfVImpl (hf V fun c => hVarsSubsetV ?_)
  show algebraMap k L c ∈ (integralClosure k L).toSubring
  exact isIntegral_algebraMap

theorem aevalMemP {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

theorem valuationEqOne_117 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuationEqOne_137 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (aevalMemP P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [valuationEqOne_117 P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, valuationEqOne_117 P hk hp]

theorem valuationIdentity_141 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have hq0Impl : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [valuationEqOne_137 P hk ht q hq0Impl, mul_one]

theorem valuationIdentity_200 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := valuationIdentity_141 P hk ht s hs
  obtain ⟨n, hn⟩ := valuationIdentity_141 P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]

theorem sumNeZero_10 {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, hi0Impl⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact hi0Impl ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)

theorem iNeValuation {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with hvImpl
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNeInProof
    push Not at hNeInProof
    apply sumNeZero_10 P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := hNeInProof
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi hyjImpl heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have hgjImpl : (g j : L) ≠ 0 := left_ne_zero_of_mul hyjImpl
      obtain ⟨scaledDifferentialMinor, subringInProof_24, hi⟩ := valuationIdentity_200 P hk ht _ (g i).2 hgi
      obtain ⟨measurableGtMvPolynomial, matrixCons, hj⟩ := valuationIdentity_200 P hk ht _ (g j).2 hgjImpl
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (subringInProof_24 + measurableGtMvPolynomial) (matrixCons + scaledDifferentialMinor)
      calc v (x i) * v t ^ (subringInProof_24 + measurableGtMvPolynomial)
          = v (x i) * (v (g i : L) * v t ^ scaledDifferentialMinor) * v t ^ measurableGtMvPolynomial := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ scaledDifferentialMinor * v t ^ measurableGtMvPolynomial) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ scaledDifferentialMinor * v t ^ measurableGtMvPolynomial) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ measurableGtMvPolynomial) * v t ^ scaledDifferentialMinor := by ac_rfl
        _ = v (x j) * v t ^ (matrixCons + scaledDifferentialMinor) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem powStrictBound_78 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (hSubMemIdeal_2 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' hSubMemIdeal_2 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)

theorem aEqB_118 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (ha1Impl : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have hSubMemIdeal_2 : γ ≤ 1 := ha.trans ha1Impl.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (powStrictBound_78 hγ hSubMemIdeal_2 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (powStrictBound_78 hγ hSubMemIdeal_2 hb ha1Impl hmn))

theorem powLeC_5 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (hSubMemIdeal_2 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' hSubMemIdeal_2 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)

theorem valuationBound_119 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht0Impl : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (rEqZero : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    iNeValuation P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ rEqZero)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 rEqZero)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact powLeC_5 hγ ht.le hc hf hlt h
  · exact powLeC_5 hγ ht.le hc hf hlt h.symm

theorem valueGroupEqValuation_4 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht0Impl : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have hspImpl : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using hspImpl
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl)
  have hNeInProof : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    iNeValuation P hk ht (fun i => f (i : ℕ)) (fun i => hNeInProof i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact aEqB_118 hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h

theorem valuationBound_124 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (hValueNeZero : 0 < P.valuation π) (primrecSuccPolynomial : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ hValueNeZero primrecSuccPolynomial
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this

theorem valuationIdentity_211 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hValuationBound_3 : P.valuation t ≤ P.valuation π) (hValueNeZero : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (hValuationBound_3.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have hValuationDistinct_4 : π ≠ 0 := (Valuation.ne_zero_iff _).1 hValueNeZero.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ hValueNeZero, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ hValueNeZero]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f hValuationDistinct_4).symm
      rw [e, map_mul, hn, pow_succ]

theorem tNeValuation {k L : Type} [Field k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) :
    ∃ t : L, t ≠ 0 ∧ P.valuation t < 1 ∧ FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨s, hs, hfin⟩, -⟩ := hC
  obtain ⟨hk, hres⟩ := hP
  by_cases hsP : s ∈ P
  · obtain ⟨c, hc⟩ := hres s hsP
    refine ⟨s - algebraMap k L c, ?_, hc, ?_⟩
    · intro h
      apply hs
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    · have e : k⟮s - algebraMap k L c⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2
            (sub_mem (mem_adjoin_simple_self k s) (IntermediateField.algebraMap_mem _ c))
        · apply adjoin_simple_le_iff.2
          have := add_mem (mem_adjoin_simple_self k (s - algebraMap k L c))
            (IntermediateField.algebraMap_mem k⟮s - algebraMap k L c⟯ c)
          simpa using this
      rw [e]
      exact hfin
  · have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.zero_mem)
    refine ⟨s⁻¹, inv_ne_zero hs0, ?_, ?_⟩
    · have : 1 < P.valuation s := by
        rw [← not_le, P.valuation_le_one_iff]
        exact hsP
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ this
    · have e : k⟮s⁻¹⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k s))
        · apply adjoin_simple_le_iff.2
          simpa using inv_mem (mem_adjoin_simple_self k s⁻¹)
      rw [e]
      exact hfin

theorem existsAlgebraMapValuation {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) : ∃ π : L, IooCarrierCondition P π := by
  obtain ⟨t, ht0Impl, ht, hfin⟩ := tNeValuation hC P hP
  have hk : ∀ c : k, algebraMap k L c ∈ P := hP.1
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl)
  obtain ⟨a, ⟨π, hMvPolynomial_3, hValuationBound_3, primrecSuccPolynomial⟩, hmax⟩ := Set.exists_max_image _ id
    (valueGroupEqValuation_4 P hk ht0Impl ht) ⟨P.valuation t, t, rfl, le_rfl, ht⟩
  subst hMvPolynomial_3
  have hValueNeZero : 0 < P.valuation π := hγ.trans_le hValuationBound_3
  have hmax' : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := valuationBound_124 P (valueGroupEqValuation_4 P hk ht0Impl ht) hValueNeZero primrecSuccPolynomial
  have hlowImpl : ∀ f : L, f ≠ 0 → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
    intro f rEqZero hf1
    obtain ⟨N, hN⟩ := valuationBound_119 P hk ht0Impl ht f rEqZero hf1
    apply valuationIdentity_211 P hValuationBound_3 hValueNeZero hmax' (M * N) f _ hf1
    calc P.valuation π ^ (M * N) = (P.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ P.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ P.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 hValueNeZero.ne', primrecSuccPolynomial, ?_⟩
  intro f rEqZero
  rcases lt_trichotomy (P.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := hlowImpl f rEqZero h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hValueNeZero.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : P.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := hlowImpl f⁻¹ (inv_ne_zero rEqZero) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 rEqZero)]

theorem finiteDimensionalInProof_10 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨t0, ht0Impl, hfin⟩, -⟩ := hC
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton ht0Impl ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let intermediateFieldRestrictScalars_2 := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let intermediateFieldRestrictScalars := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ intermediateFieldRestrictScalars_2 := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ intermediateFieldRestrictScalars_2 := Algebra.toModule
  let : SMul k⟮t⟯ intermediateFieldRestrictScalars_2 := Algebra.toSMul
  let : Algebra k⟮t0⟯ intermediateFieldRestrictScalars := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ intermediateFieldRestrictScalars := Algebra.toModule
  let : SMul k⟮t0⟯ intermediateFieldRestrictScalars := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ intermediateFieldRestrictScalars_2 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional intermediateFieldRestrictScalars_2 L := by
    unfold intermediateFieldRestrictScalars_2
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ intermediateFieldRestrictScalars L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ intermediateFieldRestrictScalars L
  have : IsScalarTower k⟮t⟯ intermediateFieldRestrictScalars_2 L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ intermediateFieldRestrictScalars_2 L

theorem integralClosureIff_2 {k L : Type} [Field k] [Field L] [Algebra k L] (t f : L) :
    (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → t ∈ O → f ∈ O) ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := by
  have h := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap k L) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : f ∈ (integralClosure (Algebra.adjoin k {t}).toSubring L).toSubring ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := Iff.rfl
  rw [← key, ← h, Subring.mem_iInf]
  constructor
  · rintro hf ⟨V, hV⟩
    exact hf V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  · intro hf O hk ht
    refine hf ⟨O, ?_⟩
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · rw [Set.mem_singleton_iff.mp hx]
      exact ht

theorem aevalDistinct_17 {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) {ι : Type}
    [Fintype ι] (g : ι → k⟮t⟯) :
    ∃ D : k[X], aeval t D ≠ 0 ∧ ∀ l, ∃ P : k[X], aeval t P = (g l : L) * aeval t D := by
  classical
  have h1 : ∀ l, ∃ P Q : k[X], aeval t Q ≠ 0 ∧ (g l : L) = aeval t P / aeval t Q := by
    intro l
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g l : L)).1 (g l).2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs]
      simp
    · exact ⟨r, s, hs, hrs⟩
  choose P Q hQ hPQ using h1
  refine ⟨∏ l, Q l, ?_, fun l => ⟨P l * ∏ l' ∈ Finset.univ.erase l, Q l', ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hQ l
  · rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ l), hPQ l]
    simp only [map_mul, map_prod]
    field_simp [hQ l]

theorem mLeFinrank_2 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (t : L) (ht : Transcendental k t) (n m : ℕ) (s : Fin m → L)
    (hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {t}) L)
    (hind : ∀ c : Fin m → k,
      (∑ i, c i • s i) * (t ^ n)⁻¹ ∈ integralClosure (Algebra.adjoin k {t}) L → c = 0) :
    m ≤ n * finrank k⟮t⟯ L := by
  classical
  set S := integralClosure (Algebra.adjoin k {t}) L with hS
  have ht0Impl : t ≠ 0 := ht.ne_zero
  have hinj : Function.Injective (aeval (R := k) t) := transcendental_iff_injective.mp ht
  letI : Algebra k[X] L := (aeval (R := k) t).toRingHom.toAlgebra
  have hsmImpl : ∀ (p : k[X]) (x : L), p • x = aeval t p * x := fun p x => Algebra.smul_def p x
  have : Module.IsTorsionFree k[X] L := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rw [hsmImpl] at h
    rcases mul_eq_zero.mp h with h | h
    · left
      exact hinj (by simpa using h)
    · right
      exact h
  have hA : ∀ p : k[X], aeval t p ∈ S := fun p =>
    (mem_integralClosure_iff _ _).2
      (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := L)
        (x := ⟨aeval t p, Polynomial.aeval_mem_adjoin_singleton k t⟩))
  set M : Submodule k[X] L := Submodule.span k[X] (Set.range s) with hM
  have submoduleFrame_2 : ∀ x ∈ M, x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hs i
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [hsmImpl]
      exact S.mul_mem (hA a) hx
  have : Module.Finite k[X] M := Module.Finite.span_of_finite _ (Set.finite_range s)
  have : Module.Free k[X] M := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis k[X] M with hb
  have : FiniteDimensional k⟮t⟯ L := finiteDimensionalInProof_10 hC t ht
  have hr : Fintype.card (Module.Free.ChooseBasisIndex k[X] M) ≤ finrank k⟮t⟯ L := by
    apply LinearIndependent.fintype_card_le_finrank (b := fun l => ((b l : M) : L))
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    obtain ⟨D, hD, hP⟩ := aevalDistinct_17 t g
    choose P hP using hP
    have h0 : ∑ l, P l • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, hsmImpl, hP, ZeroMemClass.coe_zero]
      have := congrArg (fun z => aeval t D * z) hg
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Algebra.smul_def]
      change (g l' : L) * aeval t D * (b l' : L) = aeval t D * ((g l' : L) * (b l' : L))
      ring
    have hPl := Fintype.linearIndependent_iff.mp b.linearIndependent P h0 l
    have := hP l
    rw [hPl, map_zero] at this
    exact Subtype.ext ((mul_eq_zero.mp this.symm).resolve_right hD)
  have hmem : ∀ i, s i ∈ M := fun i => Submodule.subset_span ⟨i, rfl⟩
  let v : Fin m → (Module.Free.ChooseBasisIndex k[X] M × Fin n → k) := fun i valuationEqMatrix =>
    (b.repr ⟨s i, hmem i⟩ valuationEqMatrix.1).coeff valuationEqMatrix.2
  have hvImpl : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      apply hind c
      set x : M := ∑ i, (C (c i)) • (⟨s i, hmem i⟩ : M) with hx
      have hxL : (x : L) = ∑ i, c i • s i := by
        simp only [hx, Submodule.coe_sum, Submodule.coe_smul, hsmImpl, aeval_C, Algebra.smul_def]
      have hcoImpl : ∀ l, ∀ j < n, (b.repr x l).coeff j = 0 := by
        intro l j hj
        have := congrFun hc (l, ⟨j, hj⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
        rw [← this, hx, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul, finsetSum_coeff, coeff_C_mul]
      have hRangeNotMem : ∀ l, X ^ n ∣ b.repr x l := fun l => X_pow_dvd_iff.2 (hcoImpl l)
      choose q hq using hRangeNotMem
      have hxy : x = (X ^ n : k[X]) • ∑ l, q l • b l := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hq l, mul_smul]
      rw [← hxL, hxy, Submodule.coe_smul, hsmImpl, map_pow, aeval_X, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n ht0Impl), one_mul]
      exact submoduleFrame_2 _ (Submodule.coe_mem _)
    intro i
    rw [hc0]
    rfl
  have hm := hvImpl.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hm
  calc m ≤ Fintype.card (Module.Free.ChooseBasisIndex k[X] M) * n := hm
    _ ≤ finrank k⟮t⟯ L * n := Nat.mul_le_mul_right n hr
    _ = n * finrank k⟮t⟯ L := Nat.mul_comm _ _

theorem isPrimeIffValuation_2 {L S : Type} [Field L] [CommRing S] [Algebra S L]
    (O : ValuationSubring L) (hO : ∀ s : S, algebraMap S L s ∈ O) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1 := by
  let φ : S →+* O := (algebraMap S L).codRestrict O hO
  refine ⟨Ideal.comap φ (IsLocalRing.maximalIdeal O), inferInstance, fun s => ?_⟩
  rw [Ideal.mem_comap]
  exact ValuationSubring.valuation_lt_one_iff O (φ s)

theorem mulIdentity_1019 {S : Type} [CommRing S] [IsDedekindDomain S] (Q : Ideal S)
    [hQ : Q.IsMaximal] (c d : S) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ z, z ∉ Q ∧ ∃ s, z * c = d * s ∨ (z * d = c * s ∧ s ∈ Q) := by
  have hc' : Ideal.span {c} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hc
  have hd' : Ideal.span {d} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hd
  obtain ⟨MatrixSuccCondition, hJcImpl, hc2Impl⟩ := Ideal.eq_prime_pow_mul_coprime hc' Q
  obtain ⟨JdImpl, hJdImpl, hd2Impl⟩ := Ideal.eq_prime_pow_mul_coprime hd' Q
  generalize Multiset.count Q _ = γ at hc2Impl
  generalize Multiset.count Q _ = δ at hd2Impl
  have normLeHouse : ∀ J : Ideal S, Q ⊔ J = ⊤ → ¬ J ≤ Q := fun J hJImpl hle =>
    hQ.ne_top (by rw [← hJImpl, sup_eq_left.mpr hle])
  rcases le_or_gt δ γ with h | h
  · obtain ⟨z, hzJ, hzQ⟩ := SetLike.not_le_iff_exists.mp (normLeHouse JdImpl hJdImpl)
    have hcmem : c ∈ Q ^ δ := by
      have : c ∈ Ideal.span {c} := Ideal.mem_span_singleton_self c
      rw [hc2Impl] at this
      have h1 : c ∈ Q ^ γ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have hzcImpl : z * c ∈ Ideal.span {d} := by
      rw [hd2Impl, mul_comm (Q ^ δ)]
      exact Ideal.mul_mem_mul hzJ hcmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hzcImpl
    exact ⟨z, hzQ, s, Or.inl (by rw [← hs]; ring)⟩
  · obtain ⟨z, hzJ, hzQ⟩ := SetLike.not_le_iff_exists.mp (normLeHouse MatrixSuccCondition hJcImpl)
    have hdmem : d ∈ Q ^ (γ + 1) := by
      have : d ∈ Ideal.span {d} := Ideal.mem_span_singleton_self d
      rw [hd2Impl] at this
      have h1 : d ∈ Q ^ δ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have distMvPolynomial : z * d ∈ Ideal.span {c} * Q := by
      have e : Ideal.span {c} * Q = MatrixSuccCondition * Q ^ (γ + 1) := by rw [hc2Impl]; ring
      rw [e]
      exact Ideal.mul_mem_mul hzJ hdmem
    obtain ⟨s, hSMemQ, hs⟩ := Ideal.mem_span_singleton_mul.mp distMvPolynomial
    exact ⟨z, hzQ, s, Or.inr ⟨hs.symm, hSMemQ⟩⟩

theorem oLeP {L S : Type} [Field L] [CommRing S] [IsDedekindDomain S]
    [Algebra S L] [IsFractionRing S L] (O P : ValuationSubring L) (Q : Ideal S) [Q.IsMaximal]
    (hO : ∀ s : S, algebraMap S L s ∈ O) (hP : ∀ s : S, algebraMap S L s ∈ P)
    (hValuationIff_3 : ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1)
    (hQP : ∀ s, s ∈ Q ↔ P.valuation (algebraMap S L s) < 1) : O ≤ P := by
  intro x hx
  by_contra hxP
  have hx0 : x ≠ 0 := fun h => hxP (h ▸ P.zero_mem)
  have hyP : P.valuation x⁻¹ < 1 := by
    have hle : P.valuation x⁻¹ ≤ 1 :=
      (P.valuation_le_one_iff _).mpr ((P.mem_or_inv_mem x).resolve_left hxP)
    refine lt_of_le_of_ne hle fun h => hxP ((P.valuation_le_one_iff x).mp ?_)
    rw [map_inv₀, inv_eq_one] at h
    exact h.le
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective S x⁻¹
  have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hAlgebraMapNeIsFractionRing : algebraMap S L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hCoeffEqPosOfNeZero : algebraMap S L c ≠ 0 := by
    intro h
    rw [h, zero_div] at hcd
    exact hx0 (inv_eq_zero.mp hcd.symm)
  have hc0 : c ≠ 0 := fun h => hCoeffEqPosOfNeZero (by rw [h, map_zero])
  obtain ⟨z, hzQ, s, hs⟩ := mulIdentity_1019 Q c d hc0 hd0Impl
  have hzO : O.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (hO z)) (not_lt.mp fun h => hzQ ((hValuationIff_3 z).mpr h))
  have hzPImpl : P.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((P.valuation_le_one_iff _).mpr (hP z)) (not_lt.mp fun h => hzQ ((hQP z).mpr h))
  have hLogEqBy_6 : algebraMap S L z ≠ 0 := fun h => by rw [h, map_zero] at hzO; exact zero_ne_one hzO
  rcases hs with hs | ⟨hs, hSMemQ⟩
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hs' : algebraMap S L s = algebraMap S L z * x⁻¹ := by
      rw [← hcd, mul_div_assoc', eq_div_iff hAlgebraMapNeIsFractionRing]
      linear_combination -hm
    have hsP : P.valuation (algebraMap S L s) < 1 := by
      rw [hs', map_mul, hzPImpl, one_mul]
      exact hyP
    have hSMemO := (hValuationIff_3 s).mp ((hQP s).mpr hsP)
    have hyO : O.valuation x⁻¹ < 1 := by
      have e : x⁻¹ = algebraMap S L s * (algebraMap S L z)⁻¹ := by
        rw [hs']
        field_simp
      rw [e, map_mul, map_inv₀, hzO, inv_one, mul_one]
      exact hSMemO
    have hxO : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
    have hlt : O.valuation x * O.valuation x⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hxO) hyO
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at hlt
    exact lt_irrefl _ hlt
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hx' : x = algebraMap S L s * (algebraMap S L z)⁻¹ := by
      have e : x = algebraMap S L d / algebraMap S L c := by rw [← inv_div, hcd, inv_inv]
      rw [e, ← div_eq_mul_inv, div_eq_div_iff hCoeffEqPosOfNeZero hLogEqBy_6]
      linear_combination hm
    have hDistIdentity_9 : P.valuation x < 1 := by
      rw [hx', map_mul, map_inv₀, hzPImpl, inv_one, mul_one]
      exact (hQP s).mp hSMemQ
    exact hxP ((P.valuation_le_one_iff x).mp hDistIdentity_9.le)

theorem powMembership_57 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : IooCarrierCondition P π)
    (n : ℕ) : ∃ u ∈ integralClosure (Algebra.adjoin k {π}) L, P.valuation u = 1 ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → π ∈ O →
        u * (π ^ n)⁻¹ ∈ O := by
  have coneInProof_46 := hP.1
  have hPMembership : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hD : ∀ f, f ∈ integralClosure (Algebra.adjoin k {π}) L → ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf O hk hOMembership => (integralClosureIff_2 π f).mpr hf O hk hOMembership
  have hValuationBound_3 : Transcendental k π := by
    intro halg
    have hmem : π⁻¹ ∈ integralClosure (Algebra.adjoin k {π}) L :=
      halg.inv.isIntegral.tower_top
    have h1 := (P.valuation_le_one_iff _).mpr (hD _ hmem P coneInProof_46 hPMembership)
    have h2 : P.valuation π * P.valuation π⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one] at h2
    exact lt_irrefl _ h2
  have : FiniteDimensional k⟮π⟯ L := finiteDimensionalInProof_10 hC π hValuationBound_3
  have : IsPrincipalIdealRing (Algebra.adjoin k {π}) := by
    have hinj : Function.Injective (Polynomial.aeval (R := k) π) :=
      transcendental_iff_injective.mp hValuationBound_3
    let e := (AlgEquiv.ofInjective (Polynomial.aeval (R := k) π) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k π).symm)
    exact IsPrincipalIdealRing.of_surjective (e : k[X] →+* Algebra.adjoin k {π}) e.surjective
  have : IsDedekindDomain (Algebra.adjoin k {π}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable k⟮π⟯ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k
    ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
    k ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1
    k ({π} : Set L) L
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {π}) L) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {π}) k⟮π⟯ L
  have : IsFractionRing (integralClosure (Algebra.adjoin k {π}) L) L :=
    integralClosure.isFractionRing_of_finite_extension k⟮π⟯ L
  have hSO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      ∀ s : integralClosure (Algebra.adjoin k {π}) L,
        algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s ∈ O :=
    fun O hk h s => hD s s.2 O hk h
  have hIsBlowupAlongIdealSheafIdentity : π ∈ integralClosure (Algebra.adjoin k {π}) L :=
    (integralClosureIff_2 π π).mp (fun O _ h => h)
  let π' : integralClosure (Algebra.adjoin k {π}) L := ⟨π, hIsBlowupAlongIdealSheafIdentity⟩
  obtain ⟨MvPolynomialIccCondition, hIntegralClosure_6, hQP⟩ := isPrimeIffValuation_2 P (hSO P coneInProof_46 hPMembership)
  have hIntegralClosure_3 : π' ∈ MvPolynomialIccCondition := (hQP π').mpr hπ.2.1
  have hSubtypeDistinct_5 : π' ≠ 0 := fun h => hπ.1 (congrArg Subtype.val h)
  have hIsMaximalIdentity_4 : MvPolynomialIccCondition.IsMaximal := hIntegralClosure_6.isMaximal (fun h => hSubtypeDistinct_5 (by
    rw [h] at hIntegralClosure_3
    exact (Submodule.mem_bot _).mp hIntegralClosure_3))
  have hI : Ideal.span {π' ^ n} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ hSubtypeDistinct_5
  obtain ⟨J, hJImpl, hIJ⟩ := Ideal.eq_prime_pow_mul_coprime hI MvPolynomialIccCondition
  generalize Multiset.count MvPolynomialIccCondition _ = a at hIJ
  have isCoprimeIdeal_4 : ¬ J ≤ MvPolynomialIccCondition := fun hle => hIsMaximalIdentity_4.ne_top (by rw [← hJImpl, sup_eq_left.mpr hle])
  obtain ⟨u, huJ, hCastRingHomEqMvPolynomial⟩ := SetLike.not_le_iff_exists.mp isCoprimeIdeal_4
  refine ⟨(u : L), u.2, ?_, ?_⟩
  · exact le_antisymm ((P.valuation_le_one_iff _).mpr (hSO P coneInProof_46 hPMembership u))
      (not_lt.mp fun h => hCastRingHomEqMvPolynomial ((hQP u).mpr h))
  · intro O epInProof_3 hSchemeEqO hOMembership
    obtain ⟨hPowBoundIdentity_3, hHOMembership, hValuationIff_3⟩ := isPrimeIffValuation_2 O (hSO O epInProof_3 hOMembership)
    have hNeInProof : ¬ MvPolynomialIccCondition ^ a ≤ hPowBoundIdentity_3 := by
      intro hle
      have h1 : MvPolynomialIccCondition ≤ hPowBoundIdentity_3 := hHOMembership.le_of_pow_le hle
      have h2 : hPowBoundIdentity_3 ≠ ⊤ := fun h => by
        have h1Impl := (hValuationIff_3 1).mp (h ▸ Submodule.mem_top)
        rw [map_one, map_one] at h1Impl
        exact lt_irrefl _ h1Impl
      have h3 : MvPolynomialIccCondition = hPowBoundIdentity_3 := hIsMaximalIdentity_4.eq_of_le h2 h1
      have hIntegralClosure : ∀ s, s ∈ MvPolynomialIccCondition ↔
          O.valuation (algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s) < 1 := by
        rw [h3]
        exact hValuationIff_3
      exact hSchemeEqO (le_antisymm
        (oLeP O P MvPolynomialIccCondition (hSO O epInProof_3 hOMembership) (hSO P coneInProof_46 hPMembership) hIntegralClosure hQP)
        (oLeP P O MvPolynomialIccCondition (hSO P coneInProof_46 hPMembership) (hSO O epInProof_3 hOMembership) hQP hIntegralClosure))
    obtain ⟨q, hqa, hqQ⟩ := SetLike.not_le_iff_exists.mp hNeInProof
    have huqImpl : u * q ∈ Ideal.span {π' ^ n} := by
      rw [hIJ, mul_comm]
      exact Ideal.mul_mem_mul huJ hqa
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp huqImpl
    have hq1Impl : O.valuation (q : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (hSO O epInProof_3 hOMembership q))
        (not_lt.mp fun h => hqQ ((hValuationIff_3 q).mpr h))
    have hq0Impl : (q : L) ≠ 0 := fun h => by rw [h, map_zero] at hq1Impl; exact zero_ne_one hq1Impl
    have hs' : (s : L) * π ^ n = (u : L) * (q : L) := by
      have h := congrArg Subtype.val hs
      simpa using h
    have heq : (u : L) * (π ^ n)⁻¹ = (s : L) * (q : L)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hπ.1) hq0Impl]
      linear_combination -hs'
    rw [heq]
    apply (O.valuation_le_one_iff _).mp
    rw [map_mul, map_inv₀, hq1Impl, inv_one, mul_one]
    exact (O.valuation_le_one_iff _).mpr (hSO O epInProof_3 hOMembership s)

theorem mulMemP_2 {L : Type} [Field L] {P : ValuationSubring L} {π : L}
    (hπ : IooCarrierCondition P π) {x : L} (hx : P.valuation x < 1) : x * π⁻¹ ∈ P := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨m, hm⟩ := hπ.2.2 x hx0
  rcases m with j | j
  · exfalso
    have h1 : P.valuation (π ^ j) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' hπ.2.1.le j
    have h2 : P.valuation (x * π ^ (Int.ofNat j)) < 1 := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hx
    rw [hm] at h2
    exact lt_irrefl _ h2
  · have hValueNeZero : π ≠ 0 := hπ.1
    have e : x * π⁻¹ = (x * π ^ Int.negSucc j) * π ^ j := by
      rw [zpow_negSucc]
      field_simp
      ring
    rw [e]
    refine P.mul_mem _ _ ?_ (P.pow_mem ?_ j)
    · exact (P.valuation_le_one_iff _).mp hm.le
    · exact (P.valuation_le_one_iff _).mp hπ.2.1.le

theorem oNePow {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} (hP : ∀ c : k, algebraMap k L c ∈ P) (π : L) (n : ℕ) (f : L) :
    f ∈ submoduleInProof_520 k P π n ↔ (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P →
      f ∈ O) ∧ f * π ^ n ∈ P := by
  constructor
  · intro hf
    refine ⟨fun O hO hSchemeEqO => ?_, ?_⟩
    · have := hf O hO
      rwa [ite_eq_right hSchemeEqO, mul_one] at this
    · have := hf P hP
      rwa [ite_eq_left rfl] at this
  · rintro ⟨h1, h2⟩ O hO
    by_cases hSchemeEqO : O = P
    · subst hSchemeEqO
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right hSchemeEqO, mul_one]
      exact h1 O hO hSchemeEqO

theorem submoduleBound_76 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (P : ValuationSubring L) (π : L) : submoduleInProof_520 k P π 0 ≤ k ∙ (1 : L) := by
  intro f hf
  obtain ⟨c, hc⟩ := algebraMapEqF_3 hC f (fun O hO => by
    have := hf O hO
    simpa using this)
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

theorem submoduleBound_86 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : IooCarrierCondition P π) (n : ℕ) :
    ∃ f₀ : L, submoduleInProof_520 k P π (n + 1) ≤ submoduleInProof_520 k P π n ⊔ k ∙ f₀ := by
  by_cases h : ∃ f₀ ∈ submoduleInProof_520 k P π (n + 1), f₀ ∉ submoduleInProof_520 k P π n
  swap
  · push Not at h
    exact ⟨0, fun g hg => Submodule.mem_sup_left (h g hg)⟩
  obtain ⟨f₀, hf₀, hf₀'⟩ := h
  refine ⟨f₀, fun g hg => ?_⟩
  have hValueNeZero : π ≠ 0 := hπ.1
  rw [oNePow hP.1] at hf₀ hf₀' hg
  have hn : f₀ * π ^ n ∉ P := fun h => hf₀' ⟨hf₀.1, h⟩
  set u := f₀ * π ^ (n + 1) with hu
  have hvu : P.valuation u = 1 := by
    rcases lt_or_eq_of_le ((P.valuation_le_one_iff _).mpr hf₀.2) with hlt | heq
    · exfalso
      apply hn
      have := mulMemP_2 hπ hlt
      convert this using 1
      rw [hu]
      field_simp
      ring
    · exact heq
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact zero_ne_one hvu
  have rEqZero : f₀ ≠ 0 := by
    intro h0
    apply hu0
    rw [hu, h0, zero_mul]
  have hy : g * π ^ (n + 1) * u⁻¹ ∈ P := by
    rw [← P.valuation_le_one_iff, map_mul, map_inv₀, hvu, inv_one, mul_one,
      P.valuation_le_one_iff]
    exact hg.2
  obtain ⟨c, hc⟩ := hP.2 _ hy
  have hmem : g - c • f₀ ∈ submoduleInProof_520 k P π n := by
    rw [oNePow hP.1]
    refine ⟨fun O hO hSchemeEqO => ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact O.sub_mem (hg.1 O hO hSchemeEqO) (O.mul_mem _ _ (hO c) (hf₀.1 O hO hSchemeEqO))
    · have e1 : (g - c • f₀) * π ^ (n + 1) =
          (g * π ^ (n + 1) * u⁻¹ - algebraMap k L c) * u := by
        rw [Algebra.smul_def]
        field_simp
        ring
      have hlt : P.valuation ((g - c • f₀) * π ^ (n + 1)) < 1 := by
        rw [e1, map_mul, hvu, mul_one]
        exact hc
      have := mulMemP_2 hπ hlt
      convert this using 1
      field_simp
      ring
  have : g = (g - c • f₀) + c • f₀ := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f₀))

theorem finrankLeFiniteDimensional {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : IooCarrierCondition P π) :
    finrank k (submoduleInProof_520 k P π 0) ≤ 1 ∧ ∀ n : ℕ, FiniteDimensional k (submoduleInProof_520 k P π n) ∧
      finrank k (submoduleInProof_520 k P π (n + 1)) ≤ finrank k (submoduleInProof_520 k P π n) + 1 := by
  have hfin : ∀ n : ℕ, FiniteDimensional k (submoduleInProof_520 k P π n) := by
    intro n
    induction n with
    | zero => exact Submodule.finiteDimensional_of_le (submoduleBound_76 hC P π)
    | succ n ih =>
      obtain ⟨f₀, hf₀⟩ := submoduleBound_86 P hP π hπ n
      have := Submodule.finiteDimensional_sup (submoduleInProof_520 k P π n) (k ∙ f₀)
      exact Submodule.finiteDimensional_of_le hf₀
  refine ⟨?_, fun n => ⟨hfin n, ?_⟩⟩
  · calc finrank k (submoduleInProof_520 k P π 0) ≤ finrank k (k ∙ (1 : L)) :=
          Submodule.finrank_mono (submoduleBound_76 hC P π)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := k) ({(1 : L)} : Set L)
          simpa using this
  · obtain ⟨f₀, hf₀⟩ := submoduleBound_86 P hP π hπ n
    have := hfin n
    have := Submodule.finiteDimensional_sup (submoduleInProof_520 k P π n) (k ∙ f₀)
    calc finrank k (submoduleInProof_520 k P π (n + 1)) ≤ finrank k ↥(submoduleInProof_520 k P π n ⊔ k ∙ f₀) :=
          Submodule.finrank_mono hf₀
      _ ≤ finrank k (submoduleInProof_520 k P π n) + finrank k (k ∙ f₀) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank k (submoduleInProof_520 k P π n) + 1 := by
          have := finrank_span_le_card (R := k) ({f₀} : Set L)
          simp at this
          omega

theorem pNotMem_3 {L : Type} [Field L] (P : ValuationSubring L) (π : L)
    (hπ : IooCarrierCondition P π) : π⁻¹ ∉ P := by
  intro h
  have h1 : P.valuation π⁻¹ ≤ 1 := (P.valuation_le_one_iff _).mpr h
  have h2 : P.valuation π * P.valuation π⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one]
  have h3 : P.valuation π * P.valuation π⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
  exact (ne_of_lt h3) h2

theorem rangeEqZero_22 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) (π : L) (hPMembership : π ∈ P)
    (hπi : π⁻¹ ∉ P) : ∀ (m : ℕ) (b : ℕ → k),
      (∑ i ∈ Finset.range m, algebraMap k L (b i) * π ^ i) * (π ^ m)⁻¹ ∈ P →
        ∀ i < m, b i = 0 := by
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    exact hπi (by simp)
  intro m
  induction m with
  | zero => intro b _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro b hb
    rw [Finset.sum_range_succ'] at hb
    have hY : ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ (i + 1) =
        π * ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hY] at hb
    set Y := ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i with hAlgebraMapEqAeval
    set X := (π * Y + algebraMap k L (b 0) * π ^ 0) * (π ^ (m + 1))⁻¹ with hAlgebraMapEqEval
    have hYBound : Y ∈ P :=
      P.sum_mem fun i _ => P.mul_mem _ _ (hk _) (P.pow_mem hPMembership i)
    have hXe : algebraMap k L (b 0) = π * (X * π ^ m - Y) := by
      rw [hAlgebraMapEqEval]
      field_simp
      ring
    have hb0Impl : b 0 = 0 := by
      by_contra h0
      apply hπi
      have hc : algebraMap k L (b 0) ≠ 0 := (map_ne_zero (algebraMap k L)).mpr h0
      have hZImpl : X * π ^ m - Y ≠ 0 := by
        intro hZImpl
        rw [hZImpl, mul_zero] at hXe
        exact hc hXe
      have e : π⁻¹ = algebraMap k L (b 0)⁻¹ * (X * π ^ m - Y) := by
        rw [map_inv₀, hXe, mul_inv, mul_assoc, inv_mul_cancel₀ hZImpl, mul_one]
      rw [e]
      exact P.mul_mem _ _ (hk _) (P.sub_mem (P.mul_mem _ _ hb (P.pow_mem hPMembership m)) hYBound)
    have hb' : Y * (π ^ m)⁻¹ ∈ P := by
      have e : Y * (π ^ m)⁻¹ = X := by
        rw [hAlgebraMapEqEval, hb0Impl, map_zero, zero_mul, add_zero, pow_succ]
        field_simp
      rw [e]
      exact hb
    intro i hi
    cases i with
    | zero => exact hb0Impl
    | succ i => exact ih (fun j => b (j + 1)) hb' i (by omega)

theorem powMemO_7 {k L : Type} [Field k] [Field L] [Algebra k L] (π : L) (m : ℕ) :
    ∃ V : Submodule k L, ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O :=
  ⟨{ carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O}
     add_mem' := by
       intro a b ha hb O hO
       simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
     zero_mem' := by
       intro O _
       simp
     smul_mem' := by
       intro c f hf O hO
       simp only [Algebra.smul_def, mul_assoc]
       exact O.mul_mem _ _ (hO c) (hf O hO) }, fun _ => Iff.rfl⟩

theorem finrankBound_117 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L)
    (hπ : IooCarrierCondition P π) (htrImpl : Transcendental k π) (n : ℕ) (V : Submodule k L)
    (hV : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ n) ∈ O)
    (hfin : FiniteDimensional k V) :
    finrank k V + n ≤ finrank k (submoduleInProof_520 k P π n) + n * finrank k⟮π⟯ L := by
  have := hfin
  have hPMembership : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := pNotMem_3 P π hπ
  have hToSubringIff : ∀ f : L, (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      f ∈ O) → f ∈ integralClosure (Algebra.adjoin k {π}) L :=
    fun f h => (integralClosureIff_2 π f).mp h
  have hIntegralClosureAdjoin : ∀ f ∈ integralClosure (Algebra.adjoin k {π}) L, ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf => (integralClosureIff_2 π f).mpr hf
  have hBoundaryEqCanonicalHeights : submoduleInProof_520 k P π n ≤ V := by
    intro f hf
    rw [hV]
    intro O hO
    have h1 : f * (if O = P then π ^ n else 1) ∈ O := hf O hO
    by_cases hSchemeEqO : O = P
    · rw [if_pos hSchemeEqO] at h1
      rwa [if_neg (hSchemeEqO ▸ hπi)]
    · rw [if_neg hSchemeEqO, mul_one] at h1
      split_ifs with h
      · rwa [mul_one]
      · exact O.mul_mem _ _ h1 (O.pow_mem ((O.mem_or_inv_mem π).resolve_right h) n)
  have : FiniteDimensional k (submoduleInProof_520 k P π n) := Submodule.finiteDimensional_of_le hBoundaryEqCanonicalHeights
  set W : Submodule k V := (submoduleInProof_520 k P π n).comap V.subtype with hWdef
  have h1 : finrank k (V ⧸ W) + finrank k W = finrank k V :=
    Submodule.finrank_quotient_add_finrank W
  have h2 : finrank k W = finrank k (submoduleInProof_520 k P π n) :=
    (Submodule.comapSubtypeEquivOfLe hBoundaryEqCanonicalHeights).finrank_eq
  set r := finrank k (V ⧸ W) with hr
  let mulSumProdUnivTwo := Module.finBasis k (V ⧸ W)
  choose v hvImpl using fun j => Submodule.Quotient.mk_surjective W (mulSumProdUnivTwo j)
  have hAlgebraicIndependentEqRestrict : ∀ a : Fin r → k, (∑ j, a j • (v j : L)) ∈ submoduleInProof_520 k P π n → a = 0 := by
    intro a ha
    have hmem : (∑ j, a j • v j) ∈ W := by
      rw [hWdef, Submodule.mem_comap]
      simpa using ha
    have h0 : W.mkQ (∑ j, a j • v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [map_sum] at h0
    simp only [map_smul, Submodule.mkQ_apply, hvImpl] at h0
    funext j
    exact Fintype.linearIndependent_iff.mp mulSumProdUnivTwo.linearIndependent a h0 j
  obtain ⟨u, hPMemS, hu1, hUMemO⟩ := powMembership_57 hC P hP π hπ n
  let s : Fin (r + n) → L := Fin.append (fun j : Fin r => π ^ n * (v j : L))
    (fun i : Fin n => π ^ (i : ℕ) * u)
  have hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {π}) L := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [s, Fin.append_left]
      apply hToSubringIff
      intro O hO hOMembership
      have := (hV _).mp (v j).2 O hO
      split_ifs at this with h
      · exact O.mul_mem _ _ (O.pow_mem hOMembership n) (by simpa using this)
      · rwa [mul_comm]
    | right i =>
      simp only [s, Fin.append_right]
      apply hToSubringIff
      intro O hO hOMembership
      exact O.mul_mem _ _ (O.pow_mem hOMembership _) (hIntegralClosureAdjoin u hPMemS O hO hOMembership)
  have hind : ∀ c : Fin (r + n) → k, (∑ i, c i • s i) * (π ^ n)⁻¹ ∈
      integralClosure (Algebra.adjoin k {π}) L → c = 0 := by
    intro c hc
    set w : L := ∑ j, c (Fin.castAdd n j) • (v j : L) with hw
    let bbImpl : ℕ → k := fun i => if h : i < n then c (Fin.natAdd r ⟨i, h⟩) else 0
    set B : L := ∑ i ∈ Finset.range n, algebraMap k L (bbImpl i) * π ^ i with hB
    have hsum : ∑ i, c i • s i = π ^ n * w + B * u := by
      rw [Fin.sum_univ_add]
      simp only [s, Fin.append_left, Fin.append_right]
      congr 1
      · rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      · rw [hB, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [bbImpl, i.isLt, dif_pos, Fin.eta, Algebra.smul_def]
        ring
    rw [hsum] at hc
    set T := (π ^ n * w + B * u) * (π ^ n)⁻¹ with hT
    have hTO := hIntegralClosureAdjoin T hc
    have hBSubsetO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → B ∈ O :=
      fun O hO hOMembership => O.sum_mem fun i _ => O.mul_mem _ _ (hO _) (O.pow_mem hOMembership i)
    have hwV : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (v j).2
    have hValuePos_33 : w ∈ submoduleInProof_520 k P π n := by
      intro O hO
      by_cases hSchemeEqO : O = P
      · rw [if_pos hSchemeEqO]
        have hOMembership : π ∈ O := hSchemeEqO ▸ hPMembership
        have e : w * π ^ n = T * π ^ n - B * u := by
          rw [hT]
          field_simp [hπ.1]
          ring
        rw [e]
        exact O.sub_mem (O.mul_mem _ _ (hTO O hO hOMembership) (O.pow_mem hOMembership n))
          (O.mul_mem _ _ (hBSubsetO O hO hOMembership) (hIntegralClosureAdjoin u hPMemS O hO hOMembership))
      · rw [if_neg hSchemeEqO, mul_one]
        by_cases h : π⁻¹ ∈ O
        · have := (hV w).mp hwV O hO
          rwa [if_pos h, mul_one] at this
        · have hOMembership : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
          have e : w = T - B * (u * (π ^ n)⁻¹) := by
            rw [hT]
            field_simp [hπ.1]
            ring
          rw [e]
          exact O.sub_mem (hTO O hO hOMembership) (O.mul_mem _ _ (hBSubsetO O hO hOMembership) (hUMemO O hO hSchemeEqO hOMembership))
    have ha : (fun j => c (Fin.castAdd n j)) = 0 := hAlgebraicIndependentEqRestrict _ hValuePos_33
    have hca : ∀ j, c (Fin.castAdd n j) = 0 := fun j => congrFun ha j
    have hw0 : w = 0 := by
      rw [hw]
      simp [hca]
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have hui : u⁻¹ ∈ P := by
      rw [← P.valuation_le_one_iff, map_inv₀, hu1, inv_one]
    have castInProof_95 : B * (π ^ n)⁻¹ ∈ P := by
      have e : B * (π ^ n)⁻¹ = T * u⁻¹ := by
        rw [hT, hw0, mul_zero, zero_add, mul_right_comm, mul_inv_cancel_right₀ hu0]
      rw [e]
      exact P.mul_mem _ _ (hTO P hP.1 hPMembership) hui
    have hbbImpl := rangeEqZero_22 P hP.1 π hPMembership hπi n bbImpl castInProof_95
    funext i
    induction i using Fin.addCases with
    | left j => exact hca j
    | right i =>
      have := hbbImpl i i.isLt
      simp only [bbImpl, dif_pos i.isLt, Fin.eta] at this
      exact this
  have hE := mLeFinrank_2 hC π htrImpl n (r + n) s hs hind
  generalize n * finrank k⟮π⟯ L = D at hE ⊢
  omega

theorem addLeFinrank_2 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : CastPosDefCondition) (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L)
    (hπ : IooCarrierCondition P π) (n : ℕ) : n + 1 ≤ finrank k (submoduleInProof_520 k P π n) + functionFieldGenus k L := by
  have hPMembership : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := pNotMem_3 P π hπ
  have htrImpl : Transcendental k π := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 π halg
    apply hπi
    rw [← hc, ← map_inv₀]
    exact hP.1 _
  have ringKrullDimInProof : Transcendental k π⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 _ halg
    exact hπi (hc ▸ hP.1 c)
  have hadj : k⟮π⁻¹⟯ = k⟮π⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k π)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k π⁻¹)
  have : FiniteDimensional k⟮π⟯ L := finiteDimensionalInProof_10 hC π htrImpl
  have hd : 0 < finrank k⟮π⟯ L := Module.finrank_pos
  obtain ⟨n₀, hn₀⟩ := hR k L hC π⁻¹ ringKrullDimInProof
  have key : ∀ m, n₀ ≤ m → m + 1 ≤ finrank k (submoduleInProof_520 k P π m) + functionFieldGenus k L := by
    intro m hm
    obtain ⟨V, hV⟩ := powMemO_7 (k := k) π m
    have hiff : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ m ∈ O) := by
      intro f
      rw [hV]
      refine forall_congr' fun O => forall_congr' fun _ => ?_
      by_cases h : π⁻¹ ∈ O
      · simp [h]
      · have hOMembership : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
        have e : f / π⁻¹ ^ m = f * π ^ m := by rw [inv_pow, div_inv_eq_mul]
        rw [if_neg h, e]
        constructor
        · exact fun hf => Or.inr ⟨h, hf⟩
        · rintro (hf | ⟨_, hf⟩)
          · exact O.mul_mem _ _ hf (O.pow_mem hOMembership m)
          · exact hf
    have isLtInProof_6 := hn₀ m hm V hiff
    rw [hadj] at isLtInProof_6
    have hmdImpl : m ≤ m * finrank k⟮π⟯ L := Nat.le_mul_of_pos_right m hd
    by_cases hfin : FiniteDimensional k V
    · have hc := finrankBound_117 hC P hP π hπ htrImpl m V hV hfin
      generalize m * finrank k⟮π⟯ L = D at isLtInProof_6 hc hmdImpl
      omega
    · rw [Module.finrank_of_not_finite hfin] at isLtInProof_6
      generalize m * finrank k⟮π⟯ L = D at isLtInProof_6 hmdImpl
      omega
  obtain ⟨_, hG⟩ := finrankLeFiniteDimensional hC P hP π hπ
  have hdownImpl : ∀ j, finrank k (submoduleInProof_520 k P π (n + j)) ≤ finrank k (submoduleInProof_520 k P π n) + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hG (n + j)).2
      show finrank k (submoduleInProof_520 k P π (n + j + 1)) ≤ finrank k (submoduleInProof_520 k P π n) + (j + 1)
      omega
  have h1 := key (n + n₀) (by omega)
  have h2 := hdownImpl n₀
  omega

theorem fMemO_3 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : IooCarrierCondition P π) (n : ℕ) (f : L)
    (hf : f ∈ submoduleInProof_520 k P π (n + 1)) (hf' : f ∉ submoduleInProof_520 k P π n) :
    P.valuation (f * π ^ (n + 1)) = 1 ∧ f ∉ P ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
    intro O hAlgebraMapIffValuation_2 hNeInProof
    have h := hf O hAlgebraMapIffValuation_2
    rwa [if_neg hNeInProof, mul_one] at h
  have hSumMemRange : f * π ^ n ∉ P := by
    intro h
    apply hf'
    intro O hAlgebraMapIffValuation_2
    by_cases hSchemeEqO : O = P
    · subst O
      rwa [if_pos rfl]
    · rw [if_neg hSchemeEqO, mul_one]
      exact hO O hAlgebraMapIffValuation_2 hSchemeEqO
  have hAddEqHsucc : f * π ^ (n + 1) ∈ P := by
    have h := hf P hP.1
    rwa [if_pos rfl] at h
  have hPMembership : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have hfP : f ∉ P := fun h => hSumMemRange (P.mul_mem _ _ h (P.pow_mem hPMembership n))
  have rEqZero : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  refine ⟨?_, hfP, hO⟩
  obtain ⟨N, hN⟩ := hπ.2.2 f rEqZero
  have hValueNonneg_24 : 0 < P.valuation π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hπ.1
  have hSubMemIdeal_2 : P.valuation π < 1 := hπ.2.1
  have hvImpl : P.valuation f * P.valuation π ^ N = 1 := by
    rw [← map_zpow₀, ← map_mul]
    exact hN
  have hvf : P.valuation f = P.valuation π ^ (-N) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left hvImpl
  have h1 : ¬ (P.valuation π ^ (-N + (n : ℤ)) ≤ 1) := by
    rw [zpow_add₀ hValueNonneg_24.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact hSumMemRange
  have h2 : P.valuation π ^ (-N + ((n + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_add₀ hValueNonneg_24.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact hAddEqHsucc
  rw [zpow_le_one_iff_right_of_lt_one₀ hValueNonneg_24 hSubMemIdeal_2] at h1 h2
  have hN1 : N = ((n + 1 : ℕ) : ℤ) := by push_cast at h2 ⊢; omega
  rw [map_mul, map_pow, hvf, ← zpow_natCast, ← zpow_add₀ hValueNonneg_24.ne', hN1, neg_add_cancel, zpow_zero]

theorem submoduleIffValuationSubring {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : IooCarrierCondition P π) (n : ℕ) (f : L)
    (hf : f ∈ submoduleInProof_520 k P π (n + 1)) (hf' : f ∉ submoduleInProof_520 k P π n) (m : ℕ) (g : L) :
    g ∈ submoduleInProof_520 k P π (m * (n + 1)) ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      g ∈ O ∨ (f ∉ O ∧ g / f ^ m ∈ O) := by
  obtain ⟨hu, hfP, hO⟩ := fMemO_3 P hP π hπ n f hf hf'
  have hPMembership : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have rEqZero : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  have key : g / f ^ m ∈ P ↔ g * π ^ (m * (n + 1)) ∈ P := by
    rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff]
    have e : g * π ^ (m * (n + 1)) = g / f ^ m * (f * π ^ (n + 1)) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) m, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ rEqZero)]
    rw [e, map_mul, map_pow, hu, one_pow, mul_one]
  constructor
  · intro hg O hAlgebraMapIffValuation_2
    by_cases hSchemeEqO : O = P
    · subst O
      have h := hg P hAlgebraMapIffValuation_2
      rw [if_pos rfl] at h
      exact Or.inr ⟨hfP, key.2 h⟩
    · have h := hg O hAlgebraMapIffValuation_2
      rw [if_neg hSchemeEqO, mul_one] at h
      exact Or.inl h
  · intro hg O hAlgebraMapIffValuation_2
    by_cases hSchemeEqO : O = P
    · subst O
      rw [if_pos rfl]
      rcases hg P hAlgebraMapIffValuation_2 with h | ⟨_, h⟩
      · exact P.mul_mem _ _ h (P.pow_mem hPMembership _)
      · exact key.1 h
    · rw [if_neg hSchemeEqO, mul_one]
      rcases hg O hAlgebraMapIffValuation_2 with h | ⟨h1, _⟩
      · exact h
      · exact absurd (hO O hAlgebraMapIffValuation_2 hSchemeEqO) h1

theorem finrankEqAdd_12 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : CastPosDefCondition) (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L)
    (hπ : IooCarrierCondition P π) (n : ℕ) (f : L) (hf : f ∈ submoduleInProof_520 k P π (n + 1)) (hf' : f ∉ submoduleInProof_520 k P π n) :
    finrank k⟮f⟯ L = n + 1 := by
  obtain ⟨hu, hfP, hO⟩ := fMemO_3 P hP π hπ n f hf hf'
  have hT : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 f halg
    exact hfP (hc ▸ hP.1 c)
  obtain ⟨m₀, hm₀⟩ := hR k L hC f hT
  obtain ⟨h0, hstepImpl⟩ := finrankLeFiniteDimensional hC P hP π hπ
  have hupImpl : ∀ N : ℕ, finrank k (submoduleInProof_520 k P π N) ≤ N + 1 := by
    intro N
    induction N with
    | zero => simpa using h0
    | succ N ih => have := (hstepImpl N).2; omega
  have isLtInProof_6 := hm₀ (max m₀ (functionFieldGenus k L + 1)) (le_max_left _ _)
    (submoduleInProof_520 k P π (max m₀ (functionFieldGenus k L + 1) * (n + 1)))
    (fun g => submoduleIffValuationSubring P hP π hπ n f hf hf' _ g)
  have hlowImpl := addLeFinrank_2 hR hC P hP π hπ (max m₀ (functionFieldGenus k L + 1) * (n + 1))
  have hNormIdentity := hupImpl (max m₀ (functionFieldGenus k L + 1) * (n + 1))
  have hmgImpl : functionFieldGenus k L + 1 ≤ max m₀ (functionFieldGenus k L + 1) := le_max_right _ _
  generalize max m₀ (functionFieldGenus k L + 1) = m at isLtInProof_6 hlowImpl hNormIdentity hmgImpl
  generalize finrank k⟮f⟯ L = d at isLtInProof_6 ⊢
  generalize functionFieldGenus k L = g at isLtInProof_6 hlowImpl hNormIdentity hmgImpl
  generalize finrank k (submoduleInProof_520 k P π (m * (n + 1))) = r at isLtInProof_6 hlowImpl hNormIdentity
  have hm : 0 < m := by omega
  have ha : m * (n + 1) ≤ m * d := by linarith
  have hb : m * d < m * (n + 1 + 1) := by nlinarith
  have hd1Impl : n + 1 ≤ d := Nat.le_of_mul_le_mul_left ha hm
  have hd2Impl : d < n + 1 + 1 := Nat.lt_of_mul_lt_mul_left hb
  omega

theorem submoduleIffValuationSubring_2 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {n : ℕ} {f : L} :
    f ∈ submoduleInProof_520 k P π n ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      f * (if O = P then π ^ n else 1) ∈ O := Iff.rfl

theorem submoduleMembership_174 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} : (1 : L) ∈ submoduleInProof_520 k P π 0 := by
  rw [submoduleIffValuationSubring_2]
  intro O _
  split_ifs <;> simp [O.one_mem]

theorem mulMemSubmodule_48 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {m n : ℕ} {f g : L} (hf : f ∈ submoduleInProof_520 k P π m)
    (hg : g ∈ submoduleInProof_520 k P π n) : f * g ∈ submoduleInProof_520 k P π (m + n) := by
  rw [submoduleIffValuationSubring_2] at hf hg ⊢
  intro O hO
  have h1 := O.mul_mem _ _ (hf O hO) (hg O hO)
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    convert h1 using 1
    ring
  · simp only [h, ite_false, mul_one] at h1 ⊢
    exact h1

theorem fMemSubmodule_17 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : π ∈ P) {m n : ℕ} (hmn : m ≤ n) {f : L}
    (hf : f ∈ submoduleInProof_520 k P π m) : f ∈ submoduleInProof_520 k P π n := by
  rw [submoduleIffValuationSubring_2] at hf ⊢
  intro O hO
  have h1 := hf O hO
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    have h2 := mul_mem h1 (pow_mem hπ (n - m))
    convert h2 using 1
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  · simpa only [h, ite_false] using h1

theorem algebraMapEqOne_30 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : IooCarrierCondition P π) {m : ℕ} {f : L}
    (hf : f ∈ submoduleInProof_520 k P π (m + 1)) (hf' : f ∉ submoduleInProof_520 k P π m) :
    (∀ c : k, algebraMap k L c ∈ P) ∧ P.valuation (f * π ^ (m + 1)) = 1 := by
  obtain ⟨hValueNeZero, primrecSuccPolynomial, hU⟩ := hπ
  rw [submoduleIffValuationSubring_2] at hf hf'
  push Not at hf'
  obtain ⟨O, hO, hFMemO⟩ := hf'
  have hSchemeEqO : O = P := by
    by_contra h
    have h1 := hf O hO
    simp only [h, ite_false] at h1 hFMemO
    exact hFMemO h1
  subst hSchemeEqO
  refine ⟨hO, ?_⟩
  have hIntegralClosure_2 := hf O hO
  simp only [ite_true] at hIntegralClosure_2 hFMemO
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hFMemO
  obtain ⟨e, he⟩ := hU f rEqZero
  rcases lt_or_ge e ((m : ℤ) + 1) with hlt | hgeImpl
  · exfalso
    apply hFMemO
    rw [← O.valuation_le_one_iff]
    have h1 : f * π ^ m = f * π ^ e * π ^ ((m : ℤ) - e).toNat := by
      rw [mul_assoc, ← zpow_natCast π ((m : ℤ) - e).toNat, ← zpow_add₀ hValueNeZero,
        ← zpow_natCast π m]
      congr 2
      omega
    rw [h1, Valuation.map_mul, he, one_mul, map_pow]
    exact pow_le_one' primrecSuccPolynomial.le _
  · rcases eq_or_lt_of_le hgeImpl with heq | hgt
    · have h1 : π ^ e = π ^ (m + 1) := by
        rw [← heq, ← zpow_natCast]
        push_cast
        rfl
      rw [h1] at he
      exact he
    · exfalso
      have h1 : f * π ^ e = f * π ^ (m + 1) * π ^ (e - ((m : ℤ) + 1)).toNat := by
        rw [mul_assoc, ← zpow_natCast π (e - ((m : ℤ) + 1)).toNat, ← zpow_natCast π (m + 1),
          ← zpow_add₀ hValueNeZero]
        congr 2
        omega
      rw [h1, Valuation.map_mul] at he
      have h2 : O.valuation (f * π ^ (m + 1)) ≤ 1 := (O.valuation_le_one_iff _).2 hIntegralClosure_2
      have h3 : O.valuation (π ^ (e - ((m : ℤ) + 1)).toNat) < 1 := by
        rw [map_pow]
        exact pow_lt_one' primrecSuccPolynomial (by omega)
      have h4 := mul_lt_one_of_lt_of_le h3 h2
      rw [mul_comm, he] at h4
      exact lt_irrefl _ h4

theorem aEqZero_45 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hk : ∀ c : k, algebraMap k L c ∈ P)
    (primrecSuccPolynomial : P.valuation π < 1) {a : k} {t r : L} (ht : P.valuation t = 1) (hr : r ∈ P)
    (h : algebraMap k L a * t + π * r = 0) : a = 0 := by
  by_contra ha
  have hA : P.valuation (algebraMap k L a) = 1 := by
    have hu : IsUnit (⟨algebraMap k L a, hk a⟩ : P) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L a⁻¹, hk a⁻¹⟩, ?_⟩
      ext
      simp [ha]
    exact (P.valuation_eq_one_iff _).1 hu
  have h1 : P.valuation (algebraMap k L a * t) = 1 := by
    rw [Valuation.map_mul, hA, ht, one_mul]
  have h2 : P.valuation (π * r) < 1 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 hr)) primrecSuccPolynomial
  have h3 := Valuation.map_add_eq_of_lt_left _ (h2.trans_eq h1.symm)
  rw [h, map_zero, h1] at h3
  exact zero_ne_one h3

theorem a0NeAlgebraMap {k L : Type} [Field k] [Field L] [Algebra k L] {P : ValuationSubring L}
    (hP : P ∈ pointsImpl k L) {π : L} (hπ : IooCarrierCondition P π) (finiteDimensionalSubmodule_6 : FiniteDimensional k (submoduleInProof_520 k P π 6))
    (h6Impl : finrank k (submoduleInProof_520 k P π 6) ≤ 6) (x y : L) (hx : x ∈ submoduleInProof_520 k P π 2) (hx' : x ∉ submoduleInProof_520 k P π 1)
    (hy : y ∈ submoduleInProof_520 k P π 3) (hy' : y ∉ submoduleInProof_520 k P π 2) :
    ∃ a0 a1 a2 a3 a4Impl ackBound_3 : k, a0 ≠ 0 ∧
      y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
        algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L a4Impl * x +
          algebraMap k L ackBound_3 := by
  obtain ⟨hk, hu⟩ := algebraMapEqOne_30 hπ (m := 1) hx hx'
  obtain ⟨-, hw⟩ := algebraMapEqOne_30 hπ (m := 2) hy hy'
  replace hu : P.valuation (x * π ^ 2) = 1 := hu
  replace hw : P.valuation (y * π ^ 3) = 1 := hw
  obtain ⟨hValueNeZero, primrecSuccPolynomial, -⟩ := hπ
  have hPMembership : π ∈ P := (P.valuation_le_one_iff _).1 primrecSuccPolynomial.le
  have modelInProof_3 : ∀ {n : ℕ} {f : L}, n ≤ 6 → f ∈ submoduleInProof_520 k P π n → f ∈ submoduleInProof_520 k P π 6 :=
    fun h hf => fMemSubmodule_17 hPMembership h hf
  let e : Fin 7 → submoduleInProof_520 k P π 6 := ![⟨1, modelInProof_3 (by norm_num) submoduleMembership_174⟩,
    ⟨x, modelInProof_3 (by norm_num) hx⟩, ⟨y, modelInProof_3 (by norm_num) hy⟩,
    ⟨x * x, modelInProof_3 (by norm_num) (mulMemSubmodule_48 hx hx)⟩,
    ⟨x * y, modelInProof_3 (by norm_num) (mulMemSubmodule_48 hx hy)⟩,
    ⟨x * x * x, modelInProof_3 (by norm_num) (mulMemSubmodule_48 (mulMemSubmodule_48 hx hx) hx)⟩,
    ⟨y * y, modelInProof_3 (by norm_num) (mulMemSubmodule_48 hy hy)⟩]
  have hnot : ¬ LinearIndependent k e := fun hli => by
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hGLeSize := congrArg Subtype.val hg
  simp only [Fin.sum_univ_seven, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, e,
    Matrix.cons_val, Algebra.smul_def] at hGLeSize
  set A := algebraMap k L with hAEqAdd
  have R : A (g 0) + A (g 1) * x + A (g 2) * y + A (g 3) * (x * x) + A (g 4) * (x * y) +
      A (g 5) * (x * x * x) + A (g 6) * (y * y) = 0 := by
    linear_combination hGLeSize
  have huP : x * π ^ 2 ∈ P := (P.valuation_le_one_iff _).1 hu.le
  have hwP : y * π ^ 3 ∈ P := (P.valuation_le_one_iff _).1 hw.le
  set zMod_4 := A (g 1) * (x * π ^ 2) + π * (π * A (g 0)) with hr4
  set addBound := A (g 2) * (y * π ^ 3) + π * zMod_4 with hr3Impl
  set r2 := A (g 3) * (x * π ^ 2) ^ 2 + π * addBound with hr2Impl
  set r1 := A (g 4) * ((x * π ^ 2) * (y * π ^ 3)) + π * r2 with hr1
  have modelInProof : zMod_4 ∈ P := add_mem (mul_mem (hk _) huP) (mul_mem hPMembership (mul_mem hPMembership (hk _)))
  have maxLeMaxRightMap : addBound ∈ P := add_mem (mul_mem (hk _) hwP) (mul_mem hPMembership modelInProof)
  have prodEqMul : r2 ∈ P := add_mem (mul_mem (hk _) (pow_mem huP 2)) (mul_mem hPMembership maxLeMaxRightMap)
  have m1 : r1 ∈ P := add_mem (mul_mem (hk _) (mul_mem huP hwP)) (mul_mem hPMembership prodEqMul)
  have E : A (g 5) * (x * π ^ 2) ^ 3 + A (g 6) * (y * π ^ 3) ^ 2 + π * r1 = 0 := by
    rw [hr1, hr2Impl, hr3Impl, hr4]
    linear_combination π ^ 6 * R
  have hu3 : P.valuation ((x * π ^ 2) ^ 3) = 1 := by rw [map_pow, hu, one_pow]
  have hw2Impl : P.valuation ((y * π ^ 3) ^ 2) = 1 := by rw [map_pow, hw, one_pow]
  have hu2 : P.valuation ((x * π ^ 2) ^ 2) = 1 := by rw [map_pow, hu, one_pow]
  have huw : P.valuation ((x * π ^ 2) * (y * π ^ 3)) = 1 := by
    rw [Valuation.map_mul, hu, hw, one_mul]
  have hcancelImpl : ∀ s : L, π * s = 0 → s = 0 := fun s hs =>
    (mul_eq_zero.1 hs).resolve_left hValueNeZero
  have hPowEqLeTrans_6 : g 5 ≠ 0 ∧ g 6 ≠ 0 := by
    by_contra hcon
    have both : g 5 = 0 ∧ g 6 = 0 := by
      rcases not_and_or.1 hcon with h5 | hMulLeOne_2
      · have h5' : g 5 = 0 := not_not.1 h5
        refine ⟨h5', aEqZero_45 hk primrecSuccPolynomial hw2Impl m1 ?_⟩
        rw [h5', map_zero] at E
        linear_combination E
      · have hNotNotIdentity : g 6 = 0 := not_not.1 hMulLeOne_2
        refine ⟨aEqZero_45 hk primrecSuccPolynomial hu3 m1 ?_, hNotNotIdentity⟩
        rw [hNotNotIdentity, map_zero] at E
        linear_combination E
    rw [both.1, both.2, map_zero] at E
    have e1 : r1 = 0 := hcancelImpl _ (by linear_combination E)
    have ofNatCond : g 4 = 0 := aEqZero_45 hk primrecSuccPolynomial huw prodEqMul (by rw [← hr1]; exact e1)
    have e2 : r2 = 0 := hcancelImpl _ (by rw [hr1, ofNatCond, map_zero] at e1; linear_combination e1)
    have c3Impl : g 3 = 0 := aEqZero_45 hk primrecSuccPolynomial hu2 maxLeMaxRightMap (by rw [← hr2Impl]; exact e2)
    have e3Impl : addBound = 0 := hcancelImpl _ (by rw [hr2Impl, c3Impl, map_zero] at e2; linear_combination e2)
    have c2 : g 2 = 0 := aEqZero_45 hk primrecSuccPolynomial hw modelInProof (by rw [← hr3Impl]; exact e3Impl)
    have e4 : zMod_4 = 0 := hcancelImpl _ (by rw [hr3Impl, c2, map_zero] at e3Impl; linear_combination e3Impl)
    have c1 : g 1 = 0 := aEqZero_45 hk primrecSuccPolynomial hu (mul_mem hPMembership (hk _))
      (by rw [← hr4]; exact e4)
    have e5 : A (g 0) = 0 := by
      rw [hr4, c1, map_zero] at e4
      exact hcancelImpl _ (hcancelImpl _ (by linear_combination e4))
    have c0 : g 0 = 0 := (map_eq_zero_iff A (algebraMap k L).injective).1 e5
    have hallImpl : ∀ j : Fin 7, g j = 0 := by
      intro j
      fin_cases j
      · exact c0
      · exact c1
      · exact c2
      · exact c3Impl
      · exact ofNatCond
      · exact both.1
      · exact both.2
    exact hi (hallImpl i)
  obtain ⟨h5, valuationIdentity_253⟩ := hPowEqLeTrans_6
  have hd : A (g 6) * (A (g 6))⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero A).2 valuationIdentity_253)
  refine ⟨-(g 5) / g 6, g 4 / g 6, -(g 3) / g 6, g 2 / g 6, -(g 1) / g 6, -(g 0) / g 6,
    div_ne_zero (neg_ne_zero.2 h5) valuationIdentity_253, ?_⟩
  simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
  linear_combination (A (g 6))⁻¹ * R - y ^ 2 * hd

theorem transcendentalInProof_36 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (z : L) (hz : finrank k⟮z⟯ L ≠ 0) : Transcendental k z := by
  intro halg
  obtain ⟨⟨t, ht, _⟩, hconst⟩ := hC
  obtain ⟨c, hc⟩ := hconst z halg
  have hbot : k⟮z⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, ← hc]
    exact IntermediateField.algebraMap_mem _ c
  rw [hbot, IntermediateField.finrank_bot'] at hz
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)

theorem topIdentity_71 {k L : Type} [Field k] [Field L] [Algebra k L] (x y : L)
    (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3) : k⟮x, y⟯ = ⊤ := by
  have h2 : finrank k⟮x, y⟯ L ∣ 2 := hx ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_left k x y))
  have h3 : finrank k⟮x, y⟯ L ∣ 3 := hy ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_right k x y))
  have h1 : finrank k⟮x, y⟯ L = 1 := by
    have := Nat.dvd_gcd h2 h3
    simpa using this
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1

theorem topIdentityTranscendental {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (x y : L) (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3)
    (a0 a1 a2 a3 a4Impl ackBound_3 : k) (ha0 : a0 ≠ 0)
    (hrel : y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
      algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L a4Impl * x +
        algebraMap k L ackBound_3) :
    SquarefreeNatDegreeCondition k L := by
  have htop := topIdentity_71 x y hx hy
  have hxTImpl := transcendentalInProof_36 hC x (by omega)
  obtain ⟨c1, rfl⟩ : ∃ c : k, a1 = 2 * c := ⟨a1 / 2, by field_simp⟩
  obtain ⟨c3Impl, rfl⟩ : ∃ c : k, a3 = 2 * c := ⟨a3 / 2, by field_simp⟩
  set η : L := y + algebraMap k L c1 * x + algebraMap k L c3Impl with hη
  set f : k[X] := C a0 * X ^ 3 + C (a2 + c1 ^ 2) * X ^ 2 + C (a4Impl + 2 * c1 * c3Impl) * X +
    C (ackBound_3 + c3Impl ^ 2) with hf
  have hfx : η ^ 2 = aeval x f := by
    simp only [hη, hf, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at hrel ⊢
    linear_combination hrel
  have hfdegImpl : f.natDegree = 3 := Polynomial.natDegree_cubic ha0
  have rEqZero : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  by_cases hsq : Squarefree f
  · refine Or.inr ⟨f, x, η, hsq, hfdegImpl, hxTImpl, ?_, hfx, hx⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    have hxm : x ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_left k x η
    have hMulLeOne_4 : η ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_right k x η
    intro w hw
    rcases hw with rfl | hw
    · exact hxm
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L c3Impl := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem hMulLeOne_4 (mul_mem (IntermediateField.algebraMap_mem _ _) hxm))
        (IntermediateField.algebraMap_mem _ _)
  · left
    simp only [Squarefree, not_forall] at hsq
    obtain ⟨q, ⟨r, hr⟩, hLogBound_46⟩ := hsq
    have hq0Impl : q ≠ 0 := by rintro rfl; simp at hr; exact rEqZero hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact rEqZero hr
    have hdegImpl : f.natDegree = q.natDegree + q.natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (mul_ne_zero hq0Impl hq0Impl) hr0,
        Polynomial.natDegree_mul hq0Impl hq0Impl]
    have hq1Impl : q.natDegree ≠ 0 := by
      intro h0
      apply hLogBound_46
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply hq0Impl
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have hr1 : r.natDegree = 1 := by omega
    have hPolynomialIdentity_62 := Polynomial.eq_X_add_C_of_natDegree_le_one hr1.le
    have he : r.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hr0
      rwa [Polynomial.leadingCoeff, hr1] at this
    have evalDerivative_2 : aeval x q ≠ 0 := fun h => hxTImpl ⟨q, hq0Impl, h⟩
    set u : L := η / aeval x q with hu
    have hu2 : u ^ 2 = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
      have h1 : η ^ 2 = aeval x q ^ 2 * aeval x r := by
        rw [hfx, hr, map_mul, map_mul]; ring
      have h2 : aeval x r = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
        conv_lhs => rw [hPolynomialIdentity_62]
        simp
      rw [hu, div_pow, h1, ← h2]
      field_simp
    have hxu : x ∈ k⟮u⟯ := by
      have : x = algebraMap k L (r.coeff 1)⁻¹ * (u ^ 2 - algebraMap k L (r.coeff 0)) := by
        have heImpl : algebraMap k L (r.coeff 1) ≠ 0 := (_root_.map_ne_zero _).mpr he
        rw [hu2, add_sub_cancel_right, map_inv₀, ← mul_assoc, inv_mul_cancel₀ heImpl, one_mul]
      rw [this]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self k u) 2)
          (IntermediateField.algebraMap_mem _ _))
    have hAevalEqBy_18 : aeval x q ∈ k⟮u⟯ := by
      exact Algebra.adjoin_le (S := (k⟮u⟯).toSubalgebra) (Set.singleton_subset_iff.mpr hxu)
        (Polynomial.aeval_mem_adjoin_singleton k x)
    have hByIdentity_6 : η ∈ k⟮u⟯ := by
      have : η = u * aeval x q := by rw [hu]; field_simp
      rw [this]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self k u) hAevalEqBy_18
    refine ⟨u, ?_⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · exact hxu
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L c3Impl := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem hByIdentity_6 (mul_mem (IntermediateField.algebraMap_mem _ _) hxu))
        (IntermediateField.algebraMap_mem _ _)

end arithmeticHstep

theorem arithmeticHstep : TaylorExpansionCondition_3 := by
  intro hR _ k L _ _ _ _ hC hg hpts
  obtain ⟨P, hP⟩ := hpts
  obtain ⟨π, hπ⟩ := Arithmetic.PadicValuationGraphs.arithmeticHstep.existsAlgebraMapValuation hC P hP
  obtain ⟨h0, hstepImpl⟩ := Arithmetic.PadicValuationGraphs.arithmeticHstep.finrankLeFiniteDimensional hC P hP π hπ
  have hlowImpl := Arithmetic.PadicValuationGraphs.arithmeticHstep.addLeFinrank_2 hR hC P hP π hπ
  have hdegImpl := Arithmetic.PadicValuationGraphs.arithmeticHstep.finrankEqAdd_12 hR hC P hP π hπ
  by_cases h1 : ∃ f ∈ Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 1, f ∉ Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 0
  · obtain ⟨f, hf, hf'⟩ := h1
    exact Or.inl ⟨f, IntermediateField.finrank_eq_one_iff_eq_top.mp (hdegImpl 0 f hf hf')⟩
  · push Not at h1
    have fin := fun n => (hstepImpl n).1
    have f1 : finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 1) ≤ 1 :=
      (Submodule.finrank_mono (fun f hf => h1 f hf)).trans h0
    have f2 : finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 2) ≤ finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 1) + 1 := (hstepImpl 1).2
    have f3Impl : finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 3) ≤ finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 2) + 1 := (hstepImpl 2).2
    have f4 : finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 4) ≤ finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 3) + 1 := (hstepImpl 3).2
    have f5 : finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 5) ≤ finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 4) + 1 := (hstepImpl 4).2
    have pairIdentity_2 : finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 6) ≤ finrank k (Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 5) + 1 := (hstepImpl 5).2
    have l2Impl := hlowImpl 2
    have expLeNorm := hlowImpl 3
    obtain ⟨x, hx2, hx1⟩ : ∃ x ∈ Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 2, x ∉ Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 1 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 1) (fun f hf => h f hf)
      omega
    obtain ⟨y, hy3Impl, hy2⟩ : ∃ y ∈ Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 3, y ∉ Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 2 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := Arithmetic.PadicValuationGraphs.arithmeticHstep.submoduleInProof_520 k P π 2) (fun f hf => h f hf)
      omega
    obtain ⟨a0, a1, a2, a3, a4Impl, ackBound_3, ha0, hrel⟩ :=
      Arithmetic.PadicValuationGraphs.arithmeticHstep.a0NeAlgebraMap hP hπ (fin 6) (by omega) x y hx2 hx1 hy3Impl hy2
    exact Arithmetic.PadicValuationGraphs.arithmeticHstep.topIdentityTranscendental hC x y (hdegImpl 1 x hx2 hx1) (hdegImpl 2 y hy3Impl hy2)
      a0 a1 a2 a3 a4Impl ackBound_3 ha0 hrel

end Arithmetic.PadicValuationGraphs
