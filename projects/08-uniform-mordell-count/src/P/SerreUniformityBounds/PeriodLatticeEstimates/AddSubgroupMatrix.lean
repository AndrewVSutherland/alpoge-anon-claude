import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

namespace Corollaries.EllipticTranscendence

open AbcStatement Real Module Matrix
open scoped Classical

namespace CorollariesCondition_220

variable {p : ℕ}

lemma zModMemA {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A) :
    (∀ a ∈ A, ∀ b ∈ A, ∀ s t : ZMod p, s • a + t • b ∈ A) ∧ ∀ s : ZMod p, s • (1 : Matrix _ _ _) ∈ A := by
  rcases hA with ⟨ν, -, rfl⟩ | ⟨J, -, rfl⟩
  · refine ⟨fun a ⟨x, hx⟩ b ⟨y, hy⟩ s t => ⟨s * x + t * y, ?_⟩, fun s => ⟨s, ?_⟩⟩
    · rw [vecMul_add, vecMul_smul, vecMul_smul, hx, hy, smul_smul, smul_smul, add_smul]
    · rw [vecMul_smul, vecMul_one]
  · refine ⟨fun a ⟨x, y, hx⟩ b ⟨x', y', hy⟩ s t => ⟨s * x + t * x', s * y + t * y', ?_⟩,
      fun s => ⟨s, 0, by simp⟩⟩
    rw [hx, hy]
    module

def addSubgroupMatrix_3 {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)) where
  carrier := A
  add_mem' ha hb := by simpa using (zModMemA hA).1 _ ha _ hb 1 1
  zero_mem' := by simpa using (zModMemA hA).2 0
  neg_mem' ha := by simpa using (zModMemA hA).1 _ ha _ ha (-1) 0

lemma iffIff_30 {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A)
    (a : Matrix (Fin 2) (Fin 2) (ZMod p)) : a ∈ addSubgroupMatrix_3 hA ↔ a ∈ A := Iff.rfl

lemma overNotMemW [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A) :
    ∃ a, a ∉ A := by
  rcases hA with ⟨ν, hν, rfl⟩ | ⟨J, ⟨htrImpl, hdetImpl⟩, rfl⟩
  · by_cases h0 : ν 0 = 0
    · have h1 : ν 1 ≠ 0 := fun h1 => hν (by ext i; fin_cases i <;> simp [h0, h1])
      refine ⟨!![0, 0; 1, 0], fun ⟨t, ht⟩ => h1 ?_⟩
      have := congr_fun ht 0
      simp [vecMul, dotProduct, Fin.sum_univ_two, h0] at this
      exact this
    · refine ⟨!![0, 1; 0, 0], fun ⟨t, ht⟩ => h0 ?_⟩
      have e0 := congr_fun ht 0
      have e1 := congr_fun ht 1
      simp [vecMul, dotProduct, Fin.sum_univ_two] at e0 e1
      rcases e0 with rfl | h
      · simpa using e1
      · exact h
  · refine ⟨!![1, 0; 0, 0], fun ⟨s, t, hst⟩ => ?_⟩
    have mulIdentity_22 := congr_fun (congr_fun hst 0) 0
    have hPermIdentity := congr_fun (congr_fun hst 0) 1
    have subNeZero := congr_fun (congr_fun hst 1) 0
    have e11 := congr_fun (congr_fun hst 1) 1
    simp at mulIdentity_22 hPermIdentity subNeZero e11
    rw [trace_fin_two] at htrImpl
    by_cases ht : t = 0
    · subst ht
      simp at mulIdentity_22 e11
      exact one_ne_zero (mulIdentity_22.trans e11.symm)
    · have h01Impl : J 0 1 = 0 := by simpa [ht] using hPermIdentity
      have h10Impl : J 1 0 = 0 := by simpa [ht] using subNeZero
      apply hdetImpl (J 0 0)
      rw [det_fin_two, h01Impl, h10Impl]
      linear_combination J 0 0 * htrImpl

lemma cardEqPow_18 [Fact p.Prime] : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (Fin 2 → Fin 2 → ZMod p) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
  ring

lemma cardBound_57 [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A) :
    p ≤ A.ncard ∧ A.ncard ≤ p ^ 3 := by
  have hp := (Fact.out : p.Prime)
  constructor
  · have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p))) (t := A)
      (fun s => s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) (fun s _ => (zModMemA hA).2 s)
      (fun s _ s' _ h => by simpa using congr_fun (congr_fun h 0) 0)
    simpa [Set.ncard_univ, Nat.card_zmod] using this
  · have hdvd := (addSubgroupMatrix_3 hA).card_addSubgroup_dvd_card
    have hcard : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      rw [Nat.card_eq_fintype_card, cardEqPow_18]
    have hA' : Nat.card (addSubgroupMatrix_3 hA) = A.ncard := Nat.card_coe_set_eq A
    rw [hcard, hA', Nat.dvd_prime_pow hp] at hdvd
    obtain ⟨k, hk, hk'⟩ := hdvd
    rw [hk']
    refine Nat.pow_le_pow_right hp.pos ?_
    by_contra h4
    obtain ⟨a, ha⟩ := overNotMemW hA
    have htop : addSubgroupMatrix_3 hA = ⊤ := by
      rw [← AddSubgroup.card_eq_iff_eq_top, hA', hk', hcard]
      congr 1
      omega
    exact ha ((iffIff_30 hA a).1 (htop ▸ AddSubgroup.mem_top a))

lemma ncardBound_16 [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A)
    (μ : Fin 2 → ZMod p) (hμ : μ ≠ 0) :
    (A ⊆ matrixZMod_6 μ ∧ p ≤ {v | ∃ a ∈ A, v = μ ᵥ* a}.ncard) ∨ p ^ 2 ≤ {v | ∃ a ∈ A, v = μ ᵥ* a}.ncard := by
  have hclosed := zModMemA hA
  by_cases h : A ⊆ matrixZMod_6 μ
  · refine Or.inl ⟨h, ?_⟩
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p)))
      (t := {v | ∃ a ∈ A, v = μ ᵥ* a}) (fun s => s • μ)
      (fun s _ => ⟨s • 1, hclosed.2 s, by rw [vecMul_smul, vecMul_one]⟩)
      (fun s _ s' _ hs => smul_left_injective (ZMod p) hμ hs)
    simpa [Set.ncard_univ, Nat.card_zmod] using this
  · refine Or.inr ?_
    obtain ⟨a, ha, hab⟩ := Set.not_subset.1 h
    have hw : ∀ t : ZMod p, μ ᵥ* a ≠ t • μ := fun t ht => hab ⟨t, ht⟩
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p × ZMod p)))
      (t := {v | ∃ a ∈ A, v = μ ᵥ* a}) (fun st => st.1 • μ + st.2 • (μ ᵥ* a))
      (fun st _ => ⟨st.1 • 1 + st.2 • a, hclosed.1 _ (by simpa using hclosed.2 1) _ ha _ _, by
        rw [vecMul_add, vecMul_smul, vecMul_smul, vecMul_one]⟩)
      (by
        rintro ⟨s, t⟩ - ⟨s', t'⟩ - hst
        simp only at hst
        by_cases httImpl : t = t'
        · subst httImpl
          simpa using smul_left_injective (ZMod p) hμ (add_right_cancel hst)
        · exfalso
          have h2 : (t - t') • (μ ᵥ* a) = (s' - s) • μ := by
            linear_combination (norm := module) hst
          apply hw ((t - t')⁻¹ * (s' - s))
          rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 httImpl), one_smul])
    simpa [Set.ncard_univ, Nat.card_zmod, sq] using this

lemma cardBound_142 [Fact p.Prime] {N : ℕ} {f : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hf : LinearIndependent ℂ f) : N ≤ p ^ 4 := by
  have := hf.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card ℂ (η := Matrix (Fin 2) (Fin 2) (ZMod p)), cardEqPow_18] at this
  simpa using this


lemma normBoundInProof_149 {Λ : PeriodPair} (hΛ : SubmoduleInfinitePlaceLamNormLeData Λ) (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ‖Λ.ω₁‖ ≤ 2 * ‖x * Λ.ω₁ + y * Λ.ω₂‖ := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hpos : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h1
  set τ := Λ.ω₂ / Λ.ω₁ with matrixInProof_982
  have he : (x : ℂ) * Λ.ω₁ + y * Λ.ω₂ = Λ.ω₁ * (x + y * τ) := by
    rw [matrixInProof_982]
    field_simp
  suffices h : 1 / 2 ≤ ‖(x : ℂ) + y * τ‖ by
    rw [he, norm_mul]
    nlinarith
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
    subst hy
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast]
    have : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
    linarith
  · have hτ : 1 ≤ ‖τ‖ := by
      rw [matrixInProof_982, norm_div, le_div_iff₀ hpos]
      linarith [hΛ.1]
    have hreImpl : |τ.re| ≤ 1 / 2 := hΛ.2
    have himImpl : 1 / 2 ≤ |τ.im| := by
      have h2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h3 : τ.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg τ.re, sq_abs τ.re]
      nlinarith [abs_nonneg τ.im, sq_abs τ.im]
    have hOneLeAbsIdentity : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
    calc (1 / 2 : ℝ) ≤ |(y : ℝ)| * |τ.im| := by nlinarith [abs_nonneg τ.im]
      _ = |((x : ℂ) + y * τ).im| := by simp [abs_mul]
      _ ≤ _ := Complex.abs_im_le_norm _

lemma normLeElimCexp [Fact p.Prime] {Λ : PeriodPair} (hΛ : SubmoduleInfinitePlaceLamNormLeData Λ) (a : Fin 2 → ZMod p) (ha : a ≠ 0)
    (ω : ℂ) (hω : ω ∈ Λ.lattice) : ‖Λ.ω₁‖ / (2 * p) ≤ ‖elimCexp Λ a - ω‖ := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set x : ℤ := (a 0).val - p * m with hxdef
  set y : ℤ := (a 1).val - p * n with hydef
  have hx : ((x : ℤ) : ZMod p) = a 0 := by simp [hxdef]
  have hy : ((y : ℤ) : ZMod p) = a 1 := by simp [hydef]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext i
    fin_cases i
    · simpa [h.1] using hx.symm
    · simpa [h.2] using hy.symm
  have he : elimCexp Λ a - (m * Λ.ω₁ + n * Λ.ω₂) = (x * Λ.ω₁ + y * Λ.ω₂) / p := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [elimCexp, hxdef, hydef]
    push_cast
    field_simp
    ring
  rw [he, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hp]
  nlinarith [normBoundInProof_149 hΛ x y hxy]

lemma weierstrassPLeNorm_2 [Fact p.Prime] (hS : PeriodPairLatticeCondition_6) {Λ : PeriodPair} (hΛ : SubmoduleInfinitePlaceLamNormLeData Λ)
    (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    ‖Λ.weierstrassP (elimCexp Λ a)‖ ≤ (4 * p ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2 := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hpos : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ((hS Λ hΛ).1 (elimCexp Λ a) (‖Λ.ω₁‖ / (2 * p)) (by positivity) (normLeElimCexp hΛ a ha)).trans
    (le_of_eq ?_)
  field_simp
  ring

lemma normBoundInProof_136 (hS : PeriodPairLatticeCondition_6) {Λ : PeriodPair} (hΛ : SubmoduleInfinitePlaceLamNormLeData Λ) : ‖Λ.g₂‖ ≤ 1800 * ‖Λ.ω₁‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, (e v : ℂ) = v 0 * Λ.ω₁ + v 1 * Λ.ω₂ := fun v => Λ.latticeEquiv_symm_apply _
  set f : (Fin 2 → ℤ) → ℂ := fun v => ((v 0 * Λ.ω₁ + v 1 * Λ.ω₂) ^ 4)⁻¹ with hfdefImpl
  have hG : Λ.G 4 = ∑' v, f v := by
    rw [PeriodPair.G, ← e.tsum_eq (fun l : Λ.lattice => ((l : ℂ) ^ 4)⁻¹)]
    simp only [he, hfdefImpl]
  have hf : ∀ v, ‖f v‖ = if 1 ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0 := by
    intro v
    split_ifs with hvImpl
    · simp [hfdefImpl, norm_inv, norm_pow]
    · have h0 : v = 0 := by
        ext i
        have h' := (norm_le_pi_norm v i).trans_lt (not_le.1 hvImpl)
        rw [Int.norm_eq_abs] at h'
        have h'' : |v i| < 1 := by exact_mod_cast h'
        rw [abs_lt] at h''
        simp only [Pi.zero_apply]
        omega
      simp [hfdefImpl, h0]
  have hsum : ‖∑' v, f v‖ ≤ ∑' v, ‖f v‖ := by
    by_cases hs : Summable fun v => ‖f v‖
    · exact norm_tsum_le_tsum_norm hs
    · rw [tsum_eq_zero_of_not_summable (summable_norm_iff.not.1 hs), tsum_eq_zero_of_not_summable hs]
      simp
  have hPowBound_74 := (hS Λ hΛ).2 1 le_rfl
  simp only [one_pow, one_mul] at hPowBound_74
  rw [PeriodPair.g₂, norm_mul, hG]
  calc ‖(60 : ℂ)‖ * ‖∑' v, f v‖ ≤ 60 * ∑' v, ‖f v‖ := by
        rw [show ‖(60 : ℂ)‖ = 60 by norm_num]
        gcongr
    _ = 60 * ∑' v : Fin 2 → ℤ, (if 1 ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
        rw [tsum_congr hf]
    _ ≤ 60 * (30 / ‖Λ.ω₁‖ ^ 4) := by gcongr
    _ = _ := by rw [inv_pow]; ring

lemma normBoundInProof_125 [Fact p.Prime] (hS : PeriodPairLatticeCondition_6) {Λ : PeriodPair} (hΛ : SubmoduleInfinitePlaceLamNormLeData Λ)
    (s : Finset (Fin 2 → ZMod p)) (hs : (0 : Fin 2 → ZMod p) ∉ s) :
    ‖weierstrassPElimCexp Λ s‖ ≤ (p : ℝ) ^ 2 * (6 * ((4 * p ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2) ^ 2 +
      900 * ‖Λ.ω₁‖⁻¹ ^ 4) := by
  set P := (4 * (p : ℝ) ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2
  have hcard : (s.card : ℝ) ≤ p ^ 2 := by
    have := s.card_le_univ
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have htermImpl : ∀ a ∈ s, ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4 := by
    intro a ha
    have h1 := weierstrassPLeNorm_2 hS hΛ a (fun h => hs (h ▸ ha))
    have h2 := normBoundInProof_136 hS hΛ
    have e1 : ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2‖ = 6 * ‖Λ.weierstrassP (elimCexp Λ a)‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      norm_num
    have e2 : ‖Λ.g₂ / 2‖ = ‖Λ.g₂‖ / 2 := by
      rw [norm_div]
      norm_num
    calc _ ≤ ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2‖ + ‖Λ.g₂ / 2‖ := norm_sub_le _ _
      _ ≤ 6 * P ^ 2 + 1800 * ‖Λ.ω₁‖⁻¹ ^ 4 / 2 := by
        rw [e1, e2]
        gcongr
      _ = _ := by ring
  calc ‖weierstrassPElimCexp Λ s‖ ≤ ∑ a ∈ s, ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2 - Λ.g₂ / 2‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, (6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4) := Finset.sum_le_sum htermImpl
    _ = s.card * (6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

lemma powLeExp_35 {x u r l : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hr : 0 ≤ r) (hl : 10 ^ 8 ≤ l)
    (hxE : x ≤ exp (l / 100)) (algebraMapRatFunc_6 : u ≤ exp (l / 100)) (hrlImpl : r ≤ l) :
    x ^ 2 * (6 * ((4 * x ^ 2 + 300 * r ^ 2) * u ^ 2) ^ 2 + 900 * u ^ 4) ≤ exp l := by
  set E := exp (l / 100) with hE
  have hE1 : 1 ≤ E := one_le_exp (by positivity)
  have hLENeZero : l ≤ E := by
    have := quadratic_le_exp_of_nonneg (x := l / 100) (by positivity)
    nlinarith
  have hAevalIdentity_20 : r ≤ E := hrlImpl.trans hLENeZero
  have h10Impl : E ^ 10 = exp (l / 10) := by
    rw [hE, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h6Impl : (10 : ℝ) ^ 6 ≤ exp (9 * l / 10) := by nlinarith [add_one_le_exp (9 * l / 10)]
  have hsplit : exp l = exp (9 * l / 10) * exp (l / 10) := by
    rw [← exp_add]
    congr 1
    ring
  have hModularFormEqBy : E ^ 6 ≤ E ^ 10 := pow_le_pow_right₀ hE1 (by norm_num)
  have hring : E ^ 2 * (6 * ((4 * E ^ 2 + 300 * E ^ 2) * E ^ 2) ^ 2 + 900 * E ^ 4) =
      554496 * E ^ 10 + 900 * E ^ 6 := by ring
  calc x ^ 2 * (6 * ((4 * x ^ 2 + 300 * r ^ 2) * u ^ 2) ^ 2 + 900 * u ^ 4)
      ≤ E ^ 2 * (6 * ((4 * E ^ 2 + 300 * E ^ 2) * E ^ 2) ^ 2 + 900 * E ^ 4) := by gcongr
    _ ≤ 10 ^ 6 * E ^ 10 := by
        rw [hring]
        nlinarith
    _ ≤ exp l := by
        rw [h10Impl, hsplit]
        gcongr

lemma sizeLeMul {X α : ℕ} (hα : 0 < α) (hXBound_9 : α ≤ X) :
    ∃ T : ℕ, 1 ≤ T ∧ X < T ^ 2 * α ∧ T ^ 2 * α ≤ 4 * X := by
  set q := X / α
  have hq1Impl : 1 ≤ q := (Nat.le_div_iff_mul_le hα).2 (by simpa using hXBound_9)
  have hs : 1 ≤ Nat.sqrt q := Nat.sqrt_pos.2 hq1Impl
  have hsq := Nat.sqrt_le' q
  have hlt := Nat.lt_succ_sqrt' q
  have hQBound_4 : q * α ≤ X := Nat.div_mul_le_self X α
  have hAddEqLtDivMulAdd : X < q * α + α := Nat.lt_div_mul_add hα
  refine ⟨Nat.sqrt q + 1, by omega, ?_, ?_⟩
  · have h1 : q + 1 ≤ (Nat.sqrt q + 1) ^ 2 := hlt
    have h2 := Nat.mul_le_mul_right α h1
    rw [add_mul, one_mul] at h2
    omega
  · have h4 : (Nat.sqrt q + 1) ^ 2 ≤ 4 * q := by nlinarith
    have h5 := Nat.mul_le_mul_right α h4
    rw [mul_assoc] at h5
    omega

lemma zModNeMax [Fact p.Prime] {ν : Fin 2 → ℤ} (h : IsCoprime (ν 0) (ν 1)) :
    (fun i => (ν i : ZMod p)) ≠ 0 ∧ 1 ≤ max (ν 0).natAbs (ν 1).natAbs := by
  obtain ⟨u, v, huv⟩ := h
  constructor
  · intro h0
    have h0Impl : (ν 0 : ZMod p) = 0 := congr_fun h0 0
    have h1Impl : (ν 1 : ZMod p) = 0 := congr_fun h0 1
    have := congr_arg (Int.cast : ℤ → ZMod p) huv
    push_cast at this
    rw [h0Impl, h1Impl] at this
    simp at this
  · by_contra hm
    push Not at hm
    obtain ⟨h0, h1⟩ := max_lt_iff.1 hm
    rw [Int.natAbs_eq_zero.1 (Nat.lt_one_iff.1 h0), Int.natAbs_eq_zero.1 (Nat.lt_one_iff.1 h1)] at huv
    simp at huv

lemma vecMulSmul {L : IntermediateField ℚ AlgebraicImpl} {j : L} {Λ : PeriodPair}
    {A B : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : AlgebraicZModCondition L j Λ A) (hAB : A ⊆ B) :
    AlgebraicZModCondition L j Λ B := by
  obtain ⟨h1, h2, h3, x, y, hxy, hσ⟩ := h
  exact ⟨h1, h2, h3, x, y, hxy, fun σ hσ' =>
    let ⟨g, hg, hu, hact⟩ := hσ σ hσ'
    ⟨g, hAB hg, hu, hact⟩⟩

lemma cardEqNcard_3 {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : MatrixZModCondition_5 A) :
    Nat.card (addSubgroupMatrix_3 hA) = A.ncard := Nat.card_coe_set_eq A

end CorollariesCondition_220

open CorollariesCondition_220 in
theorem hmultEvalIff : CorollariesCondition_220 := by
  intro argumentInProof_13 _ weierstrassPInProof_14 hCompInProof_8 weierstrassPInProof_17 argumentInProof_31 naturalInProof_51 leOfDvd_2 p hpf L hmult_3 j Λ A hΛ hmult hA schemeInProof_20
  set l := evalIff (finrank ℚ L) (ht j) p with hl
  by_contra hlt
  push Not at hlt
  have hp := (Fact.out : p.Prime)
  have hd : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hLogEqLogNonneg_2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hprodImpl : Real.log p ≤ finrank ℚ L * (ht j + Real.log p + 1) := by nlinarith
  have hLogEqLogNonneg_13 : 10 ^ 8 ≤ l := by
    simp only [hl, evalIff]
    nlinarith
  have hFinrankEqBy : (p : ℝ) ≤ exp (l / 100) := by
    calc (p : ℝ) = exp (Real.log p) := (exp_log (by exact_mod_cast hp.pos)).symm
      _ ≤ exp (l / 100) := by
        gcongr
        simp only [hl, evalIff]
        nlinarith
  have hPBound_5 : 10 ^ 8 ≤ p := by
    have : (10 : ℝ) ^ 8 ≤ p := (hLogEqLogNonneg_13.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hlt.le
    exact_mod_cast this
  obtain ⟨hr, hu, -⟩ := weierstrassPInProof_14 p L j Λ A l (by omega) hΛ schemeInProof_20 rfl
  have hASubsetZMod : ∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 → A ⊆ matrixZMod_6 (fun i => (ν i : ZMod p)) →
      p < max (ν 0).natAbs (ν 1).natAbs ^ 4 :=
    fun ν hν hsub => hCompInProof_8 p L j Λ ν hΛ hν (vecMulSmul schemeInProof_20 hsub) hlt
  obtain ⟨N, S, hN, h0, hinv, hequiv, hind⟩ :=
    weierstrassPInProof_17 p Λ A hPBound_5 hΛ hA fun ν hν hMvPolynomialIdentity_6 => hASubsetZMod ν hν hMvPolynomialIdentity_6.subset
  have hNle := cardBound_142 hind
  obtain ⟨hα1, hα3⟩ := cardBound_57 hA
  set α := A.ncard
  have hCardEqCardPos : 0 < α := lt_of_lt_of_le hp.pos hα1
  have hα4 : α ≤ p ^ 4 := hα3.trans (Nat.pow_le_pow_right hp.pos (by norm_num))
  have hXBound_9 : α ≤ (300 * p ^ 2) ^ 2 := hα4.trans (by nlinarith)
  obtain ⟨T, coefficientNormInProof, hDisjointUnionIdentity, hCoefficientNorm_12⟩ := sizeLeMul hCardEqCardPos hXBound_9
  have hadmImpl : (10 * T) ^ 2 ≤ 10 ^ 13 * N := by
    have : (10 * T) ^ 2 * α ≤ 10 ^ 13 * N * α := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hCardEqCardPos
  have hPowEqPolynomial : 10 * T ≤ p ^ 2 := by
    have h1 : (10 * T) ^ 2 * α ≤ (p ^ 2) ^ 2 * α := by nlinarith
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (Nat.le_of_mul_le_mul_right h1 hCardEqCardPos)
  have hSubmoduleLeH : l ^ 15 ≤ ((10 * T : ℕ) : ℝ) := by
    have h1 : p < T ^ 2 := by
      have : p * p ^ 3 < T ^ 2 * p ^ 3 := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    have h2 : (l ^ 15) ^ 2 < (T : ℝ) ^ 2 := by
      rw [← pow_mul]
      exact hlt.trans (by exact_mod_cast h1)
    have h3 := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg T) h2
    push_cast
    linarith
  have honeImpl : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ A := by simpa using (zModMemA hA).2 1
  obtain ⟨b, hb0Impl, hVecMulSmul⟩ := naturalInProof_51 p Λ N (10 * T) l (fun i m => weierstrassPElimCexp Λ (S i m)) (by omega) hLogEqLogNonneg_13 hΛ hr hu
    hFinrankEqBy hSubmoduleLeH hPowEqPolynomial hNle hadmImpl (fun i m => by simp only [hinv i m 1 honeImpl])
    (fun i m => (normBoundInProof_125 argumentInProof_13 hΛ (S i m) (h0 i m)).trans
      (powLeExp_35 (Nat.cast_nonneg _) (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _) hLogEqLogNonneg_13 hFinrankEqBy hu hr))
    (fun b hb a ha k hk => argumentInProof_31 p L j Λ A N (10 * T) S b a k (by omega) hΛ schemeInProof_20 hNle hPowEqPolynomial hequiv hb ha hk)
  set c := ∑ i, (b i : ℂ) • fun m => weierstrassPElimCexp Λ (S i m) with hCEqAdd
  have hc0 : c ≠ 0 := by
    intro hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb0Impl
    exact hi (by exact_mod_cast Fintype.linearIndependent_iff.1 hind (fun i => (b i : ℂ)) hc i)
  have hAlgebraMapEqSub : ∀ a ∈ addSubgroupMatrix_3 hA, ∀ m, c (m + a) = c m := by
    intro a ha m
    simp only [hCEqAdd, Finset.sum_apply, Pi.smul_apply, hinv _ m a ha]
  rcases leOfDvd_2 p Λ (addSubgroupMatrix_3 hA) c T (by omega) hmult hc0 hAlgebraMapEqSub coefficientNormInProof hVecMulSmul with h1 | ⟨ν, hcop, hν⟩
  · rw [cardEqNcard_3] at h1
    nlinarith
  · obtain ⟨hμ, hm1⟩ := zModNeMax (p := p) hcop
    set m := max (ν 0).natAbs (ν 1).natAbs
    change m ^ 2 * {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2 at hν
    set V := {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard
    rcases ncardBound_16 hA _ hμ with ⟨hsub, hV⟩ | hV
    · have hPowEqZeroLe := hASubsetZMod ν hμ hsub
      have e2 : p ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left hV 2
      have e3Impl : (p + 1) * p ^ 2 * T ^ 2 ≤ m ^ 4 * V ^ 2 * T ^ 2 := by gcongr; exact hPowEqZeroLe
      have e4 : α * T ^ 2 ≤ p ^ 3 * T ^ 2 := by gcongr
      have e5 := Nat.pow_le_pow_left hν 2
      have e6 : (m ^ 2 * V * T) ^ 2 = m ^ 4 * V ^ 2 * T ^ 2 := by ring
      have e7Impl : (p + 1) * p ^ 2 * T ^ 2 = p ^ 3 * T ^ 2 + p ^ 2 * T ^ 2 := by ring
      have e8 : 0 < p ^ 2 * T ^ 2 := by positivity
      nlinarith
    · have hExpIdentity_11 : 300 < T := by
        have : 300 ^ 2 * p ^ 4 < T ^ 2 * p ^ 4 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_right this)
      have hMonotoneEqMono : p ^ 2 ≤ m ^ 2 * V := hV.trans (Nat.le_mul_of_pos_left _ (pow_pos hm1 2))
      have : p ^ 2 * T ≤ m ^ 2 * V * T := Nat.mul_le_mul_right T hMonotoneEqMono
      nlinarith

end Corollaries.EllipticTranscendence
