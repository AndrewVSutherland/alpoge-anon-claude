import P.SiegelThetaBounds.ThetaCharacteristics.EvenFromBlocksMulVec

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.hPowIdentity_8
open Matrix SiegelModularVarieties.GaloisOrbitLemmas
variable {g : ℕ}

section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {h : ℤ} {ζ : ℤ → F} {u : LtImpl g → F}

lemma valuationEqOne_19 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
lemma oneIdentity_27 {ω : F} {n : ℕ} (hn : n ≠ 0) (e : ω ^ n = 1) : v ω = 1 := by
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' hn).1 this
lemma natAbsEqOne (S : EvenAevalIdentityValuationData h ζ u) (n : ℤ) : ζ n ^ (8 * h.natAbs ^ 2) = 1 := by
  rw [← mulEqPow_5 S, ← powEqOne_7 S n]; congr 1; push_cast; rw [sq_abs]
lemma oneIdentity_31 (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (n : ℤ) : v (ζ n) = 1 :=
  oneIdentity_27 v (by have := Int.natAbs_pos.2 h0; positivity) (natAbsEqOne S n)
lemma oneIdentity_17 {ω : F} {n : ℕ} (hn : v (n : F) = 1) (e : ω ^ n = 1) (h1 : v (ω - 1) < 1) : ω = 1 := by
  by_contra hNeInProof
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have hValuationEqOne_6 := oneIdentity_27 v n0 e
  have a : ∀ i : ℕ, v (ω ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have : ω ^ (i + 1) - 1 = ω * (ω ^ i - 1) + (ω - 1) := by ring
      rw [this]
      exact v.map_add_lt (by rwa [map_mul, hValuationEqOne_6, one_mul]) h1
  have s : ∑ i ∈ Finset.range n, ω ^ i = 0 := by
    have := geom_sum_mul ω n
    rw [e, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hNeInProof)
  have t : v (∑ i ∈ Finset.range n, (ω ^ i - 1)) < 1 := v.map_sum_lt one_ne_zero fun i _ => a i
  rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg] at t
  simp [hn] at t
lemma addIdentity_1148 (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (a n : LtImpl g) : v (u (a + (2 * h) • n)) = v (u a) := by
  rw [S.mapsToIdentity, map_mul, oneIdentity_31 v S h0, one_mul]
lemma powLeAdd_54 (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (a b c d y : LtImpl g) (e : a + b + c + d + (2 : ℤ) • y = 0) :
    ∃ m : LtImpl g, v 2 ^ g * (v (u a) * v (u b) * v (u c) * v (u d)) ≤
      v (u (a + y + h • m)) * v (u (b + y + h • m)) * v (u (c + y + h • m)) * v (u (d + y + h • m)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun m : idealMvPowerSeries_2 g → Fin 2 =>
    v (u (a + y + h • relIndexIdentity m)) * v (u (b + y + h • relIndexIdentity m)) * v (u (c + y + h • relIndexIdentity m)) * v (u (d + y + h • relIndexIdentity m))
  refine ⟨relIndexIdentity m, ?_⟩
  have := congrArg v (S.cardEqSum.choose_spec a b c d y e)
  simp only [map_mul, map_pow] at this
  rw [this]
  refine v.map_sum_le fun i _ => ?_
  simp only [map_mul, oneIdentity_31 v S h0, one_mul]
  exact hm i
lemma valuationIdentity_48 (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (a : LtImpl g) : ∃ m, ∀ m', v (u (a + h • m')) ≤ v (u (a + h • m)) :=
  finrankIdentityBound (fun m => v (u (a + h • m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • (m + (2 : ℤ) • n) = a + h • m + (2 * h) • n := by module
    rw [this, addIdentity_1148 v S h0]
lemma existsValuationIdentityEven (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, EvenEvenData h (fun a => v (u a)) ψ := by
  choose m hm using valuationIdentity_48 v S h0
  refine ⟨fun a => v (u (a + h • m a)), fun a => by rw [S.even], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩⟩
  simpa [h2] using powLeAdd_54 v S h0 a b c d y e
lemma valueNeZero_46 (H : subgroupInProof_19 h u) {ψ : LtImpl g → Γ} (T : EvenEvenData h (fun a => v (u a)) ψ) (a : LtImpl g) : ψ a ≠ 0 := by
  obtain ⟨m, hm⟩ := H a
  intro e
  have := T.le a m
  rw [e, le_zero_iff] at this
  exact hm (by simpa using this)
lemma leAntisymmEq_11 {ψ : LtImpl g → Γ} (T : EvenEvenData h (fun a => v (u a)) ψ) {a : LtImpl g} (ha : Top v h u a) : ψ a = v (u a) := by
  obtain ⟨m, hm⟩ := T.ex a
  exact le_antisymm (hm ▸ ha m) (T.le1Impl a a 0 (by simp))

lemma oneLePow_12 (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) {B : Γ} (hB : ∀ m, v (u (h • m)) ≤ B) (a : LtImpl g) :
    v (2 ^ g * u a) ≤ B := by
  obtain ⟨b, hb⟩ := finrankIdentityBound (fun a => v (u a)) (N := 2 * h) (by omega) (addIdentity_1148 v S h0)
  rw [map_mul, map_pow]
  refine (mul_le_mul' le_rfl (hb a)).trans ?_
  by_cases z : v (u b) = 0
  · simp [z]
  obtain ⟨m, hm⟩ := powLeAdd_54 v S h0 b b b (-b) (-b) (by module)
  rw [add_neg_cancel, zero_add, S.even] at hm
  have h1 : v 2 ^ g * v (u b) ^ 3 * v (u b) ≤ B ^ 3 * v (u b) := by
    refine le_trans (le_of_eq ?_) (hm.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (hB m) (hB m)) (hB m)) (hb _)).trans
      (le_of_eq ?_)))
    · rw [pow_three]; ac_rfl
    · rw [pow_three]; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (zero_lt_iff.2 z)
  have h3 : v 2 ^ g ≤ 1 := pow_le_one' (by simpa using valuationEqOne_19 v 2) g
  refine (pow_le_pow_iff_left₀ zero_le' zero_le' (n := 3) (by norm_num)).1 (le_trans ?_ h2)
  rw [mul_pow]
  refine mul_le_mul' ?_ le_rfl
  rw [pow_three]
  exact mul_le_of_le_one_right' (mul_le_one' h3 h3)
lemma oneBound_303 (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) (hB : ∀ m, v (u (h • m)) ≤ 1) (a : LtImpl g) :
    v (u a) ≤ 1 := by simpa [h2] using oneLePow_12 v S h0 hB a
lemma valuationLeMul (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) (R : Subring F) (hR : ∀ m, u (h • m) ∈ R) (a : LtImpl g) :
    IsIntegral R (2 ^ g * u a) := by
  have := iInf_valuationSubring_superset (s := (R : Set F))
  rw [Subring.closure_eq] at this
  have m : 2 ^ g * u a ∈ (integralClosure R F).toSubring := by
    rw [← this, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact (V.valuation_le_one_iff _).1
      (oneLePow_12 V.valuation S h0 (fun m => (V.valuation_le_one_iff _).2 (hV (hR m))) a)
  exact m

variable {l : ℤ}
lemma isUnitGtElim (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) (hl : Odd l) (h2 : v 2 = 1) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, u (l • c) ≠ 0 → ∃ n : ℤ, v (u (l • c)) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, Top v (2 * l) u a → u a ≠ 0 ∧ ∃ k : ℤ, v (u a) ^ (D * e) = t ^ k := by
  have h0 : 2 * l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
  obtain ⟨ψ, T⟩ := existsValuationIdentityEven v S h0 h2
  have hψ := valueNeZero_46 v H T
  obtain ⟨D, hD, hp⟩ := T.isUnitGtElim hl hψ ht e fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]
    refine hc _ fun z => hψ (l • c) ?_
    rw [← hm, z, map_zero]
  refine ⟨D, hD, fun a ha => ?_⟩
  have := leAntisymmEq_11 v T ha
  refine ⟨fun z => hψ a (by rw [this, z, map_zero]), ?_⟩
  rw [← this]; exact hp a
lemma valuationCondition_2 (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) (hl : l ≠ 0) (h2 : v 2 = 1) (G : ValuationCondition v l u) (a : LtImpl g) :
    v (u a) ≤ 1 ∧ ∃ m, v (u (a + (2 * l) • m)) = 1 := by
  obtain ⟨ψ, T⟩ := existsValuationIdentityEven v S (by omega) h2
  have := T.algebIdentity hl (valueNeZero_46 v H T) (fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    obtain ⟨m', hm'⟩ := (G c).2
    refine le_antisymm ?_ (hm' ▸ T.le _ m')
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]; exact (G _).1) a
  exact ⟨this ▸ T.le1Impl a a 0 (by simp), this ▸ T.ex a⟩

lemma isLocalRingIffValuation_3 (x : v.valuationSubring) : IsLocalRing.residue v.valuationSubring x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

lemma evalBoundInProof_3 (L : ℕ) (hL : Odd L) (S : EvenAevalIdentityValuationData (2 * L) ζ u) (H : subgroupInProof_19 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : SubgroupCondition L ζ) (G : ValuationCondition v L u) {A B : matrixSymplecticGroup g ℤ} (hA : CoreCondition 32 A 1) (hB : CoreCondition 32 B 1) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : CoreCondition L A B := by
  have hLNonneg : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  have ga := valuationCondition_2 v S H hLNonneg h2 G
  let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (oneIdentity_31 v S (by omega) n).le⟩
  let u' : LtImpl g → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
  have S' : EvenAevalIdentityValuationData (2 * L) ζ' u' := evenMapMul v.valuationSubring.subtype Subtype.val_injective S
  let r := IsLocalRing.residue v.valuationSubring
  refine evenMulSuccSelfLinearCombination L hL (evenMapMulGt S' r) (fun a => ?_) ?_ (fun n hn => hP n ?_) hA hB (κ := r ⟨κ, hκ⟩) fun a => ?_
  · obtain ⟨m, hm⟩ := (ga a).2
    exact ⟨m, fun z => ((isLocalRingIffValuation_3 v _).1 z).ne hm⟩
  · intro z
    have : r 2 = 0 := by rw [map_ofNat]; exact z
    exact ((isLocalRingIffValuation_3 v _).1 this).ne h2
  · refine oneIdentity_17 v hl ?_ ((isLocalRingIffValuation_3 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
    rw [← mulEqPow_5 S, ← powEqOne_7 S n]; congr 1; ring
  · rw [← sub_eq_zero, ← map_mul, ← map_sub]
    exact (isLocalRingIffValuation_3 v _).2 (e a)
lemma coreCondition_19 {N : ℕ} {A B : matrixSymplecticGroup g ℤ} (H : CoreCondition N A (-B)) : CoreCondition N (-A) B := fun i j => by
  have := (H i j).neg_right
  simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
  convert this using 1; ring
lemma coreCondition_35 {N : ℕ} {A B : matrixSymplecticGroup g ℤ} (H : CoreCondition N (-A) B) : CoreCondition N A (-B) := by
  simpa using coreCondition_19 (A := -A) (B := -B) (by simpa using H)
lemma vEqAlgebraicIndependent (L : ℕ) (hL : Odd L) (S : EvenAevalIdentityValuationData (2 * L) ζ u) (H : subgroupInProof_19 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : SubgroupCondition L ζ) (G : ValuationCondition v L u) {A B : matrixSymplecticGroup g ℤ} (hA : CoreCondition 32 A 1 ∨ CoreCondition 32 A (-1))
    (hB : CoreCondition 32 B 1 ∨ CoreCondition 32 B (-1)) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : CoreCondition L A B ∨ CoreCondition L A (-B) := by
  have n : ∀ (A : matrixSymplecticGroup g ℤ) a, u (-A *ᵥ a) = u (A *ᵥ a) := fun A a => by rw [neg_mulVec, S.even]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact .inl (evalBoundInProof_3 v L hL S H h2 hl hP G hA hB hκ e)
  · exact .inr (evalBoundInProof_3 v L hL S H h2 hl hP G hA (coreCondition_19 hB) hκ fun a => by rw [n]; exact e a)
  · exact .inr (coreCondition_35 (evalBoundInProof_3 v L hL S H h2 hl hP G (coreCondition_19 hA) hB hκ fun a => by rw [n]; exact e a))
  · have := coreCondition_35 (evalBoundInProof_3 v L hL S H h2 hl hP G (coreCondition_19 hA) (coreCondition_19 hB) hκ fun a => by rw [n, n]; exact e a)
    exact .inl (by simpa using this)
end val

lemma valuationBound_14 {h : ℤ} {ζ : ℤ → ℂ} {u : LtImpl g → ℂ} (S : EvenAevalIdentityValuationData h ζ u) (h0 : h ≠ 0) {B : ℝ}
    (hB : ∀ m, ‖u (h • m)‖ ≤ B) (a : LtImpl g) : ‖u a‖ ≤ 2 ^ g * B := by
  have nz : ∀ n, ‖ζ n‖ = 1 := fun n =>
    Complex.norm_eq_one_of_pow_eq_one (natAbsEqOne S n) (by have := Int.natAbs_pos.2 h0; positivity)
  obtain ⟨b, hb⟩ := finrankIdentityBound (fun a => ‖u a‖) (N := 2 * h) (by omega) fun a n => by rw [S.mapsToIdentity, norm_mul, nz, one_mul]
  refine (hb a).trans ?_
  have constantZeroImpl : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases (norm_nonneg (u b)).eq_or_lt with z | z
  · rw [← z]; positivity
  have R := congrArg norm (S.cardEqSum.choose_spec b b b (-b) (-b) (by module))
  simp only [add_neg_cancel, zero_add, S.even, norm_mul, norm_pow, Complex.norm_ofNat] at R
  have h1 : 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) ≤ (2 ^ g * 2 ^ g) * (B * B * B * ‖u b‖) := by
    rw [R]
    refine (norm_sum_le_of_le (n := fun _ => B * B * B * ‖u b‖) _ fun m _ => ?_).trans (le_of_eq ?_)
    · simp only [norm_mul, nz, one_mul]
      have := hB (relIndexIdentity m)
      have := hb (-b + -b + h • relIndexIdentity m)
      gcongr
    · simp [pow_add]
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h2 : ‖u b‖ ^ 3 ≤ 2 ^ g * B ^ 3 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (zero_lt_one.trans_le p) z)
    calc _ = 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ z.le (by positivity) (n := 3) (by norm_num)).1 (h2.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ p (by norm_num)) (by positivity)

end SiegelModularVarieties.hPowIdentity_8
