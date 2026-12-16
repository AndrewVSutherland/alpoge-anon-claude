import P.SiegelThetaBounds.IntegralClosureBounds.ComapSubmodule

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial

variable {K L Γ R : Type} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ] [CommRing R]

section op
variable (δ : Derivation ℤ L L) {Λ : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : Valuation L Γ}

theorem aevalInProof_72 (p : ℕ × ℕ) (a : L) : aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (C (p.1 : ℤ) * X - C (p.2 : ℤ)) a = p.1 * δ a - p.2 * a := by simp
theorem emptyEqA (a : L) : DDImpl δ ∅ a = a := by simp [DDImpl]
theorem insertEqMul_2 (hp : p ∉ Λ) (a : L) : DDImpl δ (insert p Λ) a = p.1 * δ (DDImpl δ Λ a) - p.2 * DDImpl δ Λ a := by
  rw [← aevalInProof_72, DDImpl, Finset.prod_insert hp, map_mul]; rfl
theorem insertEqMul_3 (hp : p ∉ Λ) (a : L) : DDImpl δ (insert p Λ) a = DDImpl δ Λ (p.1 * δ a - p.2 * a) := by
  rw [← aevalInProof_72, DDImpl, Finset.prod_insert hp, mul_comm, map_mul]; rfl
theorem inductionOnEmpty_4 (S : L → Prop) (h : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) (Λ : Finset (ℕ × ℕ)) {a : L}
    (ha : S a) : S (DDImpl δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rwa [emptyEqA]
  | insert p Λ hp ih => rw [insertEqMul_2 δ hp]; exact h _ _ _ ih
theorem mulIdentity_324 {c : L} (hc : δ c = 0) (Λ : Finset (ℕ × ℕ)) (a : L) : DDImpl δ Λ (c * a) = c * DDImpl δ Λ a := by
  induction Λ using Finset.induction_on with
  | empty => rw [emptyEqA, emptyEqA]
  | insert p Λ hp ih => rw [insertEqMul_2 δ hp, insertEqMul_2 δ hp, ih, δ.leibniz, hc, smul_zero, smul_eq_mul]; ring
theorem inductionOnEmptyEq (g : L ≃ₐ[K] L) (hg : ∀ a, δ (g a) = g (δ a)) (Λ : Finset (ℕ × ℕ)) (a : L) :
    DDImpl δ Λ (g a) = g (DDImpl δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rw [emptyEqA, emptyEqA]
  | insert p Λ hp ih => simp only [insertEqMul_2 δ hp, ih, hg, map_sub, map_mul, map_natCast]
theorem mulBoundInProof_403 (v : Valuation L Γ) (n : ℕ) (a : L) : v (n * a) ≤ v a := by
  rw [v.map_mul]; exact mul_le_of_le_one_left' (oneBound_41 v n)
theorem mapSubLeMulBoundLe (hL : ∀ a, v (δ a) ≤ v a) (Λ : Finset (ℕ × ℕ)) (a : L) : v (DDImpl δ Λ a) ≤ v a :=
  inductionOnEmpty_4 δ (fun x => v x ≤ v a) (fun x e m hx => v.map_sub_le ((mulBoundInProof_403 v e _).trans ((hL x).trans hx))
    ((mulBoundInProof_403 v m _).trans hx)) Λ le_rfl

def submoduleRatFunc (N k : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.range (N * k)).filter fun p => p.2 < p.1 * k
theorem inlMembership_4 {N k e m : ℕ} : (e, m) ∈ submoduleRatFunc N k ↔ 1 ≤ e ∧ e ≤ N ∧ m < e * k := by
  simp only [submoduleRatFunc, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.trans_le (Nat.mul_le_mul_right k h.2.1)⟩, h.2.2⟩⟩
theorem cardLeMul_6 (N k : ℕ) : (submoduleRatFunc N k).card ≤ N * (N * k) := by
  refine (Finset.card_filter_le _ _).trans ?_; simp

theorem ValuationAlgebraMapNatTraceDualData.optionEquivLeftEqAeval_3 [Algebra.IsAlgebraic K L] {q : K} (h : ValuationAlgebraMapNatTraceDualData v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (S : L → Prop)
    (hS : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) {N : ℕ} (hN : ∀ a, S a → (minpoly K a).natDegree ≤ N) (k : ℕ)
    {a : L} (ha : S a) (h1 : v a ≤ 1) : v (DDImpl δ (submoduleRatFunc N k) a) ≤ v (algebraMap K L q) ^ k := by
  set z := algebraMap K L q
  have hz0Impl : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ (Λ : Finset (ℕ × ℕ)) (a : L), S a → v a ≤ 1 →
      (∀ p ∈ submoduleRatFunc N k, v z ^ p.2 ≤ v a ^ p.1 → p ∈ Λ) → v (DDImpl δ Λ a) ≤ v z ^ k := by
    intro Λ
    induction Λ using Finset.strongInductionOn with
    | _ Λ ih =>
      intro a ha h1 hΛ
      by_cases hk : v a ≤ v z ^ k
      · exact (mapSubLeMulBoundLe δ hL Λ a).trans hk
      have h0 : a ≠ 0 := by rintro rfl; simp at hk
      obtain ⟨e, m, he, heImpl, hm⟩ := h.valuationIdentity (Algebra.IsIntegral.isIntegral a) h0
      have hm0 : 0 ≤ m := (zpow_le_one_iff_right_of_lt_one₀ h.aIdentity h.lt).1 (hm ▸ pow_le_one₀ zero_le h1)
      have hs := congrArg v (powIdentity_172 δ h0 hz0Impl e m)
      have hu := powEqOne_3 hz0Impl hm
      lift m to ℕ using hm0
      rw [v.map_mul, v.map_mul _ (_ - _), hu, one_mul, hz, div_self hz0Impl, mul_one, Int.cast_natCast] at hs
      rw [zpow_natCast] at hm
      have hlt : v (e * δ a - m * a) < v a := by
        rw [← hs]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 (v.ne_zero_iff.2 h0)) (hL' _ hu.le)
      have hmkImpl : m < e * k := by
        have := pow_lt_pow_left₀ (not_le.1 hk) zero_le (show e ≠ 0 by omega)
        rw [hm, ← pow_mul, mul_comm] at this
        exact (pow_lt_pow_iff_right_of_lt_one₀ h.aIdentity h.lt).1 this
      have hp : (e, m) ∈ Λ := hΛ _ (inlMembership_4.2 ⟨he, heImpl.trans (hN a ha), hmkImpl⟩) hm.ge
      rw [← Finset.insert_erase hp, insertEqMul_3 δ (Finset.notMem_erase _ _)]
      refine ih _ (Finset.erase_ssubset hp) _ (hS a e m ha) (hlt.le.trans h1) fun p hp' l =>
        Finset.mem_erase.2 ⟨?_, hΛ p hp' (l.trans (pow_le_pow_left' hlt.le _))⟩
      rintro rfl
      exact absurd (pow_lt_pow_left₀ hlt zero_le (show e ≠ 0 by omega)) (not_lt.2 (hm ▸ l))
  exact key _ a ha h1 fun p hp _ => hp

theorem prodLtPow_2 {z : L} (hz0Impl : z ≠ 0) (hz : δ z = z) (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1)
    (k : ℕ) (Λ : Finset (ℕ × ℕ)) {s : L} (hs : v s ≤ v z ^ k) :
    v (DDImpl δ Λ s - ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L) * s) < v z ^ k := by
  have hp0 : 0 < v z ^ k := pow_pos (zero_lt_iff.2 (v.ne_zero_iff.2 hz0Impl)) k
  have hzkImpl : δ (z ^ k) = k * z ^ k := by
    induction k with
    | zero => simp
    | succ k _ => rw [δ.leibniz_pow, hz]; simp [pow_succ]
  have step : ∀ x, v x ≤ v z ^ k → v (δ x - k * x) < v z ^ k := fun x hx => by
    obtain ⟨x', rfl⟩ : ∃ x', x = z ^ k * x' := ⟨x / z ^ k, by field_simp⟩
    rw [v.map_mul, v.map_pow] at hx
    have e : δ (z ^ k * x') - k * (z ^ k * x') = z ^ k * δ x' := by
      rw [δ.leibniz, hzkImpl, smul_eq_mul, smul_eq_mul]; ring
    rw [e, v.map_mul, v.map_pow]
    exact mul_lt_of_lt_one_right hp0 (hL' _ ((mul_le_iff_le_one_right hp0).1 hx))
  induction Λ using Finset.induction_on with
  | empty => simpa [emptyEqA] using hp0
  | insert p Λ hp ih =>
    rw [insertEqMul_2 δ hp, Finset.prod_insert hp, Int.cast_mul]
    set n : L := ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L)
    have e : p.1 * δ (DDImpl δ Λ s) - p.2 * DDImpl δ Λ s - (((p.1 : ℤ) * k - p.2 : ℤ) : L) * n * s =
        p.1 * (δ (DDImpl δ Λ s) - k * DDImpl δ Λ s) + (((p.1 : ℤ) * k - p.2 : ℤ) : L) * (DDImpl δ Λ s - n * s) := by
      push_cast; ring
    rw [e]
    refine v.map_add_lt ((mulBoundInProof_403 v _ _).trans_lt (step _ ((mapSubLeMulBoundLe δ hL Λ s).trans hs))) ?_
    rw [v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (oneBound_70 v _)) ih

theorem ValuationAlgebraMapNatTraceDualData.evalEqZero_6 {q : K} (h : ValuationAlgebraMapNatTraceDualData v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (N M : ℕ) {s : L} (h1 : v s ≤ 1) {b : K}
    (hb : v (s - algebraMap K L b) ≤ v (algebraMap K L q) ^ M)
    (hD : ∀ k < M, v (DDImpl δ (submoduleRatFunc N k) s) < v (algebraMap K L q) ^ k) : v s ≤ v (algebraMap K L q) ^ M := by
  set z := algebraMap K L q
  have hz0Impl : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ k ≤ M, v s ≤ v z ^ k := by
    intro k
    induction k with
    | zero => intro _; rwa [pow_zero]
    | succ k ih =>
      intro hk
      have h2 := v.map_sub_lt (hD k hk) (prodLtPow_2 δ hz0Impl hz hL hL' k (submoduleRatFunc N k) (ih (by omega)))
      rw [sub_sub_cancel, v.map_mul, valuationLeOne_16 h.nat (Finset.prod_ne_zero_iff.2 fun p hp => by
        have := (inlMembership_4 (e := p.1) (m := p.2)).1 hp
        have h3 : (p.2 : ℤ) < p.1 * k := by exact_mod_cast this.2.2
        omega), one_mul] at h2
      have h3 : v (s - algebraMap K L b) ≤ v z ^ (k + 1) := hb.trans (pow_le_pow_of_le_one zero_le h.lt.le hk)
      have h4 := v.map_sub_lt h2 (h3.trans_lt (pow_lt_pow_right_of_lt_one₀ h.aIdentity h.lt (Nat.lt_succ_self k)))
      rw [sub_sub_cancel] at h4
      have h5 : v (algebraMap K L b) ≤ v z ^ (k + 1) := by
        by_cases hb0Impl : b = 0
        · simp [hb0Impl]
        obtain ⟨m, hm⟩ := h.zp b hb0Impl
        rw [hm, ← zpow_natCast] at h4 ⊢
        have := (zpow_lt_zpow_iff_right_of_lt_one₀ h.aIdentity h.lt).1 h4
        exact zpow_le_zpow_right_of_le_one₀ h.aIdentity h.lt.le (by push_cast; omega)
      simpa using v.map_add_le h3 h5
  exact key M le_rfl
end op

section clear
variable {j : R →+* L} [IsAlgClosed L] [Algebra.IsAlgebraic K L] [IsDomain R] [UniqueFactorizationMonoid R]

theorem ArithmeticSubmoduleMatrixCondition.clear (hF : ArithmeticSubmoduleMatrixCondition K j) (hQ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) {a : L} {w : R} (hw : w ≠ 0)
    (h : ∀ π, Prime π → ¬ π ∣ w → ∃ O, Over j π O ∧ ∀ g : L ≃ₐ[K] L, g a ∈ O) :
    ∃ n : ℕ, j.IsIntegralElem (j w ^ n * a) := by
  classical
  have ev : ∀ π ∈ (UniqueFactorizationMonoid.factors w).toFinset, ∀ᶠ n : ℕ in Filter.atTop, ∃ O, Over j π O ∧
      ∀ g : L ≃ₐ[K] L, g a * j π ^ n ∈ O := fun π hπ => by
    have hp := UniqueFactorizationMonoid.prime_of_factor π (Multiset.mem_toFinset.1 hπ)
    obtain ⟨O, hO⟩ := subringCarrier R L j π hF.inj hp
    obtain ⟨q, hq⟩ := hF.mem π
    have hd := hO.metricStrictBound hF hp (fun n hn d => hp.not_isUnit (isUnit_of_dvd_unit d (hQ n hn))) hq
    refine ((Filter.eventually_all_finite ((minpoly K a).rootSet_finite L)).2 fun ρ _ => hd.valuationBound_14 ρ).mono
      fun n hn => ⟨O, hO, fun g => ?_⟩
    rw [hq, ← O.valuation_le_one_iff]
    refine hn _ (mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩)
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).2 ev).exists
  refine ⟨n, hF.bMemO 0 1 (by simpa using j.isIntegralElem_map (x := 0)) fun π hπ _ => ?_⟩
  simp only [map_mul, map_pow, hF.subgroupEquiv_2]
  by_cases d : π ∣ w
  · obtain ⟨π', h1, h2⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hw hπ.irreducible d
    obtain ⟨O, hO, hg⟩ := hn π' (Multiset.mem_toFinset.2 h1)
    obtain ⟨w', rfl⟩ := h2.symm.dvd.trans d
    refine ⟨O, hO.elimInProof (UniqueFactorizationMonoid.prime_of_factor π' h1) hπ h2.dvd, fun g => ?_⟩
    have := mul_mem (hg g) (pow_mem (hO w').1 n)
    convert this using 1
    rw [map_mul]; ring
  · obtain ⟨O, hO, hg⟩ := h π hπ d
    exact ⟨O, hO, fun g => mul_mem (pow_mem (hO w).1 n) (hg g)⟩
end clear

theorem gramEqDet {E ι : Type} [Field E] {v : Valuation L Γ} (h : ∀ n : ℕ, n ≠ 0 → v n = 1) [Finite ι] (S : E → Prop)
    (h0 : S 0) (hS : ∀ x y (m : ℕ), S x → S y → S (x - m * y)) (l : ι → E → L)
    (hl : ∀ i x y (m : ℕ), l i (x - m * y) = l i x - m * l i y) (h1 : ∀ i x, S x → v (l i x) ≤ 1) (B : Finset ι)
    (hB : ∀ i ∈ B, ∃ x, S x ∧ v (l i x) = 1) :
    ∃ y, S y ∧ (∀ i ∈ B, v (l i y) = 1) ∧ ∀ x, S x → ∃ m : ℕ, ∀ i ∈ B, v (l i (x - m * y)) = 1 := by
  classical
  have key : ∀ x y, S x → S y → ∃ m : ℕ, ∀ i, v (l i x) = 1 ∨ v (l i y) = 1 → v (l i (x - m * y)) = 1 := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := equivLeCard (fun i m => v (l i y) = 1 ∧ v (l i x - m * l i y) < 1)
      fun i m m' a a' => mIdentity_10 h a.1 a.2 a'.2
    refine ⟨m, fun i hi => ?_⟩
    rcases (h1 i y hy).eq_or_lt with e | e
    · exact (h1 i _ (hS x y m hx hy)).eq_or_lt.resolve_right fun a => hm i ⟨e, hl i x y m ▸ a⟩
    · have e' := hi.resolve_right e.ne
      rw [hl, v.map_sub_eq_of_lt_left (e' ▸ (mulBoundInProof_403 v m _).trans_lt e), e']
  have : ∃ y, S y ∧ ∀ i ∈ B, v (l i y) = 1 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨0, h0, by simp⟩
    | insert i B _ ih =>
      obtain ⟨y, hy, a⟩ := ih fun k hk => hB k (Finset.mem_insert_of_mem hk)
      obtain ⟨x, hx, b⟩ := hB i (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ := key x y hx hy
      exact ⟨_, hS x y m hx hy, fun k hk => hm k ((Finset.mem_insert.1 hk).imp (fun e : k = i => e ▸ b) (a k))⟩
  obtain ⟨y, hy, a⟩ := this
  exact ⟨y, hy, a, fun x hx => (key x y hx hy).imp fun m hm i hi => hm i (.inr (a i hi))⟩

section hAevalIdentityIdentity_8
variable [CharZero L] {σ : Type} {T : σ → L}

theorem subfieldClosure_3 {j : R →+* L} (hj : Function.Injective j) (hm : ∀ x, j x ∈ submoduleMatrix_5 T)
    (hT : ∀ i, T i ∈ Subfield.closure (Set.range j)) : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 T) j := by
  refine ⟨hj, fun x => ⟨⟨_, hm x⟩, rfl⟩, fun b => ?_⟩
  have h1 : (b : L) ∈ Subfield.closure (Set.range j) :=
    (IntermediateField.adjoin_le_iff (T := (Subfield.closure (Set.range j)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q)).2 (Set.range_subset_iff.2 hT) b.2
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h1
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem subfieldClosureSubfield (h : AlgebraicIndependent ℚ T) : ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 T) (mvPolynomialInProof_8 T) :=
  subfieldClosure_3 (injectiveInProof_14 h) (aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem T)) fun i => Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

theorem valuationInProof_10 (h : AlgebraicIndependent ℚ T) {i : σ} {O : ValuationSubring L} (hO : Over (mvPolynomialInProof_8 T) (MvPolynomial.X i) O) :
    ValuationAlgebraMapNatTraceDualData O.valuation (⟨T i, intermediateFieldSubsetAdjoinMem T i⟩ : submoduleMatrix_5 T) :=
  hO.metricStrictBound (subfieldClosureSubfield h) MvPolynomial.X_prime (fun n hn d => by
    have := map_dvd MvPolynomial.constantCoeff d
    simp at this; exact hn this) (by simp)

theorem haveIIsAlgebraicField_2 : BasisIntermediateFieldCondition := by
  intro n L _ _ _ T hT O a hO h0
  haveI := hT.isAlgebraic_field
  exact (valuationInProof_10 hT.1 hO).valuationIdentity (Algebra.IsIntegral.isIntegral a) h0

theorem Over.subringInProof_15 {O : ValuationSubring L} {π : MvPolynomial σ ℤ} (hO : Over (mvPolynomialInProof_8 T) π O) {a : L} (h : a ∈ subringInProof_15 T) :
    a ∈ O := (isIntegralIffPolynomial _).1 (subringIffIsIntegralElem.1 h) O fun x => (hO x).1

def submoduleInProof_2 (E : IntermediateField K L) (g : L ≃ₐ[K] L) : E →ₐ[K] L := (g : L →ₐ[K] L).comp E.val

theorem subringMembership_25 [IsAlgClosed L] [Algebra.IsAlgebraic (submoduleMatrix_5 T) L] {E : IntermediateField (submoduleMatrix_5 T) L} (ι : E →ₐ[submoduleMatrix_5 T] L)
    {a : E} (h : (a : L) ∈ subringInProof_15 T) : ι a ∈ subringInProof_15 T := by
  obtain ⟨g, hg⟩ := existsHaveINormal E ι
  rw [← hg]; exact subringMembership_9 (g : L →+* L) (commutesSubgroupEquivEq g) h

theorem hOHaveI : CharZeroIsAlgClosedCondition_47 := by
  intro n L _ _ _ T hT O O' intermediateFieldInProof_13 _ hO hO'
  classical
  haveI := hT.isAlgebraic_field
  have d := valuationInProof_10 hT.1 hO
  have d' := valuationInProof_10 hT.1 hO'
  by_contra hn
  have : ∀ ι : intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L, ∃ s : intermediateFieldInProof_13, (∀ σ : intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : intermediateFieldInProof_13, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : intermediateFieldInProof_13, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.comapSubmodule ι).oneBound_124 (d'.comapSubmodule intermediateFieldInProof_13.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := subStrictBound_3 (K := submoduleMatrix_5 T) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact oneBound_41 _ m)
    have e : (((a - m)⁻¹ : intermediateFieldInProof_13) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (oneBound_41 _ m))
  choose s s1 s2 s3Impl using this
  let x : intermediateFieldInProof_13 := ∏ i, s i
  set N := (minpoly (submoduleMatrix_5 T) (x : L)).natDegree
  have h1 : (x : L) ^ N / T 0 ∈ O' := aMemO_7 (K := submoduleMatrix_5 T) O' fun i =>
    hO.statement_eq_proof_type (subfieldClosureSubfield hT.1) MvPolynomial.X_prime hO' (rangeNonneg O.toSubring (fun g => by
      have l : O.valuation (submoduleInProof_2 intermediateFieldInProof_13 g x) < 1 := by
        simp only [x, map_prod]; exact prodLtOne (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have l2Impl := d.derivIdealSheafIterate_pow_le (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, commutesSubgroupEquivEq, map_div₀, map_pow]
      exact div_le_one_of_le₀ l2Impl zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => s3Impl i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (show 0 < O'.valuation (T 0) from d'.aIdentity)] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem haveIIsAlgebraicField : CharZeroIsAlgClosedCondition_15 := by
  intro n L _ _ _ T hT O intermediateFieldInProof_13 _ 𝔪 f k hIdealDivisibility hO hf h
  classical
  haveI := hT.isAlgebraic_field
  have d := valuationInProof_10 hT.1 hO
  have : ∀ ι : intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L, ∃ (α : intermediateFieldInProof_13) (h : (α : L) ∈ subringInProof_15 T), ⟨α, h⟩ ∉ 𝔪 ∧ ι α * ι f ∈ O := fun ι => by
    by_cases hι : ι f ∈ O
    · exact ⟨1, one_mem _, (Ideal.ne_top_iff_one _).1 hIdealDivisibility.ne_top, by simpa using hι⟩
    have := mt (h ι) hι
    simp only [not_forall] at this
    obtain ⟨b, hb, l, hm⟩ := this
    set N := (minpoly (submoduleMatrix_5 T) (ι b)).natDegree
    refine ⟨b ^ (N * k), pow_mem hb _, fun e => hm (hIdealDivisibility.mem_of_pow_mem (N * k) e), ?_⟩
    have l2Impl := d.derivIdealSheafIterate_pow_le (Algebra.IsIntegral.isIntegral _) l le_rfl
    obtain ⟨g, hg⟩ := existsHaveINormal intermediateFieldInProof_13 ι
    have h3 := (O.valuation_le_one_iff _).2 (hO.subringInProof_15 (subringMembership_9 (g : L →+* L) (commutesSubgroupEquivEq g) hf))
    rw [RingHom.coe_coe, map_mul, map_pow, commutesSubgroupEquivEq, hg, map_mul, map_pow] at h3
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_pow, pow_mul]
    exact (mul_le_mul' (pow_le_pow_left' l2Impl k) le_rfl).trans h3
  choose α a1 a2 a3 using this
  have hα : ((∏ i, α i : intermediateFieldInProof_13) : L) ∈ subringInProof_15 T := by rw [IntermediateField.coe_prod]; exact prod_mem fun i _ => a1 i
  refine ⟨∏ i, α i, hα, fun e => ?_, subringIffIsIntegralElem.2 ((subfieldClosureSubfield hT.1).bMemO (MvPolynomial.X 0) k ?_ fun π hπ natDegreeBound =>
    ⟨O, hO.elimInProof MvPolynomial.X_prime hπ natDegreeBound, fun g => ?_⟩)⟩
  · have e' : (⟨_, hα⟩ : subringInProof_15 T) = ∏ i, ⟨α i, a1 i⟩ := Subtype.ext (by simp)
    rw [e'] at e
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact a2 i hi
  · rw [← subringIffIsIntegralElem, aevalIdentity_32, MvPolynomial.aeval_X, mul_left_comm]; exact mul_mem hα hf
  · change submoduleInProof_2 intermediateFieldInProof_13 g ((∏ i, α i) * f) ∈ O
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (submoduleInProof_2 intermediateFieldInProof_13 g)), mul_assoc, map_mul, map_mul, map_prod]
    exact mul_mem (prod_mem fun i _ => hO.subringInProof_15 (subringMembership_25 _ (a1 i))) (a3 _)
end hAevalIdentityIdentity_8

end SiegelModularVarieties.IntegralClosureBounds
