import Mathlib
import P.TranscendenceValuations.UltraproductPlaces.HomogeneousComponentLocalSubring
import P.TranscendenceValuations.UltraproductPlaces.RatFuncMulLtOneOfLtOfLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights
noncomputable section

section inlEqMvPolynomial
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem valueGroupIdentity_8 [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (totalDegreeEqAeval a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ valuationSubringOver k a r) ∧ adjoin k (totalDegreeEqAeval q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O (q ∘ Sum.inl) = valueGroupInProof O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ valuationSubringOver k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  ValuationHeightToolkit.SubSubmoduleCondition.inlEqMvPolynomial a ha

theorem comapIffValuation_35 (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero f).symm
  · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have h1 : ∀ (A : ValuationSubring Ω) (x y : Ω), y ≠ 0 →
        (A.valuation x ≤ A.valuation y ↔ x / y ∈ A) := by
      intro A x y hy
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have hNeInProof : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 hNeInProof
          | exact pos_iff_ne_zero.2 hNeInProof
          | exact lt_of_le_of_ne zero_le' (Ne.symm hNeInProof)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem overComap_2 (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem comapEqValueGroup {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = valueGroupInProof (O.comap f) x ∧ O.valuation (f e) = valueGroupInProof O (f ∘ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_, ?_⟩
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero]
      exact le_antisymm zero_le' bot_le
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero, map_zero]
      exact le_antisymm zero_le' bot_le
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
        (fun i => (O.comap f).valuation (x i))
    refine ⟨x j, hj.symm, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => O.valuation ((f ∘ x) i)) (Finset.mem_univ j)
    · apply Finset.sup_le
      intro i _
      have hle : (O.comap f).valuation (x i) ≤ (O.comap f).valuation (x j) := by
        rw [← hj]
        exact Finset.le_sup (f := fun i => (O.comap f).valuation (x i)) (Finset.mem_univ i)
      exact (comapIffValuation_35 f O _ _).1 hle

theorem valuationLeValueGroup_5 {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ valueGroupInProof (O.comap f) a ^ r) : O.valuation (f x) ≤ valueGroupInProof O (f ∘ a) ^ r := by
  obtain ⟨e, he, heImpl⟩ := comapEqValueGroup f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← heImpl, ← map_pow O.valuation, ← map_pow f]
  exact (comapIffValuation_35 f O _ _).1 hx

theorem valueGroupIdentity_11 {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : valueGroupInProof (O.comap f) q = valueGroupInProof (O.comap f) a ^ r) :
    valueGroupInProof O (f ∘ q) = valueGroupInProof O (f ∘ a) ^ r := by
  obtain ⟨e, he, heImpl⟩ := comapEqValueGroup f O a
  obtain ⟨e2, he2Impl, hExpEqBy⟩ := comapEqValueGroup f O q
  rw [← he, ← he2Impl, ← map_pow (O.comap f).valuation] at h
  rw [← heImpl, ← hExpEqBy, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((comapIffValuation_35 f O _ _).1 h.le) ((comapIffValuation_35 f O _ _).1 h.ge)

theorem valueGroupIdentity_12 {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    valueGroupInProof O (fun i => x i * c) = valueGroupInProof O x * O.valuation c := by
  unfold valueGroupInProof
  simp only [Valuation.map_mul]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Finset.univ_eq_empty, Finset.sup_empty, Finset.sup_empty]
    have hb : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le'
    rw [hb, zero_mul]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have hle := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
      first
        | exact mul_le_mul' hle (le_refl _)
        | exact mul_le_mul_of_nonneg_right hle zero_le'
        | exact mul_le_mul_right hle _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
        (fun i => O.valuation (x i))
      rw [hj]
      exact Finset.le_sup (f := fun i => O.valuation (x i) * O.valuation c) (Finset.mem_univ j)

theorem powMemMul_15 {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O (φ ∘ a) = valueGroupInProof O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ valuationSubringOver k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ valuationSubringOver k a (r * d) := by
  intro O hO
  have hO' := overComap_2 φ O hO
  have hDegreeOfNeZero : q i ∈ valuationSubringOver k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ valueGroupInProof O (φ ∘ a) ^ r :=
    valuationLeValueGroup_5 (φ : Ω →+* Ω) O a r (q i) (hDegreeOfNeZero _ hO')
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (valueGroupInProof O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = valueGroupInProof O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem valueGroupIdentity_7 {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O (φ ∘ a) = valueGroupInProof O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ valuationSubringOver k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    valueGroupInProof O (fun i => φ (q i) * (g ^ r)⁻¹) = valueGroupInProof O q ^ d := by
  have hO' := overComap_2 φ O hO
  have hv' : valueGroupInProof (O.comap (φ : Ω →+* Ω)) q = valueGroupInProof (O.comap (φ : Ω →+* Ω)) a ^ r := powIdentity_183 hq _ hO'
  have hφ : valueGroupInProof O (φ ∘ q) = valueGroupInProof O (φ ∘ a) ^ r := valueGroupIdentity_11 (φ : Ω →+* Ω) O a q r hv'
  have hvImpl : valueGroupInProof O q = valueGroupInProof O a ^ r := powIdentity_183 hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : valueGroupInProof O (fun i => φ (q i) * (g ^ r)⁻¹) = valueGroupInProof O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    valueGroupIdentity_12 O (φ ∘ q) _
  rw [hmul, hφ, h O hO, hvImpl, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem valuationLeValueGroup_3 [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (totalDegreeEqAeval a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O (φ ∘ a) = valueGroupInProof O a ^ d * O.valuation g) :
    ∃ (T : EvenAevalIdentityValuationData k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (totalDegreeEqAeval q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.eNNRealIdentity q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valueGroupInProof O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := valueGroupIdentity_8 (k := k) a ha
  have hvImpl : ∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O q = valueGroupInProof O a ^ r := fun O hO => powIdentity_183 hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (powMemMul_15 φ hg h hq i)
  choose F finiteDimensionalInProof_43 hIdealIdentity_2 using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valueGroupInProof O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [hvImpl O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O (fun i => aeval q (F i)) = valueGroupInProof O q ^ d := by
    intro O hO
    simp only [hIdealIdentity_2]
    exact valueGroupIdentity_7 φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [hIdealIdentity_2, mul_comm]
    have hIdealEqMvPolynomial : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, aevalIdentity_114 hP, hIdealEqMvPolynomial, h0, map_zero, mul_zero]
  refine ⟨twoLePrime_2 q d hd hn F finiteDimensionalInProof_43 hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact aevalIff_46 q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [hIdealIdentity_2 i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end inlEqMvPolynomial

section bijectiveIdentity
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def bindInProof_4 (S : EvenAevalIdentityValuationData k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem aevalIdentity_667 (S : EvenAevalIdentityValuationData k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.eNNRealIdentity^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.eNNRealIdentity y)

theorem bindIsHomogeneous_7 {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem bindIdentity_12 (S : EvenAevalIdentityValuationData k) (b : ℕ) (P : S.R) : bind₁ (bindInProof_4 S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : bindInProof_4 S (b + 1) = fun i => bind₁ S.F (bindInProof_4 S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem bindMembership_13 (S : EvenAevalIdentityValuationData k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem bindMapsLe (S : EvenAevalIdentityValuationData k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ colLeSpan k y) :
    S.I ≤ colLeSpan k (S.eNNRealIdentity y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ colLeSpan k y := hy (S.maps P hP)
  rw [colLeSpan, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem aevalEqPow_7 (S : EvenAevalIdentityValuationData k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (bindInProof_4 S b i)) = S.eNNRealIdentity^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [aevalIdentity_667, aeval_X]

theorem bindIsHomogeneous_2 (S : EvenAevalIdentityValuationData k) (b : ℕ) (i : S.ι) : (bindInProof_4 S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact bindIsHomogeneous_7 S.F S.isHomogeneousInProof _ ih

theorem bindMembership_10 (S : EvenAevalIdentityValuationData k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (bindInProof_4 S b) P ∈ S.I := by
  rw [bindIdentity_12]
  exact bindMembership_13 S b P hP

theorem maxIdentity_281 (S : EvenAevalIdentityValuationData k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ colLeSpan k y) :
    max 1 (valueGroupInProof O fun i => aeval y (bindInProof_4 S b (.inl i))) = max 1 (valueGroupInProof O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (bindInProof_4 S b (.inl i))) = fun i => (S.eNNRealIdentity^[b] y) (.inl i) := by
    funext i
    exact congrFun (aevalEqPow_7 S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.eNNRealIdentity y) (bindMapsLe S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (valueGroupInProof O fun i => S.eNNRealIdentity y (.inl i)) = valueGroupInProof O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def twoLeLeTrans (S : EvenAevalIdentityValuationData k) (b : ℕ) (hb : 0 < b) : EvenAevalIdentityValuationData k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := bindInProof_4 S b
    maps := bindMembership_10 S b
    pole := maxIdentity_281 S b
    isHomogeneousInProof := bindIsHomogeneous_2 S b }

theorem powIdentity_975 (S : EvenAevalIdentityValuationData k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (twoLeLeTrans S b hb).eNNRealIdentity^[j] y = S.eNNRealIdentity^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (twoLeLeTrans S b hb).eNNRealIdentity z = S.eNNRealIdentity^[b] z := fun z => aevalEqPow_7 S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (twoLeLeTrans S b hb).eNNRealIdentity^[j] ((twoLeLeTrans S b hb).eNNRealIdentity y) = _
    rw [ih ((twoLeLeTrans S b hb).eNNRealIdentity y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def quotInProof (S : EvenAevalIdentityValuationData k) (b : ℕ) (hb : 0 < b) (Q : Quot (twoLeLeTrans S b hb)) : Quot S where
  T := Q.T
  b := b * Q.b
  m := Q.m
  b_pos := Nat.mul_pos hb Q.b_pos
  deg := by rw [Q.deg, pow_mul]; rfl
  dim := Q.dim
  D := Q.D
  prime := Q.prime
  left := Q.left
  right := Q.right
  scale := Q.scale
  trdeg := Q.trdeg
  step := fun Ω' _ _ y q h => by
    rw [← powIdentity_975 S b hb]
    exact Q.step Ω' y q h
  gEqInl := fun Ω' _ _ _ y q hy h => by
    rw [← powIdentity_975 S b hb] at h
    exact Q.gEqInl Ω' y q hy h
  fibre := Q.fibre

end bijectiveIdentity

end
end ValuationHeightToolkit
