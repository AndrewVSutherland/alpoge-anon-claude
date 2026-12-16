import P.SiegelThetaBounds.IntegralClosureBounds.IsSaturated

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open MvPolynomial

variable {σ L : Type} [Field L]

theorem aMemO_5 {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem rangeIffIsIntegralElem {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem isIntegralIffPolynomial {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← rangeIffIsIntegralElem, aMemO_5]; simp only [Set.forall_mem_range]

theorem aMemO {T : σ → L} {a : L} : a ∈ subringInProof_15 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [subringInProof_15, aMemO_5]; simp only [Set.forall_mem_range]

theorem aMemO_2 {T : σ → L} {a : L} :
    a ∈ subringInProof_12 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [subringInProof_12, aMemO_5]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem aMembership_6 {T : σ → L} {a : L} (h : a ∈ subringInProof_15 T) : a ∈ subringInProof_12 T := aMemO_2.2 fun O h1 _ => aMemO.1 h O h1
theorem subringMembership_6 (T : σ → L) (i : σ) : T i ∈ subringInProof_15 T := aMemO.2 fun _ h => h i
theorem aMembershipSubringMembershipMem (T : σ → L) (i : σ) : T i ∈ subringInProof_12 T := aMembership_6 (subringMembership_6 T i)
theorem subringMembership_4 (T : σ → L) (q : ℚ) : (q : L) ∈ subringInProof_12 T := aMemO_2.2 fun _ _ h => h q

theorem aevalMemAdjoin {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem aevalIdentity_32 (T : σ → L) (f : MvPolynomial σ ℤ) : mvPolynomialInProof_8 T f = aeval T f := rfl

theorem subringIffIsIntegralElem {T : σ → L} {a : L} : a ∈ subringInProof_15 T ↔ (mvPolynomialInProof_8 T).IsIntegralElem a := by
  rw [aMemO, isIntegralIffPolynomial]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => aevalMemAdjoin O h1 f⟩

theorem aMemO_4 (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (isIntegralIffPolynomial _).1 this O fun x => x.2

theorem aMembership_12 {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  aMemO_5.2 fun O hO => aMemO_4 O hp (fun k => aMemO_5.1 (hc k) O hO) h

theorem subringMembership_9 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ subringInProof_15 T) : g a ∈ subringInProof_15 T :=
  aMemO.2 fun O h1 => ValuationSubring.mem_comap.1 <| aMemO.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem valuationSubringMemComapMem {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ subringInProof_12 T) : g a ∈ subringInProof_12 T :=
  aMemO_2.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| aMemO_2.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem valInProof (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem evalIdentity_13 (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem addNePadicValRat (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [valInProof φ ha, valInProof φ hb, ← map_add]; exact valInProof φ (add_mem ha hb)
theorem algebraMapInProof_2 (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [valInProof φ ha, valInProof φ hb, ← map_mul]; exact valInProof φ (mul_mem ha hb)
theorem valuationBound_11 (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [valInProof φ ha, valInProof φ hb, ← map_sub]; exact valInProof φ (sub_mem ha hb)
theorem mapNegNegMemEq (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [valInProof φ ha, ← map_neg]; exact valInProof φ (neg_mem ha)
theorem valuationEqUnder (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [valInProof φ ha, ← map_pow]; exact valInProof φ (pow_mem ha n)
@[simp] theorem valueEqZero_2 : val φ 0 = 0 := by rw [← map_zero φ]; exact valInProof φ (zero_mem A)
@[simp] theorem valuationEqOne : val φ 1 = 1 := by rw [← map_one φ]; exact valInProof φ (one_mem A)
@[simp] theorem padicValIntIdentity (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact valInProof φ (intCast_mem A n)
@[simp] theorem padicValNatIdentity (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact valInProof φ (natCast_mem A n)
theorem algebraMapEqSum {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, addNePadicValRat φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem prodIdentity_4 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, algebraMapInProof_2 φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem mvPolynomialIdentity_3 {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, addNePadicValRat φ (aevalMemAdjoin A hx p) (aevalMemAdjoin A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, algebraMapInProof_2 φ (aevalMemAdjoin A hx p) (hx i), hp]
end val

theorem xLePow {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem cardInProof_3 {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace submoduleInProof_10
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : submoduleInProof_10 f D B) (hD : D ≤ D') (hB : B ≤ B') : submoduleInProof_10 f D' B' :=
  fun t ρ h1 h2 => xLePow (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem valueNonneg_3 (h : submoduleInProof_10 f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : submoduleInProof_10 f D B) (h' : submoduleInProof_10 g D B') : submoduleInProof_10 (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem intermediateFieldGt (h : submoduleInProof_10 f D B) (h' : submoduleInProof_10 g D B') : submoduleInProof_10 (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : submoduleInProof_10 f D B) (h' : submoduleInProof_10 g D' B') : submoduleInProof_10 (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact cardInProof_3 (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : submoduleInProof_10 (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : submoduleInProof_10 (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem ackMembership : submoduleInProof_10 (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : submoduleInProof_10 f D B) (n : ℕ) : submoduleInProof_10 (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using ackMembership
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem mprInProof {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, submoduleInProof_10 (f i) D B) :
    submoduleInProof_10 (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : submoduleInProof_10 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, submoduleInProof_10 (x i) E W) : submoduleInProof_10 (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end submoduleInProof_10

namespace HsImpl
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem aMembership (h : HsImpl T a D B) : a ∈ subringInProof_12 T := aMembership_6 h.1
theorem mono (h : HsImpl T a D B) (hD : D ≤ D') (hB : B ≤ B') : HsImpl T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => xLePow (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : HsImpl T a D B) (h' : HsImpl T b D B') : HsImpl T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [addNePadicValRat φ h.aMembership h'.aMembership, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem intermediateFieldGt (h : HsImpl T a D B) (h' : HsImpl T b D B') : HsImpl T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [valuationBound_11 φ h.aMembership h'.aMembership, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem existsCharZeroIsAlgClosed (h : HsImpl T a D B) : HsImpl T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [mapNegNegMemEq φ h.aMembership, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : HsImpl T a D B) (h' : HsImpl T b D' B') : HsImpl T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [algebraMapInProof_2 φ h.aMembership h'.aMembership]; exact cardInProof_3 (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem ackMembership : HsImpl T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem natAbsMvPolynomial (n : ℤ) : HsImpl T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : HsImpl T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem existsArithmeticAbelianHeights (i : σ) : HsImpl T (T i) 1 1 := ⟨subringMembership_6 T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : HsImpl T a D B) (n : ℕ) : HsImpl T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using ackMembership
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem mprInProof {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, HsImpl T (f i) D B) :
    HsImpl T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [algebraMapEqSum φ s fun i hi => (h i hi).aMembership, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem inlMemInr {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, HsImpl T (f i) D B) :
    HsImpl T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ackMembership
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : submoduleInProof_10 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, HsImpl T (x i) E W) : HsImpl T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨aevalMemAdjoin _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [mvPolynomialIdentity_3 φ fun i => (hx i).aMembership]
    exact this⟩
theorem starRingEndEqPadicAlgCl {f : MvPolynomial σ ℤ} (h : submoduleInProof_10 f D B) : HsImpl T (aeval T f) D B := by
  simpa using comp h le_rfl (existsArithmeticAbelianHeights (T := T))
theorem map (h : HsImpl T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : HsImpl T (g a) D B := by
  refine ⟨subringMembership_9 g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ subringInProof_12 T, val (φ.comp (g.restrict (subringInProof_12 T) (subringInProof_12 T) fun x hx => valuationSubringMemComapMem g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [valInProof _ hb, valInProof _ (valuationSubringMemComapMem g hg hb)]; rfl
  rw [← e a h.aMembership]
  exact h.2 _ ρ h1 fun i => by rw [e _ (aMembershipSubringMembershipMem T i), hg]; exact h2 i
end HsImpl

section
variable [CharZero L] {T : σ → L}
theorem intermediateFieldSubsetAdjoinMem (T : σ → L) (i : σ) : T i ∈ submoduleMatrix_5 T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem commutesSubgroupEquivEq (g : L ≃ₐ[submoduleMatrix_5 T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, intermediateFieldSubsetAdjoinMem T i⟩
theorem HsImpl.subgroupEquiv_2 {a : L} {D : ℕ} {B : ℝ} (h : HsImpl T a D B) (g : L ≃ₐ[submoduleMatrix_5 T] L) : HsImpl T (g a) D B :=
  h.map (g : L →+* L) (commutesSubgroupEquivEq g)
theorem injectiveInProof_14 (h : AlgebraicIndependent ℚ T) : Function.Injective (mvPolynomialInProof_8 T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end SiegelModularVarieties.IntegralClosureBounds
