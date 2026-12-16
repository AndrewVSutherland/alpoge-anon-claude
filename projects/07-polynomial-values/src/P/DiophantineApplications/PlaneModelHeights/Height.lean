module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition3

@[expose] public section

noncomputable section
namespace Corollaries.Curves.CardAddLePowAddPowLeTheory
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Finset

section LamInsertRangeParData
variable {F L : Type} [Field F] [Field L]
open Height

inductive LamInsertRangeParData (z : PointImpl L F) (gen : ℕ → Set L) : ℕ → ℕ → L → Prop
  | gen {k : ℕ} {a : L} : a ∈ gen k → LamInsertRangeParData z gen k 1 a
  | nat (k c : ℕ) : LamInsertRangeParData z gen k (c + 1) (c : L)
  | add {k n m : ℕ} {a b : L} : LamInsertRangeParData z gen k n a → LamInsertRangeParData z gen k m b →
      LamInsertRangeParData z gen k (n + m + 1) (a + b)
  | mul {k n m : ℕ} {a b : L} : LamInsertRangeParData z gen k n a → LamInsertRangeParData z gen k m b →
      LamInsertRangeParData z gen k (n + m) (a * b)
  | neg {k n : ℕ} {a : L} : LamInsertRangeParData z gen k n a → LamInsertRangeParData z gen k n (-a)
  | inv {k n : ℕ} {a : L} : LamInsertRangeParData z gen k n a → z.val a ≠ 0 → LamInsertRangeParData z gen k (2 * n) a⁻¹
  | mono {k k' n n' : ℕ} {a : L} : LamInsertRangeParData z gen k n a → k ≤ k' → n ≤ n' →
      LamInsertRangeParData z gen k' n' a

variable {z : PointImpl L F} {gen : ℕ → Set L} {k n : ℕ} {a : L}

lemma LamInsertRangeParData.aIdentity (h : LamInsertRangeParData z gen k n a) : 1 ≤ n := by
  induction h <;> omega

lemma genInProof_11 (hn : 1 ≤ n) : LamInsertRangeParData z gen k n 0 := by
  have h := (LamInsertRangeParData.nat (z := z) (gen := gen) k 0).mono le_rfl (by omega : 0 + 1 ≤ n)
  simpa using h

lemma genInProof_9 (hn : 2 ≤ n) : LamInsertRangeParData z gen k n 1 := by
  have h := (LamInsertRangeParData.nat (z := z) (gen := gen) k 1).mono le_rfl (by omega : 1 + 1 ≤ n)
  simpa using h

lemma genMembership_6 {ι : Type} (s : Finset ι) (f : ι → L) {N : ℕ}
    (hf : ∀ i ∈ s, LamInsertRangeParData z gen k n (f i)) (hs : #s ≤ N) :
    LamInsertRangeParData z gen k (N * (n + 1) + 1) (∑ i ∈ s, f i) := by
  classical
  have key : LamInsertRangeParData z gen k (#s * (n + 1) + 1) (∑ i ∈ s, f i) := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simpa using genInProof_11 (z := z) (gen := gen) (k := k) (n := 1) le_rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have h := LamInsertRangeParData.add (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      exact h.mono le_rfl (by ring_nf; omega)
  exact key.mono le_rfl (by nlinarith)

lemma genMembership_5 {ι : Type} (s : Finset ι) (f : ι → L) {N : ℕ}
    (hf : ∀ i ∈ s, LamInsertRangeParData z gen k n (f i)) (hs : #s ≤ N) :
    LamInsertRangeParData z gen k (N * n + 2) (∏ i ∈ s, f i) := by
  classical
  have key : LamInsertRangeParData z gen k (#s * n + 2) (∏ i ∈ s, f i) := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simpa using genInProof_9 (z := z) (gen := gen) (k := k) (n := 2) le_rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have h := LamInsertRangeParData.mul (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      exact h.mono le_rfl (by ring_nf; omega)
  exact key.mono le_rfl (by nlinarith)

lemma genInProof_14 (h : LamInsertRangeParData z gen k n a) {i N : ℕ} (hi : i ≤ N) :
    LamInsertRangeParData z gen k (N * n + 2) (a ^ i) := by
  have := genMembership_5 (Finset.range i) (fun _ => a) (fun _ _ => h) (N := N) (by simpa using hi)
  simpa [Finset.prod_const] using this

lemma genFactorial_2 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) {N : ℕ}
    (hA : ∀ i j, LamInsertRangeParData z gen k n (A i j)) (hN : Fintype.card ι ≤ N) :
    LamInsertRangeParData z gen k (N.factorial * (N * n + 3) + 1) A.det := by
  rw [Matrix.det_apply']
  have htermImpl : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)), LamInsertRangeParData z gen k (N * n + 2)
      (((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, A (σ i) i) := by
    intro σ _
    have hp := genMembership_5 Finset.univ (fun i => A (σ i) i) (fun i _ => hA (σ i) i)
      (by simpa using hN)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa [h] using hp
    · simpa [h] using hp.neg
  have := genMembership_6 _ _ htermImpl
    (N := N.factorial) (by simpa [Fintype.card_perm] using Nat.factorial_le hN)
  exact this

lemma addLeLog_5 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have mapDomainEqDegree : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma mulLeAdd_5 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) hF.le

lemma valueNonneg_18 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  exact div_nonneg (zero_le_logHeight₁ x) hF.le

lemma logBound_10 {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => simp [ht, logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : E) = 0 := by simp [ht, logHeight₁_one]
    have h := addLeLog_5 (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma pointEq {b : L} (h : b ∈ z.A) : z.val b = z.φ ⟨b, h⟩ := by
  unfold PointImpl.val
  simp [h]

lemma LamInsertRangeParData.heightImpl [NumberField F] {K₀ : ℕ} {c : ℝ}
    (hgen : ∀ k ≤ K₀, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hc : 1 ≤ c)
    (h : LamInsertRangeParData z gen k n a) (hk : k ≤ K₀) : a ∈ z.A ∧ ht (z.val a) ≤ n * c := by
  have hl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  induction h with
  | gen ha =>
    obtain ⟨h1, h2⟩ := hgen _ hk _ ha
    exact ⟨h1, by simpa using h2⟩
  | nat k c' =>
    have hm : ((c' : ℕ) : L) ∈ z.A := natCast_mem z.A c'
    refine ⟨hm, ?_⟩
    have he : (⟨(c' : L), hm⟩ : z.A) = (c' : z.A) := Subtype.ext (by simp)
    rw [pointEq hm, he, map_natCast]
    have := logBound_10 (E := F) c'
    push_cast
    nlinarith
  | @add k n m b b' h1 h2 ih1 ih2 =>
    obtain ⟨m1, b1Impl⟩ := ih1 hk
    obtain ⟨prodEqMul, b2Impl⟩ := ih2 hk
    have hm := add_mem m1 prodEqMul
    refine ⟨hm, ?_⟩
    have he : z.val (b + b') = z.val b + z.val b' := by
      rw [pointEq hm, pointEq m1, pointEq prodEqMul, ← map_add]
      rfl
    rw [he]
    have := addLeLog_5 (z.val b) (z.val b')
    push_cast
    nlinarith
  | @mul k n m b b' h1 h2 ih1 ih2 =>
    obtain ⟨m1, b1Impl⟩ := ih1 hk
    obtain ⟨prodEqMul, b2Impl⟩ := ih2 hk
    have hm := mul_mem m1 prodEqMul
    refine ⟨hm, ?_⟩
    have he : z.val (b * b') = z.val b * z.val b' := by
      rw [pointEq hm, pointEq m1, pointEq prodEqMul, ← map_mul]
      rfl
    rw [he]
    have := mulLeAdd_5 (z.val b) (z.val b')
    push_cast
    nlinarith
  | @neg k n b h1 ih1 =>
    obtain ⟨m1, b1Impl⟩ := ih1 hk
    have hm := neg_mem m1
    refine ⟨hm, ?_⟩
    have he : z.val (-b) = -z.val b := by
      rw [pointEq hm, pointEq m1, ← map_neg]
      rfl
    rw [he]
    unfold ht at b1Impl ⊢
    rwa [logHeight₁_neg]
  | @inv k n b h1 hvImpl ih1 =>
    obtain ⟨m1, b1Impl⟩ := ih1 hk
    have hm := hinv b m1 hvImpl
    refine ⟨hm, ?_⟩
    have hb : b ≠ 0 := by
      rintro rfl
      apply hvImpl
      rw [pointEq m1]
      exact map_zero z.φ
    have he : z.val b⁻¹ = (z.val b)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [pointEq hm, pointEq m1, ← map_mul]
      have : (⟨b⁻¹, hm⟩ * ⟨b, m1⟩ : z.A) = 1 := Subtype.ext (by simp [hb])
      rw [this, map_one]
    rw [he]
    have hi : ht (z.val b)⁻¹ = ht (z.val b) := by unfold ht; rw [logHeight₁_inv]
    rw [hi]
    have := valueNonneg_18 (z.val b)
    push_cast
    nlinarith
  | @mono k k' n n' b h1 hk1Impl hn1 ih1 =>
    obtain ⟨m1, b1Impl⟩ := ih1 (hk1Impl.trans hk)
    refine ⟨m1, b1Impl.trans ?_⟩
    have : (n : ℝ) ≤ n' := by exact_mod_cast hn1
    nlinarith

lemma LamInsertRangeParData.tendstoBound [Algebra F L] (d : Derivation F L L)
    (hd : ∀ k, ∀ a ∈ gen k, LamInsertRangeParData z gen (k + 1) 2 (d a)) (h : LamInsertRangeParData z gen k n a) :
    LamInsertRangeParData z gen (k + 1) (2 * n ^ 3) (d a) := by
  induction h with
  | gen ha => simpa using hd _ _ ha
  | nat k c =>
    rw [Derivation.map_natCast]
    exact genInProof_11 (by have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega); omega)
  | @add k n m b b' h1 h2 ih1 ih2 =>
    rw [map_add]
    refine (ih1.add ih2).mono le_rfl ?_
    have e1 := pow_add_pow_le (Nat.zero_le n) (Nat.zero_le m) (by norm_num : (3 : ℕ) ≠ 0)
    have e2 := pow_add_pow_le (Nat.zero_le (n + m)) (Nat.zero_le 1) (by norm_num : (3 : ℕ) ≠ 0)
    simp only [one_pow] at e2
    omega
  | @mul k n m b b' h1 h2 ih1 ih2 =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have p1 := h1.aIdentity
    have p2 := h2.aIdentity
    have e := ((h1.mono (Nat.le_succ k) le_rfl).mul ih2).add
      ((h2.mono (Nat.le_succ k) le_rfl).mul ih1)
    refine e.mono le_rfl ?_
    nlinarith [mul_pos (show 0 < n by omega) (show 0 < m by omega)]
  | neg h1 ih1 =>
    rw [map_neg]
    exact ih1.neg
  | @inv k n b h1 hvImpl ih1 =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, sq]
    have p1 := h1.aIdentity
    have hi := (LamInsertRangeParData.inv h1 hvImpl).mono (Nat.le_succ k) le_rfl
    have e := ((hi.mul hi).mul ih1).neg
    refine e.mono le_rfl ?_
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    rw [show (2 * n) ^ 3 = 8 * n ^ 3 by ring]
    omega
  | mono h1 hk1Impl hn1 ih1 =>
    exact ih1.mono (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn1 3))

end LamInsertRangeParData

section SubgroupCoreConditionCondition
variable {F L : Type} [Field F] [Field L] {σ : Type}

def SupportGenCondition (z : PointImpl L F) (gen : ℕ → Set L) (k n s : ℕ) (p : MvPolynomial σ L) :
    Prop :=
  #p.support ≤ s ∧ ∀ β, LamInsertRangeParData z gen k n (p.coeff β)

variable {z : PointImpl L F} {gen : ℕ → Set L} {k n m s t : ℕ} {p q : MvPolynomial σ L}

open scoped Pointwise

lemma SupportGenCondition.mono {k' n' s' : ℕ} (h : SupportGenCondition z gen k n s p) (hk : k ≤ k')
    (hn : n ≤ n') (hs : s ≤ s') : SupportGenCondition z gen k' n' s' p :=
  ⟨h.1.trans hs, fun β => (h.2 β).mono hk hn⟩

lemma supportEqCoeff_10 {R : Type} [CommSemiring R] (p : MvPolynomial σ L)
    (φ : L → R) (h0 : φ 0 = 0) (β : σ →₀ ℕ) :
    (∑ γ ∈ p.support, MvPolynomial.monomial γ (φ (p.coeff γ))).coeff β = φ (p.coeff β) := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, h0]

lemma supportEqCoeff (p : MvPolynomial σ L) (φ : L → L) (h0 : φ 0 = 0)
    (β : σ →₀ ℕ) :
    (∑ γ ∈ p.support, MvPolynomial.monomial γ (φ (p.coeff γ))).coeff β = φ (p.coeff β) :=
  supportEqCoeff_10 p φ h0 β

lemma coeffIdentity_161 {A : Type} (z : PointImpl L F) (H : MvPolynomial A L) (β : A →₀ ℕ) :
    (onePointZMod_6 z H).coeff β = z.val (H.coeff β) := by
  have h0 : z.val 0 = 0 := by
    unfold PointImpl.val
    split_ifs with h
    · exact map_zero z.φ
    · rfl
  exact supportEqCoeff_10 H z.val h0 β

lemma genMvPolynomial_2 {c : L} (h : LamInsertRangeParData z gen k n c) :
    SupportGenCondition z gen k n 1 (MvPolynomial.C c : MvPolynomial σ L) := by
  classical
  refine ⟨?_, fun β => ?_⟩
  · calc #(MvPolynomial.C c : MvPolynomial σ L).support ≤ #({0} : Finset (σ →₀ ℕ)) := by
          apply Finset.card_le_card
          rw [MvPolynomial.C_apply]
          exact MvPolynomial.support_monomial_subset
      _ = 1 := Finset.card_singleton _
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact h
    · exact genInProof_11 h.aIdentity

lemma SupportGenCondition.genMvPolynomial (h : SupportGenCondition z gen k n s p) (a : σ) :
    SupportGenCondition z gen k n s (MvPolynomial.X a * p) := by
  classical
  refine ⟨?_, fun β => ?_⟩
  · calc #(MvPolynomial.X a * p).support
          ≤ #((MvPolynomial.X a : MvPolynomial σ L).support + p.support) :=
          Finset.card_le_card (MvPolynomial.support_mul _ _)
      _ ≤ #(MvPolynomial.X a : MvPolynomial σ L).support * #p.support := Finset.card_add_le
      _ = #p.support := by rw [MvPolynomial.support_X, Finset.card_singleton, one_mul]
      _ ≤ s := h.1
  · rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · exact h.2 _
    · exact genInProof_11 (h.2 0).aIdentity

lemma SupportGenCondition.genMemSupport {k' n' : ℕ} (h : SupportGenCondition z gen k n s p) (φ : L → L)
    (h0 : φ 0 = 0) (hφ : ∀ x, LamInsertRangeParData z gen k n x → LamInsertRangeParData z gen k' n' (φ x)) :
    SupportGenCondition z gen k' n' s (∑ γ ∈ p.support, MvPolynomial.monomial γ (φ (p.coeff γ))) := by
  refine ⟨(Finset.card_le_card ?_).trans h.1, fun β => ?_⟩
  · intro β hβ
    rw [MvPolynomial.mem_support_iff, supportEqCoeff p φ h0] at hβ
    rw [MvPolynomial.mem_support_iff]
    intro hc
    exact hβ (by rw [hc, h0])
  · rw [supportEqCoeff p φ h0]
    exact hφ _ (h.2 β)

lemma genMembership_8 {ι : Type} (u : Finset ι) (f : ι → MvPolynomial σ L) {N : ℕ}
    (hf : ∀ i ∈ u, SupportGenCondition z gen k n s (f i)) (hu : #u ≤ N) :
    SupportGenCondition z gen k (N * (n + 1) + 1) (N * s) (∑ i ∈ u, f i) := by
  classical
  refine ⟨?_, fun β => ?_⟩
  · calc #(∑ i ∈ u, f i).support ≤ #(u.biUnion fun i => (f i).support) :=
          Finset.card_le_card MvPolynomial.support_sum
      _ ≤ ∑ i ∈ u, #(f i).support := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ u, s := Finset.sum_le_sum fun i hi => (hf i hi).1
      _ = #u * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * s := Nat.mul_le_mul_right _ hu
  · rw [MvPolynomial.coeff_sum]
    exact genMembership_6 u _ (fun i hi => (hf i hi).2 β) hu

lemma SupportGenCondition.mul (hp : SupportGenCondition z gen k n s p) (hq : SupportGenCondition z gen k m t q)
    (hn : 1 ≤ n) :
    SupportGenCondition z gen k (s * (n + m + 1) + 1) (s * t) (p * q) := by
  classical
  refine ⟨?_, fun β => ?_⟩
  · calc #(p * q).support ≤ #(p.support + q.support) :=
          Finset.card_le_card (MvPolynomial.support_mul _ _)
      _ ≤ #p.support * #q.support := Finset.card_add_le
      _ ≤ s * t := Nat.mul_le_mul hp.1 hq.1
  · have hpq : p * q = ∑ γ ∈ p.support, MvPolynomial.monomial γ (p.coeff γ) * q := by
      conv_lhs => rw [p.as_sum]
      rw [Finset.sum_mul]
    rw [hpq, MvPolynomial.coeff_sum]
    refine genMembership_6 _ _ (fun γ _ => ?_) hp.1
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs
    · exact LamInsertRangeParData.mul (hp.2 γ) (hq.2 _)
    · exact genInProof_11 (by omega)

lemma SupportGenCondition.smul {c : L} (hc : LamInsertRangeParData z gen k m c) (hp : SupportGenCondition z gen k n s p) :
    SupportGenCondition z gen k (m + n) s (c • p) := by
  refine ⟨(Finset.card_le_card MvPolynomial.support_smul).trans hp.1, fun β => ?_⟩
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact LamInsertRangeParData.mul hc (hp.2 β)

lemma SupportGenCondition.existsCharZeroIsAlgClosed (hp : SupportGenCondition z gen k n s p) : SupportGenCondition z gen k n s (-p) := by
  refine ⟨by rw [MvPolynomial.support_neg]; exact hp.1, fun β => ?_⟩
  rw [MvPolynomial.coeff_neg]
  exact LamInsertRangeParData.neg (hp.2 β)

lemma genMembership_12 {ι : Type} (u : Finset ι)
    (f : ι → MvPolynomial σ L) (hf : ∀ i ∈ u, SupportGenCondition z gen k n s (f i)) (hn : 1 ≤ n) :
    SupportGenCondition z gen k (2 * ((s + 1) * (n + 3)) ^ #u) ((s + 1) ^ #u) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using (genMvPolynomial_2 (σ := σ) (genInProof_9 (z := z) (gen := gen) (k := k) le_rfl))
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hu := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h := (hf a (Finset.mem_insert_self a u)).mul hu hn
    refine h.mono le_rfl ?_ ?_
    · have hY : 1 ≤ ((s + 1) * (n + 3)) ^ #u := Nat.one_le_pow _ _ (by positivity)
      have key : ∀ Y : ℕ, 1 ≤ Y →
          s * (n + 2 * Y + 1) + 1 ≤ 2 * (Y * ((s + 1) * (n + 3))) := by
        intro Y hY
        nlinarith [Nat.mul_le_mul_left (s * n) hY, Nat.mul_le_mul_left s hY,
          Nat.mul_le_mul_left n hY]
      rw [pow_succ]
      exact key _ hY
    · rw [pow_succ]
      nlinarith [Nat.zero_le ((s + 1) ^ #u)]

lemma genFactorial {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ L)) {N : ℕ} (hA : ∀ i j, SupportGenCondition z gen k n s (A i j))
    (hn : 1 ≤ n) (hN : Fintype.card ι ≤ N) :
    SupportGenCondition z gen k (N.factorial * (2 * ((s + 1) * (n + 3)) ^ N + 1) + 1)
      (N.factorial * (s + 1) ^ N) A.det := by
  rw [Matrix.det_apply']
  have hX : 1 ≤ (s + 1) * (n + 3) := by nlinarith
  refine genMembership_8 _ _ (fun τ _ => ?_) ?_
  · have hp := (genMembership_12 Finset.univ (fun i => A (τ i) i) (fun i _ => hA _ _) hn).mono
      le_rfl (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hX hN))
      (Nat.pow_le_pow_right (by omega) hN)
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
    · rw [h]
      simpa using hp
    · rw [h]
      simpa using hp.existsCharZeroIsAlgClosed
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le hN

end SubgroupCoreConditionCondition

end Corollaries.Curves.CardAddLePowAddPowLeTheory
