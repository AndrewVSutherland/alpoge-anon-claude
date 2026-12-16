import P.DiophantineApplications.DirectionalValuations.ToAddOfLex

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

theorem xEqMultiplicative (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (logLeNatAbs x, -primrecSucc x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold logLeNatAbs primrecSucc
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem multiplicativeEqR_3 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem primrecSuccIdentity_64 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem mulEqPrimrecSucc {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [xEqMultiplicative x hx, xEqMultiplicative y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR_3, primrecSuccIdentity_64]
  exact ⟨trivial, by ring⟩

theorem primrecSuccIff_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  rw [xEqMultiplicative x hx, xEqMultiplicative y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [multiplicativeEqR_3, primrecSuccIdentity_64, neg_le_neg_iff]

theorem primrecSuccIdentity_8 : logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, multiplicativeEqR_3, primrecSuccIdentity_64]
  simp

theorem primrecSuccIdentity_9 : logLeNatAbs 0 = 0 ∧ primrecSucc 0 = 0 := by
  unfold logLeNatAbs primrecSucc
  simp

theorem primrecSuccIff_3 {x : Γ} (hx : x ≠ 0) (h0 : logLeNatAbs x = 0) : x ≤ 1 ↔ 0 ≤ primrecSucc x := by
  rw [primrecSuccIff_4 hx one_ne_zero, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2, h0]
  simp

theorem xEqOne_3 {x : Γ} (hx : x ≠ 0) (h0 : logLeNatAbs x = 0) (h1 : primrecSucc x = 0) : x = 1 := by
  rw [xEqMultiplicative x hx, h0, h1, neg_zero]
  rfl

theorem oneIdentity_102 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem polynomialEqAlgebraMap_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem algebraMapDistinct_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      logLeNatAbs (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem algebraMapStrictBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (algebraMapDistinct_26 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [primrecSuccIff_4 (algebraMapDistinct_26 H a ρ ht).1 (algebraMapDistinct_26 H a ρ hs).1,
    (algebraMapDistinct_26 H a ρ ht).2, (algebraMapDistinct_26 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem padicAlgClIdentity_4 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem denIffLog_2 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem numIffLog (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem xLtNorm (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlpImpl : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hlpImpl).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padicAlgClIdentity_4, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, denIffLog_2 p q x hx]
    exact (div_lt_iff₀ hlpImpl).1 hq1Impl
  · rw [hnorm, numIffLog p q y hy]
    exact (lt_div_iff₀ hlpImpl).1 hq2Impl


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : EtaleCoordinates l D z c) {a ρ : PadicAlgCl p} (h : IntegralIdentityLogCondition c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valueNeZero_175 (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem eqOrNeMapZeroLt {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ logLeNatAbs (H.v a σ k) < logLeNatAbs (H.v a σ g) := by
  rw [← not_le, primrecSuccIff_4 (valueNeZero_175 _ hg) (valueNeZero_175 _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem valuationLtOne_29 (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.algebraicIndependentIdentity a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.algebraicIndependentIdentity a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (valueNeZero_175 _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [eqOrNeMapZeroLt H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ algebraMapStrictBound H.tosubmoduleInProof_22 a ρ (not_le.1 hα))]

include H h in
theorem algebraMapDistinct_4 (α : K) : z - ι α ≠ 0 := fun e => by
  have := valuationLtOne_29 H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem adjoinEqTop (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (prodEqMul : ∀ α : K, M (z - ι α))
    (maxLeMaxRightMap : ∀ x, (∀ b σ, IntegralIdentityLogCondition c b σ → H.v b σ (x - 1) < 1) → M x)
    (modelInProof : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (sizeInProof : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (algebraMapDistinct_4 H h α) ih.1, modelInProof _ _ (algebraMapDistinct_4 H h α) ih.1 (prodEqMul α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [polynomialEqAlgebraMap_2]
    exact modelInProof _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := modelInProof _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (modelInProof _ _ hx hP (maxLeMaxRightMap _ h1) (mp P hP)) (sizeInProof _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def subringInProof_10 (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, IntegralIdentityLogCondition c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem subringInProof_10.depGt {P P' : K → Prop} (h1 : subringInProof_10 c a ρ o P) (h2 : subringInProof_10 c a ρ o P') : subringInProof_10 c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem subringInProof_10.denumerableIdentity {P : K → Prop} (h1 : subringInProof_10 c a ρ o P) :
    ∃ σ, IntegralIdentityLogCondition c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have tendstoGtAtTop : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [tendstoGtAtTop, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := xLtNorm p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self tendstoGtAtTop e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have l2Impl := Real.log_lt_log q0 s1.1
    rw [Real.log_div tendstoGtAtTop.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
    have ad : IntegralIdentityLogCondition c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := xLtNorm p _ _ tendstoGtAtTop (lt_min h.2.2.1 (lt_mul_of_one_lt_right tendstoGtAtTop e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log tendstoGtAtTop s1
    have l2Impl := Real.log_lt_log (tendstoGtAtTop.trans s1) s2.2
    rw [Real.log_mul tendstoGtAtTop.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
    have ad : IntegralIdentityLogCondition c a σ := ⟨h.1, norm_pos_iff.1 (tendstoGtAtTop.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def submoduleInProof_25 (g : F) (n : ℤ) : Prop := subringInProof_10 c a ρ o fun σ =>
  logLeNatAbs (H.v a σ g) = logLeNatAbs (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem mulEqAdd_3 {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : submoduleInProof_25 H a ρ o x m) (h2 : submoduleInProof_25 H a ρ o y n) :
    submoduleInProof_25 H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.depGt h2
  refine ⟨ε, e, fun σ s1 s2 s3Impl => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 s3Impl
  rw [map_mul, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).1, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).1, e1, e2]
  push_cast; ring

theorem mulBoundInvNeZeroEq (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : logLeNatAbs (v x⁻¹) = -logLeNatAbs (v x) ∧ primrecSucc (v x⁻¹) = -primrecSucc (v x) := by
  have := mulEqPrimrecSucc (valueNeZero_175 v hx) (valueNeZero_175 v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem submoduleInProof_136 (t : K) : submoduleInProof_25 H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem idealEqZero_4 {x : F} (hx : ∀ b σ, IntegralIdentityLogCondition c b σ → H.v b σ (x - 1) < 1) : submoduleInProof_25 H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [oneIdentity_102 _ (hx a σ s), oneIdentity_102 _ (hx a ρ h)]⟩

include h in
theorem submoduleLtNorm (α : K) : submoduleInProof_25 H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have tendstoGtAtTop : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 s3Impl => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) tendstoGtAtTop e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [valuationLtOne_29 H s1, valuationLtOne_29 H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at s3Impl ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have l2Impl := Real.log_lt_log s0 t'
        have expLeNorm := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at s3Impl
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log tendstoGtAtTop s2
    rw [abs_of_pos (by linarith)] at s3Impl ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have l2Impl := Real.log_le_log (tendstoGtAtTop.trans t') t''
        have expLeNorm := Real.log_lt_log tendstoGtAtTop t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (tendstoGtAtTop.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at s3Impl
        linarith
      simp [t, this]

include h in
theorem existsSubmodule_51 (g : F) (hg : g ≠ 0) : ∃ n, submoduleInProof_25 H a ρ o g n := by
  refine adjoinEqTop H h (fun g => ∃ n, submoduleInProof_25 H a ρ o g n) (fun t _ => ⟨_, submoduleInProof_136 H o t⟩) (fun α => ⟨_, submoduleLtNorm H h o α⟩)
    (fun x hx => ⟨_, idealEqZero_4 H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, mulEqAdd_3 H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 s3Impl => ?_⟩
  beta_reduce
  rw [(mulBoundInvNeZeroEq _ hx).1, (mulBoundInvNeZeroEq _ hx).1, h1 σ s1 s2 s3Impl]
  push_cast; ring

def subInProof_11 (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (logLeNatAbs (H.v a ρ g), -(existsSubmodule_51 H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccEqN {g : F} (hg : g ≠ 0) : subInProof_11 H h o g ≠ 0 ∧ logLeNatAbs (subInProof_11 H h o g) = logLeNatAbs (H.v a ρ g) ∧
    submoduleInProof_25 H a ρ o g (primrecSucc (subInProof_11 H h o g)) ∧ ∀ n, submoduleInProof_25 H a ρ o g n → primrecSucc (subInProof_11 H h o g) = n := by
  have s := (existsSubmodule_51 H h o g hg).choose_spec
  rw [subInProof_11, dif_neg hg, multiplicativeEqR_3, primrecSuccIdentity_64, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.depGt hn).denumerableIdentity h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem subringLog {g k : F} (hlt : subInProof_11 H h o k < subInProof_11 H h o g) : subringInProof_10 c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, subInProof_11] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (valueNeZero_175 _ hg)⟩
  obtain ⟨g0Impl, g1, g2, -⟩ := primrecSuccEqN H h o hg
  obtain ⟨mvPolynomialInProof, k1Impl, k2Impl, -⟩ := primrecSuccEqN H h o hk
  rw [← not_le, primrecSuccIff_4 g0Impl mvPolynomialInProof, g1, k1Impl, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.depGt k2Impl
  set N : ℝ := (primrecSucc (subInProof_11 H h o g) : ℝ) - primrecSucc (subInProof_11 H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((logLeNatAbs (H.v a ρ g) - logLeNatAbs (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 s3Impl s4Impl => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (s3Impl.trans_le (min_le_left _ _))
    have cardGt := (lt_div_iff₀ (by positivity)).1 (s3Impl.trans_le (min_le_right _ _))
    rw [eqOrNeMapZeroLt H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 s3Impl s4Impl => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 s3Impl
    have : (primrecSucc (subInProof_11 H h o g) : ℝ) < primrecSucc (subInProof_11 H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [eqOrNeMapZeroLt H hk hg, e1, e2, t]
    nlinarith

theorem maxBound_168 {x y k : F} (hvImpl : ∀ σ, IntegralIdentityLogCondition c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    subInProof_11 H h o k ≤ max (subInProof_11 H h o x) (subInProof_11 H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((subringLog H h o hn.1).depGt (subringLog H h o hn.2)).denumerableIdentity h
  exact absurd (hvImpl σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def subInProof_6 : Valuation F Γ where
  toFun := subInProof_11 H h o
  map_zero' := dif_pos rfl
  map_one' := xEqOne_3 (primrecSuccEqN H h o one_ne_zero).1 (by rw [(primrecSuccEqN H h o one_ne_zero).2.1, map_one, primrecSuccIdentity_8.1])
    ((primrecSuccEqN H h o one_ne_zero).2.2.2 0 (by simpa using submoduleInProof_136 (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, subInProof_11]
    by_cases hy : y = 0
    · simp [hy, subInProof_11]
    obtain ⟨x0, x1, x2Impl, -⟩ := primrecSuccEqN H h o hx
    obtain ⟨y0Impl, y1Impl, y2, -⟩ := primrecSuccEqN H h o hy
    obtain ⟨mvPolynomialInProof, k1Impl, -, k2Impl⟩ := primrecSuccEqN H h o (mul_ne_zero hx hy)
    rw [xEqMultiplicative _ mvPolynomialInProof, xEqMultiplicative _ (mul_ne_zero x0 y0Impl), (mulEqPrimrecSucc x0 y0Impl).1, (mulEqPrimrecSucc x0 y0Impl).2, k1Impl,
      k2Impl _ (mulEqAdd_3 H o hx hy x2Impl y2), x1, y1Impl, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).1]
  map_add_le_max' x y := maxBound_168 H h o fun σ _ => Valuation.map_add _ _ _

theorem mulMaxMapMul : IsHomogeneousSubalgebraCondition p (subInProof_6 H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact maxBound_168 H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (subInProof_6 H h o (_ * _))]
    exact maxBound_168 H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (subInProof_6 H h o (_ * _))]
    exact maxBound_168 H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
