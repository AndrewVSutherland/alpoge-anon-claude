import P.DiophantineApplications.DirectionalValuations.OverOdd

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical

namespace gIdentityValue

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma multiplicativeIdentity (x : Γ) (hx : x ≠ 0) : x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, logLeNatAbs, primrecSucc]

lemma lieEqFinrank (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma mulEqAdd_5 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma oneIdentity_85 : mk 0 0 = 1 := rfl

lemma cEqOne (x : Γ) (hx : x ≠ 0) (h1 : logLeNatAbs x = 0) (h2 : primrecSucc x = 0) : x = 1 := by
  rw [multiplicativeIdentity x hx, h1, h2]; rfl

lemma powBoundInProof_215 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma xLeSqrt {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure subringInProof_7 (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : subringInProof_7 F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def transcendentalAlgebraMap (x y : subringInProof_7 F) : subringInProof_7 F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def addLePow_7 (x y : subringInProof_7 F) : subringInProof_7 F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : subringInProof_7 F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma algebraMapInProof_2 (x y : subringInProof_7 F) : val t (transcendentalAlgebraMap t x y) = val t x * val t y := by
  unfold val transcendentalAlgebraMap; ring
lemma addNePadicValRat (x y : subringInProof_7 F) : val t (addLePow_7 t x y) = val t x + val t y := by
  unfold val addLePow_7; ring

variable {t}

lemma powIdentity_96 (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma powLeM_5 (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma eNNRealBound_2 (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : subringInProof_7 F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (transcendentalAlgebraMap t x y) (m * n) := by
  obtain ⟨xa, submoduleInProof_41, pointSubmodule⟩ := hx
  obtain ⟨maxMatrix, yb, pointSubmodule_2⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [powIdentity_96]; exact mul_le_mul' xa maxMatrix
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' submoduleInProof_41 yb
  have e3Impl : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have e4 : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' submoduleInProof_41 maxMatrix
  have e5 : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa submoduleInProof_41) (mul_le_mul' maxMatrix yb)
    exact xLeSqrt h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨powBoundInProof_215 w _ _ _ e1 e2, powLeM_5 w _ _ _ e3Impl e4, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) e5
  · rw [map_mul]; exact mul_le_mul' pointSubmodule (w.map_add_le maxMatrix yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' pointSubmodule_2 (w.map_add_le xa submoduleInProof_41)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' pointSubmodule pointSubmodule_2)

lemma eNNRealBound (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : subringInProof_7 F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (addLePow_7 t x y) m := by
  obtain ⟨xa, submoduleInProof_41, pointSubmodule⟩ := hx
  obtain ⟨maxMatrix, yb, pointSubmodule_2⟩ := hy
  refine ⟨powBoundInProof_215 w _ _ _ xa maxMatrix, powLeM_5 w _ _ _ submoduleInProof_41 yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa maxMatrix
    exact xLeSqrt h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' submoduleInProof_41 yb
    exact xLeSqrt h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le pointSubmodule pointSubmodule_2) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma logIdentity_203 (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [multiplicativeIdentity _ h0, H.norm, H.real, neg_zero]

lemma mapZeroZeroLeLe_3 (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [logIdentity_203 H a ρ s hs, logIdentity_203 H a ρ s' hs', lieEqFinrank]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma hsNormZeroLt (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have hNeInProof : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr hNeInProof
  rw [logIdentity_203 H a ρ s hs, logIdentity_203 H a ρ s' hs']
  apply lt_of_not_ge
  rw [lieEqFinrank]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma oneBound_392 (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using mapZeroZeroLeLe_3 H a ρ s 1 (by simpa using h)

lemma oneStrictBound_64 (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using hsNormZeroLt H a ρ s 1 (by simpa using h)

lemma oneIdentity_440 (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [logIdentity_203 H a ρ s hs, h, Real.log_one, oneIdentity_85]

lemma subEqOne_20 (a ρ : K) (hA : IntegralIdentityLogCondition c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.algebraicIndependentIdentity a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma subIdentity_207 (a ρ : K) (hA : IntegralIdentityLogCondition c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, subEqOne_20 H a ρ hA, mul_one]

lemma subBound_68 (a ρ r : K) (hA : IntegralIdentityLogCondition c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with hPdef
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [hPdef, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.algebraicIndependentIdentity a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [hPdef]
  have c1 : P.coeff 1 = ρ := by simp [hPdef]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma oneIdentity_365 (b : K) (hb : subalgebraInProof c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  cEqOne _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma oneBound_350 (b : K) (hb : subalgebraInProof c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (oneIdentity_365 H b hb s hs).le

lemma primrecSuccEqZero : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

lemma subIdentity_276 (b : K) (hb : subalgebraInProof c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, primrecSuccEqZero] at h1; exact absurd h1 (by norm_num)
  rw [multiplicativeIdentity _ h0, (H.place b hb).1.1, h1]

lemma subLtOne_23 (b : K) (hb : subalgebraInProof c b) : H.u b (z - ι b) < 1 := by
  rw [subIdentity_276 H b hb, ← oneIdentity_85]
  apply lt_of_not_ge
  rw [lieEqFinrank]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma oneBound_442 (b : K) (hb : subalgebraInProof c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (subLtOne_23 H b hb).le (oneBound_350 H b hb b)
  rwa [sub_add_cancel] at this

lemma subEqOne_12 (b : K) (hb : subalgebraInProof c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, oneIdentity_365 H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [oneIdentity_365 H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact subLtOne_23 H b hb

lemma oneBound_457 (b : K) (hb : subalgebraInProof c b) (B : F) (h : H.u b ((z - ι b) * B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, subIdentity_276 H b hb, multiplicativeIdentity _ h0, (H.place b hb).1.1, sq, mulEqAdd_5, mulEqAdd_5,
    ← oneIdentity_85, lieEqFinrank] at h
  rw [multiplicativeIdentity _ h0, (H.place b hb).1.1, ← oneIdentity_85, lieEqFinrank]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma normLeOneInProof_25 : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma oneBound_243 (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := oneBound_392 H a ρ 2 normLeOneInProof_25
  rwa [map_ofNat] at this

lemma oneBound_448 (b : K) (hb : subalgebraInProof c b) : H.u b 2 ≤ 1 := by
  have := oneBound_350 H b hb 2
  rwa [map_ofNat] at this

def subringInProof_448 (h : F) : subringInProof_7 F := ⟨h, 0, 0⟩

lemma subringEqPow_5 (t h : F) : val t (subringInProof_448 h) = h ^ 2 := by simp [val, subringInProof_448]

lemma subringInProof_419 (t : F) (w : Valuation F Γ) (h : F) : Le t w (subringInProof_448 h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [subringInProof_448]

def ValuationCondition (a : K) (supportLeLog : Set K) (y : F) : Prop := ∃ x : subringInProof_7 F, val (z - ι a) x = y ∧
  (∀ ρ, IntegralIdentityLogCondition c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (subalgebraInProof c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, subalgebraInProof c b → b ∉ supportLeLog → Le (z - ι a) (H.u b) x 1

lemma valuationCondition_6 (a : K) (supportLeLog valuationConditionValuation_4 : Set K) (hb : supportLeLog ⊆ valuationConditionValuation_4) (y : F) (h : ValuationCondition H a supportLeLog y) :
    ValuationCondition H a valuationConditionValuation_4 y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma valuationCondition_4 (a : K) (supportLeLog : Set K) (y y' : F) (h : ValuationCondition H a supportLeLog y) (h' : ValuationCondition H a supportLeLog y') :
    ValuationCondition H a supportLeLog (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', h1Impl, h2', h3Impl, h4Impl⟩ := h'
  refine ⟨transcendentalAlgebraMap (z - ι a) x x', by rw [algebraMapInProof_2, h1, h1Impl], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact eNNRealBound_2 _ (oneBound_243 H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact eNNRealBound_2 _ (oneBound_448 H a ha) _ _ _ _ (h3 ha) (h3Impl ha)
  · rw [← one_mul (1 : Γ)]; exact eNNRealBound_2 _ (oneBound_448 H b hb) _ _ _ _ (h4 b hb hb') (h4Impl b hb hb')

lemma powBoundInProof_195 (a : K) (supportLeLog : Set K) (h : F) (hh : ∀ b, subalgebraInProof c b → b ∉ supportLeLog → H.u b h ≤ 1) :
    ValuationCondition H a supportLeLog (h ^ 2) := by
  refine ⟨subringInProof_448 h, subringEqPow_5 _ _, fun ρ _ => subringInProof_419 _ _ _, fun _ => subringInProof_419 _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [subringInProof_448]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [subringInProof_448]
  · simp [subringInProof_448]

lemma valuationConditionAlgebraMap_3 (a s : K) : ValuationCondition H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact powBoundInProof_195 H a ∅ (ι r) (fun b hb _ => oneBound_350 H b hb r)

lemma valuationCondition_15 (a : K) (supportLeLog : Set K) : ValuationCondition H a supportLeLog 1 := by
  have := powBoundInProof_195 H a supportLeLog 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma valuationCondition_44 (a r : K) : ValuationCondition H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := subBound_68 H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, subIdentity_207 H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [subEqOne_12 H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact oneBound_350 H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (subLtOne_23 H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact oneBound_350 H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (oneBound_442 H b hb) (oneBound_350 H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma valuationCondition_9 (a r : K) (hz : z - ι r ≠ 0) : ValuationCondition H a {r} (z - ι r)⁻¹ := by
  have := valuationCondition_4 H a {r} _ _ (valuationCondition_6 H a ∅ {r} (Set.empty_subset _) _ (valuationCondition_44 H a r))
    (powBoundInProof_195 H a {r} (z - ι r)⁻¹ (fun b hb hbrImpl => by
      rw [map_inv₀, subEqOne_12 H b hb r (fun h => hbrImpl (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma valuationConditionProd (a : K) (supportLeLog : Set K) (m : Multiset F) (hm : ∀ y ∈ m, ValuationCondition H a supportLeLog y) :
    ValuationCondition H a supportLeLog m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => valuationCondition_4 H a supportLeLog y y' h h') (valuationCondition_15 H a supportLeLog) hm

lemma aevalEqFinSuccEquiv (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma valuationConditionPolynomial (a : K) (P : Polynomial K) : ValuationCondition H a ∅ (Polynomial.aeval z P) := by
  rw [aevalEqFinSuccEquiv]
  refine valuationCondition_4 H a ∅ _ _ (valuationConditionAlgebraMap_3 H a _) (valuationConditionProd H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact valuationCondition_44 H a r

lemma valuationConditionMemRoots (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    ValuationCondition H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [aevalEqFinSuccEquiv, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine valuationCondition_4 H a _ _ _ (valuationCondition_6 H a ∅ _ (Set.empty_subset _) _ (valuationConditionAlgebraMap_3 H a _))
    (valuationConditionProd H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact valuationCondition_6 H a {r} _ (by simpa using hr) _ (valuationCondition_9 H a r (hz r))

section
variable {w : Valuation F Γ}

lemma mulLtOne_19 {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma evalIdentity_140 {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mulLtOne_19 (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma prodLtOne_5 (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => evalIdentity_140 (hX i) (hY i) (h i) _
  refine mulLtOne_19 (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact mulLtOne_19 (p1 0) (p2 1) (d 0) (d 1)

lemma ringHomEqCoeff {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact prodLtOne_5 X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma polynomialEqEval_3 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma sumLeCard_31 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hNeInProof
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hNeInProof
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have hle1 : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (hle1 _)
  · obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) hi0Impl) (hle1 _)

lemma mvPolynomialEqSupport_3 (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def arithmeticRoth (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, IntegralIdentityLogCondition c a ρ ∧ w = H.v a ρ) ∨ (∃ b, subalgebraInProof c b ∧ w = H.u b)

lemma sigmaEqLog (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact oneBound_392 H a ρ s hs
  · exact oneBound_350 H b hb s

lemma oneIdentity_271 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact oneIdentity_440 H a ρ s hs
  · exact oneIdentity_365 H b hb s (by rintro rfl; simp at hs)

lemma oneBound_316 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) : w 2 ≤ 1 := by
  have := sigmaEqLog H a hw 2 normLeOneInProof_25
  rwa [map_ofNat] at this

lemma normLtOne_27 {a ρ : K} (hA : IntegralIdentityLogCondition c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma oneStrictBound_42 (a ρ : K) (hA : IntegralIdentityLogCondition c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [subIdentity_207 H a ρ hA]; exact oneStrictBound_64 H a ρ ρ hA.2.2.1)
    (oneStrictBound_64 H a ρ a (normLtOne_27 hA))
  rwa [sub_add_cancel] at this

lemma oneStrictBound_92 (a ρ : K) (hA : IntegralIdentityLogCondition c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, l2Impl⟩ := subBound_68 H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 l2Impl
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (hsNormZeroLt H a ρ c ρ h3) l2Impl
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (hsNormZeroLt H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma actInProof (t : F) (w : Valuation F Γ) (x : subringInProof_7 F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def rtImpl (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma powEqS_5 (s : K) : rtImpl s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma normLeOneInProof_38 (s : K) (hs : ‖s‖ ≤ 1) : ‖rtImpl s‖ ≤ 1 := by
  have : ‖rtImpl s‖ ^ 2 ≤ 1 := by rw [← norm_pow, powEqS_5]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def SubringCondition_33 (a : K) (y : F) : Prop :=
  ∃ x : subringInProof_7 F, val (z - ι a) x = y ∧ ∀ w, arithmeticRoth H a w → Le (z - ι a) w x 1

lemma subringCondition_34 (a : K) {y y' : F} (h : SubringCondition_33 H a y) (h' : SubringCondition_33 H a y') : SubringCondition_33 H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h1Impl, h2'⟩ := h'
  refine ⟨transcendentalAlgebraMap _ x x', by rw [algebraMapInProof_2, h1, h1Impl], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact eNNRealBound_2 _ (oneBound_316 H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma subringCondition_44 (a : K) {y y' : F} (h : SubringCondition_33 H a y) (h' : SubringCondition_33 H a y') : SubringCondition_33 H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h1Impl, h2'⟩ := h'
  exact ⟨addLePow_7 _ x x', by rw [addNePadicValRat, h1, h1Impl], fun w hw =>
    eNNRealBound _ (oneBound_316 H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma subringCondition_43 (a : K) (h : F) (hh : ∀ w, arithmeticRoth H a w → w h ≤ 1) : SubringCondition_33 H a (h ^ 2) :=
  ⟨subringInProof_448 h, subringEqPow_5 _ _, fun w hw => actInProof _ _ _ _ _ (subringInProof_419 _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma subringCondition_45 (a : K) : SubringCondition_33 H a 0 := by
  have := subringCondition_43 H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma subringCondition_40 (a : K) : SubringCondition_33 H a 1 := by
  have := subringCondition_43 H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma subringCondition_22 (a s : K) (hs : ‖s‖ ≤ 1) : SubringCondition_33 H a (ι s) := by
  have := subringCondition_43 H a (ι (rtImpl s)) (fun w hw => sigmaEqLog H a hw _ (normLeOneInProof_38 s hs))
  rwa [← map_pow, powEqS_5] at this

lemma subringConditionMembership_2 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, SubringCondition_33 H a (f j)) :
    SubringCondition_33 H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (SubringCondition_33 H a) (fun _ _ => subringCondition_44 H a) (subringCondition_45 H a) h

lemma subringConditionMembership (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, SubringCondition_33 H a (f j)) :
    SubringCondition_33 H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (SubringCondition_33 H a) (fun _ _ => subringCondition_34 H a) (subringCondition_40 H a) h

lemma subringCondition_39 (a : K) {y : F} (h : SubringCondition_33 H a y) (n : ℕ) : SubringCondition_33 H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact subringCondition_40 H a
  | succ n ih => rw [pow_succ]; exact subringCondition_34 H a ih h

lemma subringCondition_47 (a : K) {y : F} (h : SubringCondition_33 H a y) (h1 : ∀ w, arithmeticRoth H a w → w y = 1) : SubringCondition_33 H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact subringCondition_45 H a
  have := subringCondition_34 H a h (subringCondition_43 H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def inlEqValueNonpos (a : K) : subringInProof_7 F := ⟨ι (rtImpl a), 1, 0⟩

lemma subEqZ (a : K) : val (z - ι a) (inlEqValueNonpos a) = z := by
  simp only [val, inlEqValueNonpos]; rw [← map_pow, powEqS_5]; ring

lemma subLeOne_6 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [subIdentity_207 H a ρ hρ]; exact oneBound_392 H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (oneBound_442 H b hb) (oneBound_350 H b hb a)

lemma subringCondition_42 (a : K) (ha : ‖a‖ ≤ 1) : SubringCondition_33 H a z :=
  ⟨inlEqValueNonpos a, subEqZ a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (sigmaEqLog H a hw _ (normLeOneInProof_38 a ha)) 2,
    by simp only [inlEqValueNonpos]; rw [one_pow, mul_one]; exact subLeOne_6 H a hw, by simp [inlEqValueNonpos]⟩⟩

lemma subBoundSubZero (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : arithmeticRoth H a w) :
    Le (z - ι a) w (inlEqValueNonpos a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, l2Impl⟩ := subBound_68 H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 l2Impl
    refine ⟨by simp only [inlEqValueNonpos]; rw [← map_pow, powEqS_5]; exact l1, ?_, by simp [inlEqValueNonpos]⟩
    simp only [inlEqValueNonpos]; rw [one_pow, mul_one, subIdentity_207 H a ρ hρ]; exact l2Impl
  · have hb0Impl : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have hz1Impl : H.u b z = 1 := by simpa using subEqOne_12 H b hb 0 hb0Impl.symm
    rw [hz1Impl]
    refine ⟨by simp only [inlEqValueNonpos]; rw [map_pow]; exact pow_le_one' (oneBound_350 H b hb _) 2, ?_, by simp [inlEqValueNonpos]⟩
    simp only [inlEqValueNonpos]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (oneBound_442 H b hb) (oneBound_350 H b hb a)

lemma oneBound_455 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (oneStrictBound_92 H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have hb0Impl : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have hz1Impl : H.u b z = 1 := by simpa using subEqOne_12 H b hb 0 hb0Impl.symm
    rw [map_div₀, hz1Impl, div_one]; exact oneBound_350 H b hb c

lemma subringCondition_26 (a : K) (hz : z ≠ 0) : SubringCondition_33 H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact subringCondition_45 H a
  have e : ι c / z = z * (ι (rtImpl c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, powEqS_5]; field_simp
  refine ⟨transcendentalAlgebraMap _ (inlEqValueNonpos a) (subringInProof_448 (ι (rtImpl c) / z)), by rw [algebraMapInProof_2, subEqZ, subringEqPow_5, ← e], fun w hw => ?_⟩
  refine actInProof _ _ _ _ _ (eNNRealBound_2 _ (oneBound_316 H a hw) _ _ _ _ (subBoundSubZero H a hc hw) (subringInProof_419 _ _ _)) ?_
  rw [← map_mul, ← e]; exact oneBound_455 H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def supportFilter_9 (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def supportFilter_8 (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.SignIdentityWittVectorCondition η)
include hf

lemma normLtOne_24 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using oneStrictBound_42 H a ρ hρ
    · simpa using oneStrictBound_92 H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, hSubalgebraEqMulNonneg⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using subLtOne_23 H b hb
        · simp [hc]
        · simpa using hSubalgebraEqMulNonneg
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have hb0Impl : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have hz1Impl : H.u b z = 1 := by simpa using subEqOne_12 H b hb 0 hb0Impl.symm
    have hz0Impl : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [hz1Impl] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hb0Impl)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using subLtOne_23 H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr hb0Impl
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, hz1Impl, div_one,
          oneIdentity_365 H b hb _ (div_ne_zero hc hb0Impl), one_mul]
        exact subLtOne_23 H b hb
      · simpa using hSubalgebraEqMulNonneg

lemma oneBound_345 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := normLtOne_24 H hf a hw
  have := w.map_add_le (h i).le (sigmaEqLog H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma mvPolynomialLeOne_55 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [mvPolynomialEqSupport_3]
  exact polynomialEqEval_3 B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (oneBound_345 H hf a hw)
    (sigmaEqLog H a hw)

lemma mvPolynomialEqOne_21 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := normLtOne_24 H hf a hw
  have hd := ringHomEqCoeff B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (oneBound_345 H hf a hw)
    (fun i => (hy i).le) hres (sigmaEqLog H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have hMetricIdentity_2 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem hMetricIdentity_2]
    have hr := sumLeCard_31 (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← mvPolynomialEqSupport_3] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [oneIdentity_271 H a hw S hn]; exact hd)
  rwa [sub_add_cancel, oneIdentity_271 H a hw S hn] at this

omit hf in
lemma prodEqPow_12 (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma mvPolynomialEqSupport_18 (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [mvPolynomialEqSupport_3, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [prodEqPow_12, prodEqPow_12]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have hk2Impl : (2 * k + 1) / 2 = k := by omega
    rw [prodEqPow_12, prodEqPow_12]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, hk2Impl]
    ring

omit hf in
lemma existsFlatVleft (a : K) (ha : subalgebraInProof c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, IntegralIdentityLogCondition c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : rtImpl c ≠ 0 := by intro h; apply hc; rw [← powEqS_5 c, h]; ring
  have hn : ‖rtImpl c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, powEqS_5]
  have hpos : 0 < ‖rtImpl c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖rtImpl c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨rtImpl c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : CharZeroMvPolynomialCondition_2 z c η Φ)
include he

lemma subringConditionCoeff (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    SubringCondition_33 H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [prodEqPow_12]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine subringCondition_34 H a (subringCondition_22 H a _ (he.int m)) (subringCondition_34 H a (subringCondition_34 H a
    (subringCondition_39 H a (subringCondition_42 H a ha) _) (subringCondition_39 H a (subringCondition_26 H a hz) _)) (subringCondition_43 H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using oneBound_345 H hf a hw 2) _

lemma supportFilter_7 (a : K) {w : Valuation F Γ} (hw : arithmeticRoth H a w) :
    w ((1 : F) - supportFilter_9 (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := normLtOne_24 H hf a hw
  have hd0Impl := ringHomEqCoeff (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (oneBound_345 H hf a hw) (fun i => (hy i).le) hres (sigmaEqLog H a hw)
  have hd : w (supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (supportFilter_8 (p := p) Φ y)) < 1 := hd0Impl
  have hS1 : ‖supportFilter_8 (p := p) Φ y‖ < 1 := sumLeCard_31 _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have hMatrixEqLeRfl : ‖1 - supportFilter_8 (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - supportFilter_8 (p := p) Φ y) +
        -(supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (supportFilter_8 (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, oneIdentity_271 H a hw _ hMatrixEqLeRfl]
  rw [Valuation.map_neg, oneIdentity_271 H a hw _ hMatrixEqLeRfl]; exact hd

lemma subringCondition_38 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, arithmeticRoth H a w) : SubringCondition_33 H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] := mvPolynomialEqSupport_18 Φ
  have h1 : ∀ w, arithmeticRoth H a w → w (1 - supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => supportFilter_7 H hf he a hw
  have hNeInProof : (1 : F) - supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : SubringCondition_33 H a (supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    subringConditionMembership_2 H a _ _ fun m _ => subringConditionCoeff H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hNeInProof]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine subringCondition_34 H a (subringConditionMembership_2 H a _ _ fun m _ => subringConditionCoeff H hf he a ha hz m) (subringCondition_47 H a ?_ h1)
  have e : (1 : F) - supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * supportFilter_9 (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact subringCondition_44 H a (subringCondition_40 H a) (subringCondition_34 H a (subringCondition_22 H a _ (by simp)) hodd)

lemma subringCondition_49 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, arithmeticRoth H a w) (i : Fin 3) :
    SubringCondition_33 H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact subringCondition_42 H a ha
  · exact subringCondition_26 H a hz
  · exact subringCondition_38 H hf he a ha hz hex

lemma subringConditionMvPolynomial (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, arithmeticRoth H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    SubringCondition_33 H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [mvPolynomialEqSupport_3]
  exact subringConditionMembership_2 H a _ _ fun d _ => subringCondition_34 H a (subringCondition_22 H a _ (hA d))
    (subringConditionMembership H a _ _ fun i _ => subringCondition_39 H a (subringCondition_49 H hf he a ha hz hex i) _)

lemma oneBound_408 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, arithmeticRoth H a w) (g : F)
    (hg : g ∈ detLog z c η) : SubringCondition_33 H a g ∧ ∀ w, arithmeticRoth H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact subringCondition_34 H a (subringConditionMvPolynomial H hf he a ha hz hex A hA) (subringCondition_47 H a
      (subringConditionMvPolynomial H hf he a ha hz hex B hB) (fun w hw => mvPolynomialEqOne_21 H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, mvPolynomialEqOne_21 H hf a hw B hB hB0, div_one]
    exact mvPolynomialLeOne_55 H hf a hw A hA

lemma detLogEqOne_2 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, arithmeticRoth H a w) (g : F)
    (hg : g ∈ detLog z c η) (hg' : g⁻¹ ∈ detLog z c η) (hg0 : g ≠ 0) : ∀ w, arithmeticRoth H a w → w g = 1 := by
  intro w hw
  have a1 := (oneBound_408 H hf he a ha hz hex g hg).2 w hw
  have a2 := (oneBound_408 H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma valuationCondition_56 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, arithmeticRoth H a w) (g : F)
    (hg : g ∈ detLog z c η) (hg' : g⁻¹ ∈ detLog z c η) (hg0 : g ≠ 0) : ValuationCondition H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (oneBound_408 H hf he a ha hz hex g hg).1
  have h1 := detLogEqOne_2 H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun hinImpl => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : arithmeticRoth H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : arithmeticRoth H a (H.u a) := Or.inr ⟨a, hinImpl, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma polynomialEqOne_8 (b : K) (hb : subalgebraInProof c b) (P : Polynomial K) (hP : P ≠ 0) (hBNotMemRoots : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [aevalEqFinSuccEquiv, map_mul, oneIdentity_365 H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact subEqOne_12 H b hb r (fun h => hBNotMemRoots (h ▸ hr))

omit hf he in
lemma polynomialLtOne_3 (b : K) (hb : subalgebraInProof c b) (Q : Polynomial K) (hBMemRoots : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [aevalEqFinSuccEquiv]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hBMemRoots
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (oneBound_442 H b hb) (oneBound_350 H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (oneBound_350 H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact subLtOne_23 H b hb)

end

lemma dyadicSquareDecomposition : SubmoduleConditionDetCondition := by
  intro p _ F _ _ D _ z c η Φ H he hf padicAlgCl_22 a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have hz0Impl : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, arithmeticRoth H a w := by
    obtain ⟨ρ, hρ⟩ := existsFlatVleft a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have ha1Impl : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : subringInProof_7 F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, IntegralIdentityLogCondition c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (subalgebraInProof c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, subalgebraInProof c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (subringInProof_448 0) (w g) := fun w => by
        have := subringInProof_419 (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨subringInProof_448 0, by rw [subringEqPow_5, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact actInProof _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, hHrEqHw⟩ := padicAlgCl_22 g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set finsuppStrictBound := g * Polynomial.aeval z Q / Polynomial.aeval z P with argInProof_23
    have hDivNeZeroDistinct_11 : finsuppStrictBound ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have hDetLogEqInvDiv : finsuppStrictBound⁻¹ ∈ detLog z c η := by rw [argInProof_23, inv_div]; exact hHrEqHw
    have hEvalEqZero : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * finsuppStrictBound := by
      rw [argInProof_23]; field_simp
    have hgood := valuationCondition_4 H a _ _ _ (valuationCondition_4 H a _ _ _
      (valuationCondition_6 H a ∅ _ (Set.empty_subset _) _ (valuationConditionPolynomial H a P)) (valuationConditionMemRoots H a Q hz))
      (valuationCondition_6 H a ∅ _ (Set.empty_subset _) _ (valuationCondition_56 H hf he a ha1Impl hz0Impl hex finsuppStrictBound hw0 hDetLogEqInvDiv hDivNeZeroDistinct_11))
    rw [← hEvalEqZero] at hgood
    obtain ⟨x, hx1, hx2, hx3, hPowLeX_3⟩ := hgood
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => hPowLeX_3 b hb fun hBMemRoots => ?_⟩
    have hRootsIdentity_2 : b ∈ Q.roots := hBMemRoots
    have hBNotMemRoots : b ∉ P.roots := by
      intro hBNotMemRoots
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp hBNotMemRoots, (Polynomial.mem_roots hQ).mp hRootsIdentity_2, Polynomial.eval_one]
        at this
      simp at this
    have h1 := polynomialEqOne_8 H b hb P hP hBNotMemRoots
    have h2 := polynomialLtOne_3 H b hb Q hRootsIdentity_2
    have h3 := detLogEqOne_2 H hf he a ha1Impl hz0Impl hex finsuppStrictBound hw0 hDetLogEqInvDiv hDivNeZeroDistinct_11 (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * finsuppStrictBound := by
      rw [argInProof_23]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun hinImpl g => (hX g).2.2.1 hinImpl, fun b g hb hgb => ?_⟩
  obtain ⟨l1, l2Impl, expLeNorm⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, expLeNorm⟩
  by_cases hab : a = b
  · subst hab; exact oneBound_457 H a hb _ l2Impl
  · rw [map_mul, subEqOne_12 H b hb a hab, one_mul, map_pow] at l2Impl
    exact (pow_le_one_iff two_ne_zero).mp l2Impl


end gIdentityValue

theorem gIdentityValue : SubmoduleConditionDetCondition := by
  exact gIdentityValue.dyadicSquareDecomposition

end Arithmetic.LevelSeven
