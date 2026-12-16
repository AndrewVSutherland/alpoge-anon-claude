import P.DiophantineApplications.FourTermFunctionFields.TacticVr
import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition2

noncomputable section
namespace Arithmetic.FourTermFunctionFields.DropZeroLeTheory
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem finrankEqSubmodule {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem aLeB_20 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem equivEqZero {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (finrankEqSubmodule h2 3))

theorem cartanMatrixIdentity {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := aLeB_20 (equivEqZero (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (finrankEqSubmodule h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (finrankEqSubmodule hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem univIdentity_2 {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (finrankEqSubmodule hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def oneMemPow : F := subringIdentity D (b 0 / b 1)
def ZcImpl (c : F) : F :=
  lam D b ^ 2 * oneMemPow D b + (lam D b * D (oneMemPow D b) - oneMemPow D b * D (lam D b)) + c * lam D b * oneMemPow D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def erImpl : F := 6 / 7 * lam D b * (oneMemPow D b + κ) ^ 2
def polynomialMvPolynomial_6 : F := wt b * ZcImpl D b 1 ^ 4
def matrixInProof_9 : F := wt b * (ZcImpl D b 1 - erImpl D b κ) ^ 4
def xNeZeroIsHomogeneousXNotMem : F := lam D b * oneMemPow D b ^ 2 / 56
def arithmeticActionIdentity_3 : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (oneMemPow D b + κ) ^ 7
def tendstoGtCoeff : List F :=
  [κ, lam D b, (oneMemPow D b + κ) ^ 7, arithmeticActionIdentity_3 D b κ, matrixInProof_9 D b κ, xNeZeroIsHomogeneousXNotMem D b / (ZcImpl D b 1 - erImpl D b κ - xNeZeroIsHomogeneousXNotMem D b)]
def ixImpl (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def subMemSubmodule (m : Fin 4) : Fin 4 → F := fun j => b (ixImpl m j)
def mvPolynomialPolynomial_3 (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def vandermondeGtDet (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def addSubgroupLam : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure TotalDegreeCondition (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem iIdentity_5 : ∀ m i, ∃ j, ixImpl m j = i := by decide

theorem powLeMax_19 (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (finrankEqSubmodule h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (finrankEqSubmodule h n))

variable {D w b κ}
theorem subringIdentityIdentity_16 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  rw [subringIdentity, subringIdentity, subringIdentity, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem mvPolynomialEqAdjoin {x : F} (hx : x ≠ 0) : D (subringIdentity D x) = D (D x) / x - subringIdentity D x ^ 2 := by
  rw [subringIdentity, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem valuationStrictBound (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ subringIdentity D (b i) = subringIdentity D (b j) := fun i j => by
    rw [← sub_eq_zero (a := subringIdentity D (b i)), ← subringIdentityIdentity_16 (hb i) (hb j), subringIdentity, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, subringIdentity D (b i) = subringIdentity D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem lamEqPow (hb : ∀ i, b i ≠ 0) (analyticAtInProof : lam D b ≠ 0) : finCasesExacts D w b * w (lam D b) ^ 12 =
    w (wt b * ZcImpl D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, adjoinEqA D b c = ZcImpl D b c / lam D b ^ 3 := fun c => by
    rw [adjoinEqA, tA, D.leibniz_div, ZcImpl, oneMemPow]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [finCasesExacts, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem powIdentity_823 (hb : ∀ i, b i ≠ 0) : polynomialMvPolynomial_6 D b = vandermondeGtDet D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : vandermondeGtDet D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * ZcImpl D b 1) := by
    rw [ZcImpl, lam, oneMemPow, subringIdentityIdentity_16 (hb 0) (hb 1), subringIdentityIdentity_16 (hb 1) (hb 3), map_sub, map_sub, mvPolynomialEqAdjoin (hb 0), mvPolynomialEqAdjoin (hb 1), mvPolynomialEqAdjoin (hb 3), vandermondeGtDet]
    simp only [subringIdentity]; field_simp; ring
  rw [e, polynomialMvPolynomial_6, wt]; field_simp

theorem addIdentity_273 (s : LevelSeven.SubMatrixRelEqCases D b) (m : Fin 4) : (∀ i, subMemSubmodule b m i ≠ 0) ∧ subMemSubmodule b m 0 + subMemSubmodule b m 1 + subMemSubmodule b m 2 + subMemSubmodule b m 3 = 0 ∧
    polynomialMvPolynomial_6 D (subMemSubmodule b m) = polynomialMvPolynomial_6 D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, subMemSubmodule b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [powIdentity_823 n, powIdentity_823 s.ne]
  have a1 : vandermondeGtDet D (b 1) (b 0) (b 3) = -vandermondeGtDet D (b 0) (b 1) (b 3) := by simp only [vandermondeGtDet]; ring
  have a2 : vandermondeGtDet D (b 2) (b 3) (b 1) = vandermondeGtDet D (b 0) (b 1) (b 3) := by simp only [vandermondeGtDet, e2, map_neg, map_add]; ring
  have a3 : vandermondeGtDet D (b 3) (b 2) (b 1) = -vandermondeGtDet D (b 0) (b 1) (b 3) := by simp only [vandermondeGtDet, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show vandermondeGtDet D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show vandermondeGtDet D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show vandermondeGtDet D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem ackGt {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem subringEqSupport (s : LevelSeven.SubMatrixRelEqCases D b) (h : w (b 0 + b 1) < maxCoordinateValuation w b) : TotalDegreeCondition w b (maxCoordinateValuation w b) := by
  have le : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < maxCoordinateValuation w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨ackGt (le 1) h, ackGt (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨ackGt (le 3) h', ackGt (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (ackGt (le 1) h e.symm), .inl e.symm, .inr (ackGt (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : TotalDegreeCondition w b N)
include h
theorem TotalDegreeCondition.subMemSubmodule (m : Fin 4) : TotalDegreeCondition w (subMemSubmodule b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem TotalDegreeCondition.sumLeMul : maxCoordinateValuation w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem TotalDegreeCondition.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem TotalDegreeCondition.sumIdentity_13 (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem TotalDegreeCondition.all (z : ¬ addSubgroupLam w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem TotalDegreeCondition.toPIdentity {m m' : Fin 4} (s : w (DropZeroLeTheory.subMemSubmodule b m 0) < w (DropZeroLeTheory.subMemSubmodule b m 1)) (s' : w (DropZeroLeTheory.subMemSubmodule b m' 0) < w (DropZeroLeTheory.subMemSubmodule b m' 1)) :
    m = m' := by
  have a := (h.subMemSubmodule m).sumIdentity_13 s
  have a' := (h.subMemSubmodule m').sumIdentity_13 s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem TotalDegreeCondition.sumIdentityUnfoldEq {m : Fin 4} (s : w (DropZeroLeTheory.subMemSubmodule b m 0) < w (DropZeroLeTheory.subMemSubmodule b m 1)) :
    DropZeroLeTheory.subMemSubmodule b m = if w (b 2) = w (b 3) then sumIdentityUnfoldEq w b else existsFrameFlat (sumIdentityUnfoldEq w b) := by
  have a := (h.subMemSubmodule m).sumIdentity_13 s
  have e := a.2.1.trans a.2.2.symm
  unfold LevelSeven.sumIdentityUnfoldEq
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem notLtLeAntisymmEq (z : ¬ ∃ m, w (subMemSubmodule b m 0) < w (subMemSubmodule b m 1)) : sumIdentityUnfoldEq w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (subMemSubmodule b m 1) ≤ w (subMemSubmodule b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold sumIdentityUnfoldEq
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem TotalDegreeCondition.pNeNatDegree_2 {c : Fin 4 → F} (hc : c ∈ [LevelSeven.sumIdentityUnfoldEq w b, existsFrameFlat (LevelSeven.sumIdentityUnfoldEq w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (DropZeroLeTheory.subMemSubmodule b m 0) < w (DropZeroLeTheory.subMemSubmodule b m 1) ∧ c = DropZeroLeTheory.subMemSubmodule b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (DropZeroLeTheory.subMemSubmodule b m 0) < w (DropZeroLeTheory.subMemSubmodule b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.subMemSubmodule m).sumIdentity_13 s
    have e := a.2.1.trans a.2.2.symm
    have r := h.sumIdentityUnfoldEq s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := notLtLeAntisymmEq z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem valuationMapAddEqOfLtLeftEq (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem valuationEqOne_15 {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem aLeOne {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem lamIdentity_51 (s : LevelSeven.SubMatrixRelEqCases D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (subMemSubmodule u m 0) < w (subMemSubmodule u m 1)) :
    subMemSubmodule u m ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)] ∧ zzImpl D w u = finCasesExacts D w (subMemSubmodule u m) ∧ w (lam D (subMemSubmodule u m)) = L ∧
      SubDegLowFlagData D w δ (subMemSubmodule u m) Θ := by
  have r := (subringEqSupport s h.2.1).sumIdentityUnfoldEq z
  have n : ∀ i, sumIdentityUnfoldEq w u i ≠ 0 := fun _ => s.ne _
  unfold zzImpl
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, subringIdentityIdentity_16 (n 1) (n 3)]
    show w (-subringIdentity D (sumIdentityUnfoldEq w u 3 / sumIdentityUnfoldEq w u 1)) = _
    rw [subringIdentityIdentity_16 (n 3) (n 1), neg_sub]

theorem powLePowOfLeOneInvPosLe (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (arithmeticActionIdentity_3 D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * erImpl D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [arithmeticActionIdentity_3, map_mul, map_div₀ w (_ * _), map_mul, map_pow, valuationEqOne_15 (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, erImpl, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    valuationEqOne_15 (hb 3) e2, valuationEqOne_15 (hb 1) e0, (valuationMapAddEqOfLtLeftEq h2).2, one_pow, div_one, one_mul]
  exact cartanMatrixIdentity h0 h1 hμ hl h

omit [CharZero F] in
theorem subringIdentityLeLam (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : TotalDegreeCondition w b N)
    (h01Impl : w (b 0) ≤ w (b 1)) (e3Impl : w (b 3) = N) (analyticAtInProof : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : SubDegLowFlagData D w δ b Θ) :
    w (subringIdentity D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, c3Impl, -⟩ := h (e3Impl.trans z.sumLeMul.symm)
  have n0 := hb 0
  have n1 := hb 1
  have toNNRealSubmodule := hb 3
  have derivationRatFunc_2 : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, subringIdentity]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * tA D b := by rw [tA, subringIdentity]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * tA D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, derivationRatFunc_2, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at c3Impl
  have a := low (aLeOne h01Impl) h2.le h1 c1 c3Impl (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [subringIdentity, map_div₀, valuationEqOne_15 toNNRealSubmodule ((z.t2.2 e3Impl).trans e3Impl.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (aLeOne (e3Impl ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (aLeOne h01Impl)) a))

theorem powBoundInProof_707 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : TotalDegreeCondition w b N) (s : w (b 0) < w (b 1)) (hLNonneg : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : SubDegLowFlagData D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (matrixInProof_9 D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : finCasesExacts D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, e3Impl⟩ := z.sumIdentity_13 s
  obtain ⟨c1, -, c3Impl, -, ofNatCond_2⟩ := h (e3Impl.trans z.sumLeMul.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at ofNatCond_2
  have analyticAtInProof : lam D b ≠ 0 := fun e => hLNonneg (by rw [← hl, e, map_zero])
  refine equivEqZero (pow_ne_zero 12 hLNonneg) ?_
  have e := lamEqPow (w := w) hb analyticAtInProof
  rw [hl, if_pos s, show ZcImpl D b (1 / 7) = ZcImpl D b 1 - erImpl D b κ + 6 / 7 * lam D b * κ * (2 * oneMemPow D b + κ) by
    simp only [ZcImpl, erImpl]; ring] at e
  rw [map_mul, map_pow] at c3Impl
  refine e.trans_le ((powLeMax_19 w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    valuationEqOne_15 (hb 3) (e2.trans e3Impl.symm), (valuationMapAddEqOfLtLeftEq h2).2, one_pow, div_one, ofNatCond_2, hl]
  refine univIdentity_2 hk ?_
  rw [← map_pow, ← map_mul]
  refine (powLeMax_19 w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * oneMemPow D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * tA D b ^ 4)) by
      rw [tA, oneMemPow]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (aLeOne s.le) h2.le h1 c1 c3Impl (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (aLeOne s.le)).trans (finrankEqSubmodule hk 4)

end Arithmetic.FourTermFunctionFields.DropZeroLeTheory
