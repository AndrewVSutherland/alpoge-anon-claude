module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2
import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

namespace Corollaries

open Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private def arithmeticInProof_50 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem corollariesEqArithmetic : corollariesInProof_4 = arithmeticInProof_50 160 := rfl

private theorem powLePowRightLe {k l : ℕ} (h : k ≤ l) : arithmeticInProof_50 k ≤ arithmeticInProof_50 l :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

omit [Fact p.Prime] in
private theorem pBound_3 (hp : corollariesInProof_4 ≤ p) : 10000000000 ≤ p := by
  have h6Impl : (10000000000 : ℕ) ≤ arithmeticInProof_50 6 := by unfold arithmeticInProof_50; norm_num
  rw [corollariesEqArithmetic] at hp
  exact h6Impl.trans ((powLePowRightLe (by norm_num)).trans hp)

omit [Fact p.Prime] in
private theorem powLtP_4 (hp : corollariesInProof_4 ≤ p) {N : ℕ} (hN : N ≤ 144) :
    (N + 1) ^ 2 ^ N < p := by
  have h1 : (N + 1) ^ 2 ^ N < (2 ^ 16) ^ 2 ^ N :=
    Nat.pow_lt_pow_left (by omega) (by positivity)
  have h2 : (2 ^ 16) ^ 2 ^ N = arithmeticInProof_50 (N + 4) := by
    unfold arithmeticInProof_50
    rw [← pow_mul, pow_add, mul_comm (2 ^ N)]
    norm_num
  rw [corollariesEqArithmetic] at hp
  exact lt_of_lt_of_le (h2 ▸ h1) ((powLePowRightLe (by omega)).trans hp)

private theorem two_ne_zero' (hPBound_5 : 8 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

private theorem valueNeZero_222 {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (x : ZMod p) :
    ψ x ≠ 0 := by
  intro h
  have := ψ.map_add_eq_mul x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

private theorem valueEqZero_1415 {K : Type} [Field K] (ψ : AddChar (ZMod p) K)
    (hψ : ψ ≠ 1) (S : Finset (ZMod p)) (d : ZMod p → K)
    (h : ∀ x : ZMod p, ∑ f ∈ S, d f * ψ (f * x) = 0) : ∀ f ∈ S, d f = 0 := by
  classical
  have hinj : Function.Injective (fun f : ZMod p => (ψ.mulShift f).toMonoidHom) := by
    intro a b hab
    apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
    exact AddChar.toMonoidHomEquiv.injective hab
  have hli := (linearIndependent_monoidHom (Multiplicative (ZMod p)) K).comp _ hinj
  intro f hf
  refine linearIndependent_iff'.1 hli S d ?_ f hf
  funext x
  simpa [Finset.sum_apply, AddChar.mulShift_apply] using h (Multiplicative.toAdd x)

private theorem polynomialNeZero_32 {e₂ e₁ e₀ : ZMod p} (h : e₂ ≠ 0 ∨ e₁ ≠ 0 ∨ e₀ ≠ 0) :
    (Polynomial.C e₂ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
      Polynomial.C e₀ : Polynomial (ZMod p)) ≠ 0 := by
  intro h0
  have mvPolynomialInProof := congrArg (Polynomial.coeff · 0) h0
  have k1Impl := congrArg (Polynomial.coeff · 1) h0
  have k2Impl := congrArg (Polynomial.coeff · 2) h0
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at mvPolynomialInProof k1Impl k2Impl
  rcases h with h | h | h <;> contradiction

private theorem cardBound_308 {e₂ e₁ e₀ : ZMod p} (h : e₂ ≠ 0 ∨ e₁ ≠ 0 ∨ e₀ ≠ 0)
    (S : Finset (ZMod p)) (hS : ∀ x ∈ S, e₂ * x ^ 2 + e₁ * x + e₀ = 0) : S.card ≤ 2 := by
  classical
  have hP := polynomialNeZero_32 h
  have hsub : S ⊆ (Polynomial.C e₂ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
      Polynomial.C e₀ : Polynomial (ZMod p)).roots.toFinset := by
    intro x hx
    refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 ?_)
    change Polynomial.eval x _ = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hS x hx
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_quadratic_le))

private theorem derivationIdentity (D : Finset (Fin 3 → ZMod p)) (hD : ∀ d ∈ D, d ≠ 0)
    (hp : 2 * D.card + 3 < p) (h2 : (2 : ZMod p) ≠ 0) :
    ∃ η ζ : Fin 3 → ZMod p, η ⬝ᵥ η = 0 ∧ ζ ⬝ᵥ ζ = 0 ∧ η ⬝ᵥ ζ = 1 ∧ ∀ d ∈ D, d ⬝ᵥ η ≠ 0 := by
  classical
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hfac : ∀ d ∈ D, (Polynomial.C (d ⬝ᵥ ![-a, -b, 1]) * Polynomial.X ^ 2 +
      Polynomial.C (d ⬝ᵥ ![-2 * b, 2 * a, 0]) * Polynomial.X +
      Polynomial.C (d ⬝ᵥ ![a, b, 1]) : Polynomial (ZMod p)) ≠ 0 := by
    intro d hd
    apply polynomialNeZero_32
    by_contra hcon
    push Not at hcon
    obtain ⟨e2, e1, e0⟩ := hcon
    rw [vec3_dotProduct] at e2 e1 e0
    simp only [Matrix.cons_val] at e2 e1 e0
    have mvPolynomialInProof : 2 * d 0 = 0 := by linear_combination (-a) * e0 + a * e2 + b * e1 + 2 * d 0 * hab
    have k1Impl : 2 * d 1 = 0 := by linear_combination (-a) * e1 - b * e0 + b * e2 + 2 * d 1 * hab
    have k2Impl : 2 * d 2 = 0 := by linear_combination e0 + e2
    apply hD d hd
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 mvPolynomialInProof).resolve_left h2
    · exact (mul_eq_zero.1 k1Impl).resolve_left h2
    · exact (mul_eq_zero.1 k2Impl).resolve_left h2
  have hq : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.coeff · 0) h
    simp [Polynomial.coeff_X_pow] at h0
  let P : Polynomial (ZMod p) := (Polynomial.X ^ 2 + 1) *
    ∏ d ∈ D, (Polynomial.C (d ⬝ᵥ ![-a, -b, 1]) * Polynomial.X ^ 2 +
      Polynomial.C (d ⬝ᵥ ![-2 * b, 2 * a, 0]) * Polynomial.X + Polynomial.C (d ⬝ᵥ ![a, b, 1]))
  have hP : P ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.2 hfac)
  have hdegImpl : P.natDegree ≤ 2 + 2 * D.card := by
    refine (Polynomial.natDegree_mul_le).trans (add_le_add ?_ ?_)
    · compute_degree
    · refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum fun d _ => Polynomial.natDegree_quadratic_le
        _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ P.roots.toFinset := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (ZMod p)).card ≤ P.roots.toFinset.card :=
      Finset.card_le_card fun u _ => hcon u
    have h2' : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    rw [Finset.card_univ, ZMod.card] at h1
    omega
  have logHeightLeFinrank : P.eval r ≠ 0 := fun h => hr (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 h))
  simp only [P, Polynomial.eval_mul, Polynomial.eval_prod] at logHeightLeFinrank
  obtain ⟨hMvPolynomialIdentity_12, hClosedBallIdentity⟩ := mul_ne_zero_iff.1 logHeightLeFinrank
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hMvPolynomialIdentity_12
  have hN : (2 * (1 + r ^ 2) ^ 2 : ZMod p) ≠ 0 :=
    mul_ne_zero h2 (pow_ne_zero _ (by rwa [add_comm]))
  refine ⟨![a * (1 - r ^ 2) - 2 * b * r, 2 * a * r + b * (1 - r ^ 2), 1 + r ^ 2],
    (2 * (1 + r ^ 2) ^ 2)⁻¹ • ![-(a * (1 - r ^ 2) - 2 * b * r), -(2 * a * r + b * (1 - r ^ 2)),
      1 + r ^ 2], ?_, ?_, ?_, fun d hd => ?_⟩
  · rw [vec3_dotProduct]
    simp only [Matrix.cons_val]
    linear_combination (1 + r ^ 2) ^ 2 * hab
  · rw [smul_dotProduct, dotProduct_smul, vec3_dotProduct]
    simp only [Matrix.cons_val, smul_eq_mul]
    linear_combination (2 * (1 + r ^ 2) ^ 2)⁻¹ * (2 * (1 + r ^ 2) ^ 2)⁻¹ * (1 + r ^ 2) ^ 2 * hab
  · rw [dotProduct_smul, vec3_dotProduct]
    simp only [Matrix.cons_val, smul_eq_mul]
    have : (a * (1 - r ^ 2) - 2 * b * r) * -(a * (1 - r ^ 2) - 2 * b * r) +
        (2 * a * r + b * (1 - r ^ 2)) * -(2 * a * r + b * (1 - r ^ 2)) +
        (1 + r ^ 2) * (1 + r ^ 2) = 2 * (1 + r ^ 2) ^ 2 := by
      linear_combination (-(1 + r ^ 2) ^ 2) * hab
    rw [this, inv_mul_cancel₀ hN]
  · have := Finset.prod_ne_zero_iff.1 hClosedBallIdentity d hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    convert this using 1
    simp only [vec3_dotProduct, Matrix.cons_val]
    ring

private theorem mulIdentity_1213 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J.trace = 0)
    {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J) :
    (J 1 0 * g 0 1 = J 0 1 * g 1 0 ∧ J 1 0 * g 1 1 = J 1 0 * g 0 0 - 2 * J 0 0 * g 1 0) ∨
      (J 1 0 * g 0 1 = -2 * J 0 0 * g 0 0 - J 0 1 * g 1 0 ∧
        J 1 0 * g 1 1 = -(J 1 0 * g 0 0)) := by
  rw [Matrix.trace_fin_two] at hJImpl
  have h11Impl : J 1 1 = -J 0 0 := by linear_combination hJImpl
  unfold zMod_21 at hg
  rcases (Finset.mem_filter.1 hg).2 with h | h
  · left
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    rw [h11Impl] at e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩
  · right
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at e0 e1
    rw [h11Impl] at e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩

private theorem powIdentity_487 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J.trace = 0)
    {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J) :
    (J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2 = J 1 0 ^ 2 ∨
      (J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2 =
        -J 1 0 ^ 2 := by
  have hdetImpl := g.2
  rw [Matrix.det_fin_two] at hdetImpl
  rcases mulIdentity_1213 hJImpl hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    linear_combination (J 1 0) ^ 2 * hdetImpl - J 1 0 * g 0 0 * h2 + J 1 0 * g 1 0 * h1
  · right
    linear_combination -(J 1 0) ^ 2 * hdetImpl + J 1 0 * g 0 0 * h2 - J 1 0 * g 1 0 * h1

private theorem matrixDetFinTwoEq_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J.trace = 0)
    (hValueNeZero_34 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0) {g₁ g₂ : SL(2, ZMod p)}
    (h₁ : g₁ ∈ zMod_21 J) (h₂ : g₂ ∈ zMod_21 J) (ha : g₁ 0 0 = g₂ 0 0)
    (hc : g₁ 1 0 = g₂ 1 0) : g₁ = g₂ := by
  have hd₁ := g₁.2
  have hd₂ := g₂.2
  rw [Matrix.det_fin_two] at hd₁ hd₂
  rw [← ha, ← hc] at hd₂
  have hMatrixGt_2 : ∀ {x y : ZMod p}, 2 * J 1 0 = x - y → x = y → False := fun hxy h => by
    rw [h, sub_self] at hxy
    exact mul_ne_zero h2 hValueNeZero_34 hxy
  have key : g₁ 0 1 = g₂ 0 1 ∧ g₁ 1 1 = g₂ 1 1 := by
    rcases mulIdentity_1213 hJImpl h₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases mulIdentity_1213 hJImpl h₂ with ⟨b1Impl, b2Impl⟩ | ⟨b1Impl, b2Impl⟩ <;> simp only [← ha, ← hc] at b1Impl b2Impl
    · exact ⟨mul_left_cancel₀ hValueNeZero_34 (by rw [a1, b1Impl]), mul_left_cancel₀ hValueNeZero_34 (by rw [a2, b2Impl])⟩
    · exfalso
      have : 2 * J 1 0 = 0 := by
        linear_combination (-J 1 0) * hd₁ + (-J 1 0) * hd₂ + g₁ 0 0 * a2 + g₁ 0 0 * b2Impl -
          g₁ 1 0 * a1 - g₁ 1 0 * b1Impl
      exact mul_ne_zero h2 hValueNeZero_34 this
    · exfalso
      have : 2 * J 1 0 = 0 := by
        linear_combination (-J 1 0) * hd₁ + (-J 1 0) * hd₂ + g₁ 0 0 * a2 + g₁ 0 0 * b2Impl -
          g₁ 1 0 * a1 - g₁ 1 0 * b1Impl
      exact mul_ne_zero h2 hValueNeZero_34 this
    · exact ⟨mul_left_cancel₀ hValueNeZero_34 (by rw [a1, b1Impl]), mul_left_cancel₀ hValueNeZero_34 (by rw [a2, b2Impl])⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hc, key.1, key.2]

private theorem zModMembership_9 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ zMod_21 J) : -g ∈ zMod_21 J := by
  unfold zMod_21 at hg ⊢
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hg.2 with h | h
  · left
    simp [h]
  · right
    simp [h]


private theorem filterBound_15 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J.trace = 0)
    (hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0) (hValueNeZero_34 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    {s : Finset SL(2, ZMod p)} (hs : s ⊆ zMod_21 J) (hscImpl : ∀ g ∈ s, g 1 0 ≠ 0)
    {B e : ZMod p} (hB : B ≠ 0) (he : e ≠ 0) (f : ZMod p) :
    (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f).card ≤ 4 := by
  classical
  have hmem : ∀ g ∈ s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f,
      g ∈ zMod_21 J ∧ 2 * g 0 0 * B - 2 * e = f * g 1 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨hs hg.1, ?_⟩
    rw [← hg.2, div_mul_cancel₀ _ (hscImpl g hg.1)]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g 1 0)
      (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f) := by
    intro g hg g' hg' hcc
    obtain ⟨hn, hl⟩ := hmem g hg
    obtain ⟨hn', hl'⟩ := hmem g' hg'
    simp only at hcc
    have ha : g 0 0 = g' 0 0 := by
      rw [hcc] at hl
      have : (2 * B) * g 0 0 = (2 * B) * g' 0 0 := by linear_combination hl - hl'
      exact mul_left_cancel₀ (mul_ne_zero h2 hB) this
    exact matrixDetFinTwoEq_2 hJImpl hValueNeZero_34 h2 hn hn' ha hcc
  set w := J 1 0 * f - 2 * B * J 0 0 with hw
  set D := J 0 0 ^ 2 + J 0 1 * J 1 0 with denInProof_12
  have hnz : w ^ 2 - 4 * B ^ 2 * D ≠ 0 ∨ 4 * e * J 1 0 * w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hw0 : w = 0 := by
      rcases mul_eq_zero.1 hcon.2 with h | h
      · exfalso
        exact mul_ne_zero (mul_ne_zero h4 he) hValueNeZero_34 h
      · exact h
    rw [hw0] at hcon
    have : -(4 * B ^ 2) * D = 0 := by linear_combination hcon.1
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h4 (pow_ne_zero 2 hB))) hD this
  have oneLeExpExp : ∀ g ∈ s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f,
      (w ^ 2 - 4 * B ^ 2 * D) * g 1 0 ^ 2 + 4 * e * J 1 0 * w * g 1 0 +
          (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0 ∨
        (w ^ 2 - 4 * B ^ 2 * D) * g 1 0 ^ 2 + 4 * e * J 1 0 * w * g 1 0 +
          (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0 := by
    intro g hg
    obtain ⟨hn, hl⟩ := hmem g hg
    rcases powIdentity_487 hJImpl hn with hc | hc
    · left
      linear_combination (4 * B ^ 2) * hc - J 1 0 * (J 1 0 * (f * g 1 0 + 2 * e) -
        2 * B * J 0 0 * g 1 0 + 2 * B * (J 1 0 * g 0 0 - J 0 0 * g 1 0)) * hl
    · right
      linear_combination (4 * B ^ 2) * hc - J 1 0 * (J 1 0 * (f * g 1 0 + 2 * e) -
        2 * B * J 0 0 * g 1 0 + 2 * B * (J 1 0 * g 0 0 - J 0 0 * g 1 0)) * hl
  rw [← Finset.card_image_of_injOn hinj]
  set T := (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f).image fun g => g 1 0
  have hT : T ⊆ T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
        (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0) ∪
      T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
        (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    rcases oneLeExpExp g hg with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have hnzImpl : ∀ e₀ : ZMod p, w ^ 2 - 4 * B ^ 2 * D ≠ 0 ∨ 4 * e * J 1 0 * w ≠ 0 ∨ e₀ ≠ 0 :=
    fun _ => hnz.elim Or.inl fun h => Or.inr (Or.inl h)
  refine (Finset.card_le_card hT).trans ((Finset.card_union_le _ _).trans ?_)
  have k1Impl := cardBound_308 (hnzImpl (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2))
    (T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
      (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0)) fun x hx => (Finset.mem_filter.1 hx).2
  have k2Impl := cardBound_308 (hnzImpl (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2))
    (T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
      (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0)) fun x hx => (Finset.mem_filter.1 hx).2
  omega

private theorem gIdentity_36 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J.trace = 0)
    (hValueNeZero_34 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0) {s : Finset SL(2, ZMod p)}
    (hs : s ⊆ zMod_21 J) (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s)
    {V : Finset (Fin 3 → ZMod p)} {ν : ZMod p} (hν : ν ≠ 0) (hMem_45 : ∀ v ∈ V, v ⬝ᵥ v = ν)
    {η : Fin 3 → ZMod p}
    (hgen : ∀ v ∈ V, ∀ v' ∈ V, ∀ κ : ZMod p, κ ^ 4 = 1 → v' - κ • v ≠ 0 →
      (v' - κ • v) ⬝ᵥ η ≠ 0)
    {B : ZMod p} {g g' : SL(2, ZMod p)} {v v' : Fin 3 → ZMod p} (hg : g ∈ s) (hg' : g' ∈ s)
    (hvImpl : v ∈ V) (hv' : v' ∈ V)
    (hα : (2 * g 0 0 * B - 2 * (v ⬝ᵥ η)) / g 1 0 = (2 * g' 0 0 * B - 2 * (v' ⬝ᵥ η)) / g' 1 0)
    (hr : -g 0 0 / g 1 0 = -g' 0 0 / g' 1 0) : g = g' ∧ v = v' := by
  obtain ⟨hc, hng⟩ := hsg g hg
  obtain ⟨hc', -⟩ := hsg g' hg'
  rw [div_eq_div_iff hc hc'] at hα hr
  have hac : g 0 0 * g' 1 0 = g' 0 0 * g 1 0 := by linear_combination -hr
  have hLogIdentity_68 : (v' ⬝ᵥ η) * g 1 0 = (v ⬝ᵥ η) * g' 1 0 := by
    have : 2 * ((v' ⬝ᵥ η) * g 1 0 - (v ⬝ᵥ η) * g' 1 0) = 0 := by
      linear_combination hα - 2 * B * hac
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  have hJ2 : J 1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hValueNeZero_34
  have hsq : g' 1 0 ^ 2 = g 1 0 ^ 2 ∨ g' 1 0 ^ 2 = -g 1 0 ^ 2 := by
    have hk : g' 1 0 ^ 2 * ((J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 -
        (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2) = g 1 0 ^ 2 * ((J 1 0 * g' 0 0 -
        J 0 0 * g' 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g' 1 0 ^ 2) := by
      linear_combination J 1 0 * (g' 1 0 * (J 1 0 * g 0 0 - J 0 0 * g 1 0) +
        g 1 0 * (J 1 0 * g' 0 0 - J 0 0 * g' 1 0)) * hac
    rcases powIdentity_487 hJImpl (hs hg) with h1 | h1 <;>
      rcases powIdentity_487 hJImpl (hs hg') with h1Impl | h1Impl <;> rw [h1, h1Impl] at hk
    · exact Or.inl (mul_right_cancel₀ hJ2 hk)
    · exact Or.inr (mul_right_cancel₀ hJ2 (by linear_combination hk))
    · exact Or.inr (mul_right_cancel₀ hJ2 (by linear_combination -hk))
    · exact Or.inl (mul_right_cancel₀ hJ2 (by linear_combination -hk))
  have hLe_107 : (g' 1 0 / g 1 0) ^ 4 = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 hc)]
    have e4 : ∀ x : ZMod p, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [e4, e4]
    rcases hsq with h | h <;> rw [h]
    ring
  have hu : v' - (g' 1 0 / g 1 0) • v = 0 := by
    by_contra hNeInProof
    apply hgen v hvImpl v' hv' _ hLe_107 hNeInProof
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    linear_combination hLogIdentity_68
  have hvv : v' = (g' 1 0 / g 1 0) • v := sub_eq_zero.1 hu
  have hCardBound_13 : g' 1 0 ^ 2 = g 1 0 ^ 2 := by
    have h := hMem_45 v' hv'
    rw [hvv, smul_dotProduct, dotProduct_smul, hMem_45 v hvImpl, smul_eq_mul, smul_eq_mul] at h
    have : ((g' 1 0 / g 1 0) ^ 2 - 1) * ν = 0 := by linear_combination h
    have hk := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hν)
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hc)] at hk
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hCardBound_13 with h | h
  · have ha : g 0 0 = g' 0 0 := by
      rw [h] at hac
      exact mul_right_cancel₀ hc hac
    refine ⟨matrixDetFinTwoEq_2 hJImpl hValueNeZero_34 h2 (hs hg) (hs hg') ha h.symm, ?_⟩
    rw [hvv, h, div_self hc, one_smul]
  · exfalso
    have ha : g' 0 0 = -g 0 0 := by
      rw [h] at hac
      have : (g' 0 0 + g 0 0) * g 1 0 = 0 := by linear_combination -hac
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right hc)
    have hneg : g' = -g := matrixDetFinTwoEq_2 hJImpl hValueNeZero_34 h2 (hs hg') (zModMembership_9 (hs hg))
      (by simp [ha]) (by simp [h])
    exact hng (hneg ▸ hg')

private theorem crossProductIdentity_3 {η ζ : Fin 3 → ZMod p} (hValueEqZero_55 : η ⬝ᵥ η = 0) (hValueEqZero_68 : ζ ⬝ᵥ ζ = 0)
    (hOneIdentity_27 : η ⬝ᵥ ζ = 1) (B σ t : ZMod p) :
    (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ (B • ζ + σ • η + t • crossProduct η ζ) =
      2 * B * σ - t ^ 2 ∧ (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ η = B := by
  have hCrossProductIdentity : crossProduct η ζ ⬝ᵥ crossProduct η ζ = -1 := by
    rw [cross_dot_cross, hValueEqZero_55, hValueEqZero_68, dotProduct_comm ζ η, hOneIdentity_27]
    ring
  have h1 : η ⬝ᵥ crossProduct η ζ = 0 := dot_self_cross η ζ
  have h2 : ζ ⬝ᵥ crossProduct η ζ = 0 := dot_cross_self η ζ
  have h1Impl : crossProduct η ζ ⬝ᵥ η = 0 := by rw [dotProduct_comm]; exact h1
  have h2' : crossProduct η ζ ⬝ᵥ ζ = 0 := by rw [dotProduct_comm]; exact h2
  have hDotProductCommIdentity : ζ ⬝ᵥ η = 1 := by rw [dotProduct_comm]; exact hOneIdentity_27
  constructor
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hValueEqZero_55, hValueEqZero_68, hCrossProductIdentity, h1, h2, h1Impl, h2', hOneIdentity_27, hDotProductCommIdentity]
    ring
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hValueEqZero_55, h1Impl, hDotProductCommIdentity]
    ring

theorem pBoundZMod : CorollariesCondition_366 := by
  intro argumentInProof_54 p _ K _ ψ J s V Z ν c hψ hp hJImpl hValueNeZero_34 hs hsne hsg hVneImpl hVc hν hMem_45 hZImpl hc
  classical
  have hEvalDistinct_3 := pBound_3 hp
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' (by omega)
  have htrImpl : J.trace = 0 := hJImpl.1
  have hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0 := by
    have hdetImpl := hJImpl.2.1
    have ringKrullDimInProof := htrImpl
    rw [Matrix.det_fin_two] at hdetImpl
    rw [Matrix.trace_fin_two] at ringKrullDimInProof
    intro h
    apply hdetImpl
    linear_combination J 0 0 * ringKrullDimInProof - h
  have hPolynomialIdentity_46 : (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hKmemImpl : ∀ κ : ZMod p, κ ^ 4 = 1 → κ ∈ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset :=
    fun κ h => by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]; exact h
  have hPolynomialNthRoots : ((V ∪ (V ×ˢ V ×ˢ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset).image
      fun w => w.2.1 - w.2.2 • w.1).filter (· ≠ 0)).card ≤ 36 + 36 * (36 * 4) := by
    refine (Finset.card_filter_le _ _).trans
      ((Finset.card_union_le _ _).trans (add_le_add hVc ?_))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul hVc (Nat.mul_le_mul hVc hPolynomialIdentity_46)
  obtain ⟨η, ζ, hValueEqZero_55, hValueEqZero_68, hOneIdentity_27, hgen⟩ := derivationIdentity ((V ∪ (V ×ˢ V ×ˢ
    (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset).image fun w => w.2.1 - w.2.2 • w.1).filter
      (· ≠ 0))
    (fun d hd => (Finset.mem_filter.1 hd).2) (by omega) h2
  have hVNeZeroDotProduct : ∀ v ∈ V, v ≠ 0 := fun v hvImpl h0 => hν (by rw [← hMem_45 v hvImpl, h0, zero_dotProduct])
  have hCrossProduct_4 : ∀ v ∈ V, v ⬝ᵥ η ≠ 0 := fun v hvImpl =>
    hgen v (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hvImpl, hVNeZeroDotProduct v hvImpl⟩)
  have hgen' : ∀ v ∈ V, ∀ v' ∈ V, ∀ κ : ZMod p, κ ^ 4 = 1 → v' - κ • v ≠ 0 →
      (v' - κ • v) ⬝ᵥ η ≠ 0 := fun v hvImpl v' hv' κ hκ hNeInProof =>
    hgen _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(v, v', κ), Finset.mem_product.2 ⟨hvImpl, Finset.mem_product.2 ⟨hv', hKmemImpl κ hκ⟩⟩, rfl⟩), hNeInProof⟩)
  obtain ⟨B, -, hMulLeT_2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert 0 (Z.image fun z => z ⬝ᵥ η)) (t := Finset.univ) (by
      rw [Finset.card_univ, ZMod.card]
      have := Finset.card_image_le (s := Z) (f := fun z => z ⬝ᵥ η)
      exact (Finset.card_insert_le _ _).trans_lt (by omega))
  have hB0 : B ≠ 0 := fun h => hMulLeT_2 (h ▸ Finset.mem_insert_self _ _)
  have hBZ : ∀ z ∈ Z, z ⬝ᵥ η ≠ B := fun z hz h =>
    hMulLeT_2 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hz, h⟩))
  by_contra hallImpl
  push Not at hallImpl
  obtain ⟨α, hα⟩ : ∃ α : SL(2, ZMod p) × (Fin 3 → ZMod p) → ZMod p,
      ∀ q, α q = (2 * q.1 0 0 * B - 2 * (q.2 ⬝ᵥ η)) / q.1 1 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : SL(2, ZMod p) × (Fin 3 → ZMod p) → ZMod p × ZMod p,
      ∀ q, χ q = (-q.1 0 0 / q.1 1 0, -2 * (q.2 ⬝ᵥ crossProduct η ζ) / q.1 1 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : SL(2, ZMod p) × (Fin 3 → ZMod p) → K,
      ∀ q, C q = c q.1 q.2 * ψ (-2 * B * (q.2 ⬝ᵥ ζ) / q.1 1 0) := ⟨_, fun _ => rfl⟩
  have onePoint_33 : ∀ σ t : ZMod p, ∑ q ∈ s ×ˢ V,
      (C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t)) * ψ (α q * σ) = 0 := by
    intro σ t
    obtain ⟨hxx, hMulEqLog_2⟩ := crossProductIdentity_3 hValueEqZero_55 hValueEqZero_68 hOneIdentity_27 B σ t
    have hxZImpl : B • ζ + σ • η + t • crossProduct η ζ ∉ Z := fun h => hBZ _ h hMulEqLog_2
    refine Eq.trans ?_ (hallImpl _ hxZImpl)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun v _ => ?_
    have hcg := (hsg g hg).1
    have hx : (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ v =
        B * (v ⬝ᵥ ζ) + σ * (v ⬝ᵥ η) + t * (v ⬝ᵥ crossProduct η ζ) := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm ζ, dotProduct_comm η, dotProduct_comm (crossProduct η ζ)]
    have hargImpl : (g 0 0 * (2 * B * σ - t ^ 2) - 2 * (B * (v ⬝ᵥ ζ) + σ * (v ⬝ᵥ η) +
        t * (v ⬝ᵥ crossProduct η ζ))) / g 1 0 = -2 * B * (v ⬝ᵥ ζ) / g 1 0 +
          (-g 0 0 / g 1 0 * t ^ 2 + -2 * (v ⬝ᵥ crossProduct η ζ) / g 1 0 * t) +
          (2 * g 0 0 * B - 2 * (v ⬝ᵥ η)) / g 1 0 * σ := by
      field_simp
      ring
    rw [hxx, hx, hargImpl]
    simp only [hC, hχ, hα, AddChar.map_add_eq_mul]
    ring
  obtain ⟨g₀, hg₀⟩ := hsne
  obtain ⟨v₀, hv₀⟩ := hVneImpl
  have hq₀ : (g₀, v₀) ∈ s ×ˢ V := Finset.mem_product.2 ⟨hg₀, hv₀⟩
  have evalIdentity_510 : ∀ t : ZMod p, ∑ q ∈ (s ×ˢ V).filter fun q => α q = α (g₀, v₀),
      C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t) = 0 := by
    intro t
    have hsplit : ∀ σ : ZMod p, ∑ f ∈ (s ×ˢ V).image α,
        (∑ q ∈ (s ×ˢ V).filter fun q => α q = f, C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t)) *
          ψ (f * σ) = 0 := by
      intro σ
      refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
        (fun q hq => Finset.mem_image_of_mem α hq) _).trans (onePoint_33 σ t))
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.1 hq).2]
    exact valueEqZero_1415 ψ hψ ((s ×ˢ V).image α)
      (fun f => ∑ q ∈ (s ×ˢ V).filter fun q => α q = f, C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t))
      hsplit (α (g₀, v₀)) (Finset.mem_image_of_mem α hq₀)
  have hEncardEqIndex : ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).card ≤ 144 := by
    have hsub : (s ×ˢ V).filter (fun q => α q = α (g₀, v₀)) ⊆ V.biUnion fun v =>
        (s.filter fun g => α (g, v) = α (g₀, v₀)).image fun g => (g, v) := by
      intro q hq
      obtain ⟨hqPImpl, hQBound_4⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq1Impl, hq2Impl⟩ := Finset.mem_product.1 hqPImpl
      exact Finset.mem_biUnion.2
        ⟨q.2, hq2Impl, Finset.mem_image.2 ⟨q.1, Finset.mem_filter.2 ⟨hq1Impl, hQBound_4⟩, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ v ∈ V, ((s.filter fun g => α (g, v) = α (g₀, v₀)).image fun g => (g, v)).card
        ≤ ∑ _v ∈ V, 4 := Finset.sum_le_sum fun v hvImpl => by
          refine Finset.card_image_le.trans ?_
          simp only [hα]
          exact filterBound_15 htrImpl hD hValueNeZero_34 h2 hs (fun g hg => (hsg g hg).1) hB0 (hCrossProduct_4 v hvImpl) _
      _ = 4 * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 144 := by omega
  have honeImpl : ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter (fun q => χ q = χ (g₀, v₀)) =
      {(g₀, v₀)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hqPImpl, hQBound_4⟩, hProdIdentity_10⟩
      obtain ⟨hq1Impl, hq2Impl⟩ := Finset.mem_product.1 hqPImpl
      simp only [hα, hχ, Prod.mk.injEq] at hQBound_4 hProdIdentity_10
      obtain ⟨h1, h2'⟩ := gIdentity_36 htrImpl hValueNeZero_34 h2 hs hsg hν hMem_45 hgen' hg₀ hq1Impl hv₀ hq2Impl
        hQBound_4.symm hProdIdentity_10.1.symm
      exact Prod.ext h1.symm h2'.symm
    · rintro rfl
      exact ⟨⟨hq₀, rfl⟩, rfl⟩
  have hS : ∑ q ∈ ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter
      (fun q => χ q = χ (g₀, v₀)), C q = 0 :=
    argumentInProof_54 p K ψ (((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).image χ)
      (fun z => ∑ q ∈ ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter (fun q => χ q = z), C q)
      hψ (powLtP_4 hp (Finset.card_image_le.trans hEncardEqIndex)) (fun t => by
        refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
          (fun q hq => Finset.mem_image_of_mem χ hq) _).trans (evalIdentity_510 t))
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [(Finset.mem_filter.1 hq).2])
      (χ (g₀, v₀)) (Finset.mem_image_of_mem χ (Finset.mem_filter.2 ⟨hq₀, rfl⟩))
  rw [honeImpl, Finset.sum_singleton, hC] at hS
  exact mul_ne_zero (hc g₀ hg₀ v₀ hv₀) (valueNeZero_222 ψ _) hS

end Corollaries
