module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory
variable {K : Type} [Field K]

theorem surjectiveMulVec_2 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have h3 := LinearMap.finrank_range_le s.mulVecLin
  have h4 := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at h1 h3 h4
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

theorem xIdentity_61 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, h₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot' (f := s.mulVecLin)).2 hs))
  rw [LinearMap.range_eq_top.2 ht, finrank_top] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega) ▸ hx : x ∈ LinearMap.range s.mulVecLin)

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem matrixEqTrunc_5 (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    matrixInProof_66 g q e *ᵥ (symPowMatrix g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [matrixInProof_66, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)),
    Matrix.mul_one]

theorem valueEqZero_474 {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  constructor
  · intro h j hj
    simpa [trunc, mulVec, dotProduct, Fin.val_inj] using congrFun h ⟨j, hj⟩
  · intro h
    funext i
    show ∑ j, trunc K q e i j * y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [trunc]
    split_ifs with hij
    · rw [h j (by have := i.2; omega), mul_zero]
    · rw [zero_mul]

theorem xEqMatrix (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = symPowMatrix g e *ᵥ y :=
  ⟨(symPowMatrix g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)), one_mulVec]⟩

theorem matrixMatrixLtE_2 (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j))).degree < e := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (matrixMatrixLtE g j))

private theorem infinitePlaceIdentity {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (rowPolynomial g 0 ^ (i : ℕ) * rowPolynomial g 1 ^ (m + q - 1 - i)) =
      rowPolynomial g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b hab => by simpa [Fin.ext_iff] using hab) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · have := i.2
    rw [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩), C_0, zero_mul]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

theorem analyticAtNeAnalyticOrderNatAt (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : matrixInProof_66 g q (m + q) *ᵥ prodGt (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = rowPolynomial g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := xEqMatrix hg (prodGt (m + q) f)
  have hz := (valueEqZero_474 (q := q)).1 (by rw [← matrixEqTrunc_5 hg, ← hy, h])
  exact ⟨_, matrixMatrixLtE_2 g _, (fIdentity_4 hf (matrixMatrixLtE_2 g y) (by rw [hy, matrixEqProdGt_2])).trans (infinitePlaceIdentity y hz)⟩

theorem matrixEqZero_62 (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    matrixInProof_66 g q (m + q) *ᵥ prodGt (m + q) (rowPolynomial g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := xEqMatrix hg (prodGt m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by have := i.2; omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : rowPolynomial g 0 ^ q * u = ∑ i, C (y i) * (rowPolynomial g 0 ^ (i : ℕ) * rowPolynomial g 1 ^ (m + q - 1 - i)) := by
    rw [infinitePlaceIdentity y hy, fIdentity_4 hu (matrixMatrixLtE_2 g z) (by rw [hz, matrixEqProdGt_2])]
    simp [y]
  rw [key, ← matrixEqProdGt_2, matrixEqTrunc_5 hg, valueEqZero_474]
  exact hy

theorem matrixMatrixNeZero (hg : g.det ≠ 0) : rowPolynomial g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [rowPolynomial] at h0 h1
  simp [det_fin_two, h0, h1]

theorem isCoprimeMatrixMatrix {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (rowPolynomial g 0) (rowPolynomial g' 0) := by
  set c := g' 0 0 * g 0 1 - g 0 0 * g' 0 1 with hc'
  have hc : c ≠ 0 := fun h0 => h (by rw [hc'] at h0; linear_combination -h0)
  refine ⟨C (g' 0 0 / c), C (-g 0 0 / c), ?_⟩
  have e1 := congrArg C (show g' 0 0 / c * g 0 0 + -g 0 0 / c * g' 0 0 = 0 by ring)
  have e2 := congrArg C (show g' 0 0 / c * g 0 1 + -g 0 0 / c * g' 0 1 = 1 by rw [← div_self hc, hc']; ring)
  simp only [map_add, map_mul, map_zero, map_one] at e1 e2
  simp only [rowPolynomial]
  linear_combination X * e1 + e2
end One

section addNatInProof
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem univBound_7 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, rowPolynomial (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => natDegreeLeN _ _ _)

include hg in
theorem matrixEqZero_52 {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    matrixInProof_66 (g v) (q v) (e + ∑ w, q w) *ᵥ prodGt _ ((∏ w, rowPolynomial (g w) 0 ^ q w) * u) = 0 := by
  have hs : e + ∑ w, q w = (e + ∑ w ∈ Finset.univ.erase v, q w) + q v := by
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact matrixEqZero_62 (hg v) (q v) (degreeLtAdd (univBound_7 q v) hu)

include hg in
theorem countEqProd (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, matrixInProof_66 (g v) (q v) (e + ∑ w, q w) *ᵥ prodGt _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, rowPolynomial (g w) 0 ^ q w) * u := by
  classical
  by_cases rEqZero : f = 0
  · exact ⟨0, by simp, by simp [rEqZero]⟩
  have hdivImpl : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = rowPolynomial (g v) 0 ^ q v * u := by
    intro v
    have hN : e + ∑ w ∈ Finset.univ.erase v, q w + q v = e + ∑ w, q w := by
      rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact analyticAtNeAnalyticOrderNatAt (hg v) (q := q v) (m := e + ∑ w ∈ Finset.univ.erase v, q w)
      (hN ▸ hf) (hN ▸ h v)
  obtain ⟨u, hu⟩ : (∏ w, rowPolynomial (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (isCoprimeMatrixMatrix (matrixInProof_15 hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := hdivImpl v; ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  have hP : ∀ w, rowPolynomial (g w) 0 ^ q w ≠ 0 := fun w => pow_ne_zero _ (matrixMatrixNeZero (hg w))
  have hu0 : u ≠ 0 := by rintro rfl; exact rEqZero (by rw [hu, mul_zero])
  have hdegImpl : ∀ w, (rowPolynomial (g w) 0).natDegree = if g w 0 0 = 0 then 0 else 1 := fun w => by
    split_ifs with h0 <;> simp [rowPolynomial, h0]
  have hfd : f.natDegree = ∑ w, q w * (rowPolynomial (g w) 0).natDegree + u.natDegree := by
    rw [hu, natDegree_mul (Finset.prod_ne_zero_iff.2 fun w _ => hP w) hu0, natDegree_prod _ _ fun w _ => hP w]
    simp only [natDegree_pow]
  rw [← natDegree_lt_iff_degree_lt hu0]
  have hlt := (natDegree_lt_iff_degree_lt rEqZero).2 hf
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, hvImpl⟩ := hinf
    obtain ⟨u', hu', hPolynomialIdentity_13⟩ := hdivImpl v
    have hCoeffEqHu : u' ≠ 0 := by rintro rfl; exact rEqZero (by rw [hPolynomialIdentity_13, mul_zero])
    have h1 : f.natDegree = u'.natDegree := by
      simp [hPolynomialIdentity_13, natDegree_mul (hP v) hCoeffEqHu, hdegImpl, hvImpl]
    have h2 := (natDegree_lt_iff_degree_lt hCoeffEqHu).2 hu'
    have h3 : ∑ w, q w * (rowPolynomial (g w) 0).natDegree = ∑ w ∈ Finset.univ.erase v, q w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdegImpl, if_pos hvImpl, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hNeInProof : g w 0 0 ≠ 0 := fun h0 => matrixInProof_15 (Finset.ne_of_mem_erase hw) (by simp [h0, hvImpl])
      rw [hdegImpl, if_neg hNeInProof, mul_one]
    omega
  · push Not at hinf
    have h3 : ∑ w, q w * (rowPolynomial (g w) 0).natDegree = ∑ w, q w :=
      Finset.sum_congr rfl fun w _ => by rw [hdegImpl, if_neg (hinf w), mul_one]
    omega
end addNatInProof

end ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory
