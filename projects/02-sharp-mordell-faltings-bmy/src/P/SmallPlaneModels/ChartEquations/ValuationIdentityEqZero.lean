module
public import P.SmallPlaneModels.ChartEquations.Isomorphic2
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationIdentityDistinct

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem valuationIdentityEqOne_10 (P : valuationSubringInProof k L) {a b : k} (hx : P.1 (x - algebraMap k L a) < 1)
    (hy : P.1 (y - algebraMap k L b) < 1) (h0 : aevalAeval x y G = 0)
    (hG : P.1 (aevalAeval x y (derivative G)) = 1) (htop : adjoin k {x, y} = ⊤) :
    P.valuationIdentity (x - algebraMap k L a) = 1 := by
  set t := x - algebraMap k L a with ht
  set A := Algebra.adjoin k ({x, y} : Set L)
  have hconst (c : k) : P.1 (algebraMap k L c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (P.2.2 c hc).le
  have hLamIdentity_2 : P.1 x ≤ 1 := by
    rw [show x = t + algebraMap k L a by rw [ht]; ring]
    exact (P.1.map_add _ _).trans (max_le hx.le (hconst a))
  have hMaxBound_3 : P.1 y ≤ 1 := by
    rw [show y = (y - algebraMap k L b) + algebraMap k L b by ring]
    exact (P.1.map_add _ _).trans (max_le hy.le (hconst b))
  have hAv : ∀ f ∈ A, P.1 f ≤ 1 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      exacts [hLamIdentity_2, hMaxBound_3]
    | algebraMap c => exact hconst c
    | add f g _ _ hf hg => exact (P.1.map_add _ _).trans (max_le hf hg)
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_le_one' hf hg
  have hCoeffMemComap (p : k[X][Y]) : aevalAeval x y p ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n q =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
      exact mul_mem (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k x))
        (pow_mem (Algebra.subset_adjoin (by simp)) n)
  let B : Subalgebra k L :=
    { carrier := {z | ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A}
      mul_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert mul_mem hz₁ hz₂ using 1; ring⟩
      add_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert add_mem (mul_mem hz₁ hh₂) (mul_mem hz₂ hh₁) using 1; ring⟩
      algebraMap_mem' c :=
        ⟨1, one_mem A, map_one _, by rw [mul_one]; exact Subalgebra.algebraMap_mem A c⟩ }
  have hmemB (z : L) : z ∈ B ↔ ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A := Iff.rfl
  have hOneBound_30 : ∀ z ∈ B, P.1 z ≤ 1 := by
    intro z hz
    obtain ⟨h, _, hvImpl, houseInProof_9⟩ := (hmemB z).1 hz
    simpa [hvImpl] using hAv _ houseInProof_9
  have hinv : ∀ h ∈ A, P.1 h = 1 → h⁻¹ ∈ B := by
    intro h hh hvImpl
    have h0 : h ≠ 0 := by rintro rfl; simp at hvImpl
    exact ⟨h, hh, hvImpl, by rw [inv_mul_cancel₀ h0]; exact one_mem A⟩
  have hAB : ∀ f ∈ A, f ∈ B := fun f hf => ⟨1, one_mem A, map_one _, by rwa [mul_one]⟩
  have htBImpl : t ∈ B :=
    hAB _ (sub_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem A a))
  obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, y - algebraMap k L b = t * w := by
    obtain ⟨U, hU⟩ : ∃ U, G = C (G.eval (C b)) + (X - C (C b)) * U :=
      ⟨_, by rw [← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    obtain ⟨V, hV⟩ : ∃ V, G.eval (C b) = C (G.evalEval a b) + (X - C a) * V :=
      ⟨_, by rw [evalEval, ← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    have hc : G.evalEval a b = 0 := by
      by_contra hNeInProof
      have := aevalAevalLtOne P hx hy G
      rw [h0, zero_sub, Valuation.map_neg, P.2.2 _ hNeInProof] at this
      exact lt_irrefl _ this
    have hd : derivative G = U + (X - C (C b)) * derivative U := by
      conv_lhs => rw [hU]
      rw [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X,
        derivative_C]
      ring
    have hSizeNonneg : P.1 (aevalAeval x y U) = 1 := by
      have toFunFinsupp : aevalAeval x y (derivative G) =
          aevalAeval x y U + (y - algebraMap k L b) * aevalAeval x y (derivative U) := by
        rw [hd, map_add, map_mul, map_sub, aevalAeval_Y, aevalAeval_C, aeval_C]
      refine (P.1.map_eq_of_sub_lt (x := aevalAeval x y (derivative G)) ?_).trans hG
      rw [hG, toFunFinsupp, sub_add_cancel_left, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_right' (hAv _ (hCoeffMemComap _))).trans_lt hy
    have hU0Impl : aevalAeval x y U ≠ 0 := by intro e; simp [e] at hSizeNonneg
    rw [hU, map_add, map_mul, map_sub, aevalAeval_C, aevalAeval_Y, aevalAeval_C, aeval_C, hV,
      map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C, hc, map_zero, zero_add] at h0
    refine ⟨-aeval x V * (aevalAeval x y U)⁻¹,
      mul_mem (neg_mem (hAB _ (by simpa using hCoeffMemComap (C V)))) (hinv _ (hCoeffMemComap U) hSizeNonneg), ?_⟩
    field_simp
    linear_combination h0
  have hS1 : ∀ f ∈ A, ∃ c : k, ∃ f' ∈ B, f = algebraMap k L c + t * f' := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      · exact ⟨a, 1, one_mem B, by rw [ht]; ring⟩
      · exact ⟨b, w, hwB, by rw [← hw]; ring⟩
    | algebraMap c => exact ⟨c, 0, zero_mem B, by rw [mul_zero, add_zero]⟩
    | add f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      exact ⟨c + d, f' + g', add_mem hf' hg', by rw [map_add]; ring⟩
    | mul f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      refine ⟨c * d, algebraMap k L c * g' + algebraMap k L d * f' + t * f' * g',
        add_mem (add_mem (mul_mem (B.algebraMap_mem c) hg') (mul_mem (B.algebraMap_mem d) hf'))
          (mul_mem (mul_mem htBImpl hf') hg'), by rw [map_mul]; ring⟩
  have hS2 : ∀ z ∈ B, ∃ c : k, ∃ z' ∈ B, z = algebraMap k L c + t * z' := by
    intro z hz
    obtain ⟨h, submoduleSubfield_5, hh1Impl, houseInProof_9⟩ := (hmemB z).1 hz
    obtain ⟨ch, h', hh', hh⟩ := hS1 h submoduleSubfield_5
    obtain ⟨cf, f', hf', hf⟩ := hS1 _ houseInProof_9
    have hch : algebraMap k L ch ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      rw [hh, map_zero, zero_add, map_mul] at hh1Impl
      exact ((mul_le_of_le_one_right' (hOneBound_30 h' hh')).trans_lt hx).ne hh1Impl
    have h0Impl : h ≠ 0 := by rintro rfl; simp at hh1Impl
    refine ⟨cf / ch, (f' - algebraMap k L (cf / ch) * h') * h⁻¹,
      mul_mem (sub_mem hf' (mul_mem (B.algebraMap_mem _) hh')) (hinv h submoduleSubfield_5 hh1Impl), ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination algebraMap k L ch * hf - algebraMap k L cf * hh
  have hValuationIdentityEqBy_5 : ∀ n : ℕ, ∀ z ∈ B, z ≠ 0 → P.valuationIdentity z < n → P.valuationIdentity t ∣ P.valuationIdentity z := by
    intro n
    induction n with
    | zero =>
      intro z hz _ hn
      have := (P.vAddIffValuation z).2 (hOneBound_30 z hz)
      omega
    | succ n ih =>
      intro z hz hz0Impl hn
      obtain ⟨c, z', hz', rfl⟩ := hS2 z hz
      rcases eq_or_ne c 0 with rfl | hc
      · rw [map_zero, zero_add] at hz0Impl hn ⊢
        have ht0Impl : t ≠ 0 := left_ne_zero_of_mul hz0Impl
        have hHzDistinct : z' ≠ 0 := right_ne_zero_of_mul hz0Impl
        rw [P.orderIdentity_2 ht0Impl hHzDistinct] at hn ⊢
        have := (P.valuationIdentityPos ht0Impl).2 hx
        exact dvd_add dvd_rfl (ih z' hz' hHzDistinct (by push_cast at hn; omega))
      · have hvImpl : P.1 (algebraMap k L c + t * z') = 1 := by
          rw [P.1.map_eq_of_sub_lt (x := algebraMap k L c), P.2.2 c hc]
          rw [add_sub_cancel_left, map_mul, P.2.2 c hc]
          exact (mul_le_of_le_one_right' (hOneBound_30 z' hz')).trans_lt hx
        simp [valuationSubringInProof.valuationIdentity, hvImpl]
  have hallImpl : ∀ z : L, z ≠ 0 → P.valuationIdentity t ∣ P.valuationIdentity z := by
    intro z hz
    have hmem : z ∈ adjoin k {x, y} := by rw [htop]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hmem
    have hs0 : s ≠ 0 := by rintro rfl; simp at hz
    have hr0 : r ≠ 0 := by rintro rfl; simp at hz
    have key : ∀ f ∈ A, f ≠ 0 → P.valuationIdentity t ∣ P.valuationIdentity f := fun f hf rEqZero =>
      hValuationIdentityEqBy_5 ((P.valuationIdentity f).toNat + 1) f (hAB f hf) rEqZero (by push_cast; omega)
    rw [div_eq_mul_inv, P.orderIdentity_2 hr0 (inv_ne_zero hs0), ← zpow_neg_one, P.valuationIdentityIdentity]
    exact dvd_add (key r hr hr0) (dvd_mul_of_dvd_right (key s hs hs0) _)
  exact Int.eq_one_of_dvd_one ((P.vAddIffValuation t).2 hx.le) (P.withZeroIdentity.2.1 ▸ hallImpl _ P.withZeroIdentity.2.2)

end

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]
variable {x y : L} {G : k[X][Y]}

theorem MvPolynomialSubtypeCondition.valuationIdentityEqOne_2 {P : valuationSubringInProof k L} (h : MvPolynomialSubtypeCondition x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) :
    P.valuationIdentity (x - algebraMap k L (P.ev x)) = 1 := by
  exact valuationIdentityEqOne_10 P (valuationSubringInProof.specMapIdentity P h.1)
    (valuationSubringInProof.specMapIdentity P (oneBound_18 P hG h0 h.1)) h0 h.2 htop

theorem valueEqZero_1302 {P : valuationSubringInProof k L} {a : k} (h : P.valuationIdentity (x - algebraMap k L a) = 1) :
    CoeffSubfieldCondition k x ∧ valuationIdentity_12 k x P = 0 := by
  have ht0Impl : x - algebraMap k L a ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at h
  have hsep : CoeffSubfieldCondition k (x - algebraMap k L a) :=
    ⟨transcendentalIffRange.2 fun ⟨c, hc⟩ => by rw [← hc, P.algebraMapEqZero] at h; exact zero_ne_one h, isSeparableInProof P h⟩
  have hd (z : L) : derivationRatFunc k z x = derivationRatFunc k z (x - algebraMap k L a) := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  refine ⟨(iffMulIdentityOneIdentity hsep).2 ?_, ?_⟩
  · rw [hd, oneIdentity_3 hsep]
    exact one_ne_zero
  · rw [valuationIdentity_12, hd, (valuationIdentityDistinct_2 P ht0Impl (by rw [h]; simp)).2, h, sub_self]

theorem MvPolynomialSubtypeCondition.valuationIdentityEqZero_3 {P : valuationSubringInProof k L} (h : MvPolynomialSubtypeCondition x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) : valuationIdentity_12 k x P = 0 :=
  (valueEqZero_1302 (h.valuationIdentityEqOne_2 hG h0 htop)).2

end Arithmetic.CurveReduction
