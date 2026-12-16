import P.ArithmeticMiyaokaYau.GaloisStablePoints.Points

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace hunitCastNeZero

variable {v : AbsoluteValue AlgebraicClosureCarrier ℝ}

theorem infinitePlaceLeLogHeight (hvImpl : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → AlgebraicClosureCarrier) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sumLtOne (hvImpl : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → AlgebraicClosureCarrier)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def ValuationCondition (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (f : Polynomial AlgebraicClosureCarrier) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem valuationCondition_4 (hvImpl : IsNonarchimedean v) {f g : Polynomial AlgebraicClosureCarrier} (hf : ValuationCondition v f)
    (hg : ValuationCondition v g) : ValuationCondition v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact infinitePlaceLeLogHeight hvImpl _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem valuationCondition_15 : ValuationCondition v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem valuationConditionLagrange (hvImpl : IsNonarchimedean v) {x y : AlgebraicClosureCarrier} (hy : v y = 1)
    (hxy : v (x - y) = 1) : ValuationCondition v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (hvImpl _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem lagrangeLtOne (hvImpl : IsNonarchimedean v) {s : ℕ} {b : Fin s → AlgebraicClosureCarrier} (hb : ArithmeticCondition_199 v b)
    (w : Fin s → AlgebraicClosureCarrier) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine sumLtOne hvImpl _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have hgood : ValuationCondition v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (ValuationCondition v) (fun _ _ => valuationCondition_4 hvImpl) valuationCondition_15 fun j hj => ?_
    exact valuationConditionLagrange hvImpl (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (hgood n)).trans_lt (hw i)

end hunitCastNeZero

open hunitCastNeZero in
theorem hunitCastNeZero : ArithmeticCondition_237 := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨hvImpl, t, ht, hvl⟩ := hab
  have hAlgebraMapNeZero : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : AlgebraicClosureCarrier) < 1 := by
    have h := hvl ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (hAlgebraMapNeZero _) (P.lt l) ht
  have hS := hu.fin v hvImpl (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k).coeff n := by
    intro γ n
    have hmapImpl : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k).map
        (γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.intermediateFieldAlgebraicNumbers γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.zMod_5 γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) hmapImpl
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := lagrangeLtOne hvImpl hunit _ hw n
    rw [← hc, hvl] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [hvl]
    exact Real.rpow_le_rpow (hAlgebraMapNeZero _) (P.top l c hc1) ht.le
  have hvalImpl : v (((P.p l : ℕ) : AlgebraicClosureCarrier) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : AlgebraicClosureCarrier) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine infinitePlaceLeLogHeight hvImpl _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : AlgebraicClosureCarrier) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact hvalImpl

end Arithmetic.Parshin.PluricanonicalDegree
