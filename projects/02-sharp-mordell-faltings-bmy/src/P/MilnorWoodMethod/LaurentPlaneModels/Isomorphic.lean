import P.MilnorWoodMethod.LaurentPlaneModels.Frames

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {R R' : Type} [CommRing R] [CommRing R']

theorem algebraMapEqHahnSeries_2 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem algebraMapIdentity_72 (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [algebraMapEqHahnSeries_2, HahnSeries.C_mul_eq_smul]

theorem mulIdentity_302 (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← algebraMapIdentity_72, ← algebraMapIdentity_72, mul_assoc]

theorem mulIdentity_579 (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← algebraMapIdentity_72, ← algebraMapIdentity_72, mul_left_comm]

theorem smulDefSubalgebraEq {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← algebraMapIdentity_72]
  rfl

theorem cardEqPow {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  algebraMapIdentity_72 c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem polynomialIdentity_6 {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def toFunMapAdd_14 (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := smulDefSubalgebraEq

theorem aevalEqRange_2 (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => algebraMapIdentity_72 _ _

theorem sumIdentity_162 {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : CardZModCondition k → R) (φ f : A) : ((existsMvPolynomialAeval_2 c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : CardZModCondition k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [existsMvPolynomialAeval_2, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    smulDefSubalgebraEq, Subalgebra.coe_mul]

def AbsoluteValueMvPolynomialCondition (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace AbsoluteValueMvPolynomialCondition
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem aevalIff : AbsoluteValueMvPolynomialCondition m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : AbsoluteValueMvPolynomialCondition m y) (hm : m ≤ m') : AbsoluteValueMvPolynomialCondition m' y := fun n hn => h n (by omega)

theorem add (hy : AbsoluteValueMvPolynomialCondition m y) (hz : AbsoluteValueMvPolynomialCondition m z) : AbsoluteValueMvPolynomialCondition m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem intermediateFieldGt (hy : AbsoluteValueMvPolynomialCondition m y) (hz : AbsoluteValueMvPolynomialCondition m z) : AbsoluteValueMvPolynomialCondition m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : AbsoluteValueMvPolynomialCondition m y) : AbsoluteValueMvPolynomialCondition m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem mprInProof {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, AbsoluteValueMvPolynomialCondition m (v i)) : AbsoluteValueMvPolynomialCondition m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (AbsoluteValueMvPolynomialCondition m) (fun _ _ => add) aevalIff h

theorem mul (hy : AbsoluteValueMvPolynomialCondition m y) (hz : AbsoluteValueMvPolynomialCondition m' z) : AbsoluteValueMvPolynomialCondition (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem coeffIdentity_39 (hy : AbsoluteValueMvPolynomialCondition m y) (hz : AbsoluteValueMvPolynomialCondition m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp hNeInProof => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) hNeInProof
  · by_contra hNeInProof
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul hNeInProof, right_ne_zero_of_mul hNeInProof, by simp only; omega⟩)

theorem succAevalIff (hy : AbsoluteValueMvPolynomialCondition m y) (h : y.coeff (-m) = 0) : AbsoluteValueMvPolynomialCondition (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | hNeInProof
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : AbsoluteValueMvPolynomialCondition m y) : AbsoluteValueMvPolynomialCondition m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end AbsoluteValueMvPolynomialCondition

theorem orderInProof_30 (y : R⸨X⸩) : AbsoluteValueMvPolynomialCondition (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem existsOrderToNat (y : R⸨X⸩) : ∃ m : ℕ, AbsoluteValueMvPolynomialCondition m y :=
  ⟨(-y.order).toNat, (orderInProof_30 y).mono (Int.self_le_toNat _)⟩

theorem orderIff_9 {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : AbsoluteValueMvPolynomialCondition m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem orderIdentity_13 {m : ℤ} {y : R⸨X⸩} (hy : AbsoluteValueMvPolynomialCondition m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((orderIff_9 (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end Arithmetic.MilnorWood.PointedCurveAlgebra

namespace Arithmetic.MilnorWood.GenusImpl.CoeffCondition_2
open PointedCurveAlgebra

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem arithmeticInProof_124 (h : CoeffCondition_2 k y) : AbsoluteValueMvPolynomialCondition k y := h.2

theorem ackMembership : CoeffCondition_2 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : CoeffCondition_2 k y) (hz : CoeffCondition_2 l z) : CoeffCondition_2 (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.arithmeticInProof_124.coeffIdentity_39 hz.arithmeticInProof_124, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.arithmeticInProof_124.mul hz.arithmeticInProof_124⟩

theorem pow (hy : CoeffCondition_2 k y) (n : ℕ) : CoeffCondition_2 (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using ackMembership
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : CoeffCondition_2 k y) : CoeffCondition_2 k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.arithmeticInProof_124.map ρ⟩

theorem coeffCondition_15 (hy : CoeffCondition_2 k y) (hz : AbsoluteValueMvPolynomialCondition (k - 1) z) : CoeffCondition_2 k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.arithmeticInProof_124.add (hz.mono (by omega))⟩

theorem lamNeZero [Nontrivial R] (hy : CoeffCondition_2 k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem orderIdentity_6 [Nontrivial R] (hy : CoeffCondition_2 k y) : y.order = -k :=
  orderIdentity_13 hy.arithmeticInProof_124 (by rw [hy.1]; exact one_ne_zero)

theorem coeffInProof_8 (hy : CoeffCondition_2 k y) (hz : AbsoluteValueMvPolynomialCondition k z) : AbsoluteValueMvPolynomialCondition (k - 1) (z - z.coeff (-k) • y) :=
  (hz.intermediateFieldGt (hy.arithmeticInProof_124.smul _)).succAevalIff (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end Arithmetic.MilnorWood.GenusImpl.CoeffCondition_2

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {R R' : Type} [CommRing R] [CommRing R']

def tagInProof (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem tagIdentity_4 (ρ : R →+* R') (y : R⸨X⸩) : tagInProof ρ y = y.map ρ := rfl

theorem tagIdentity_5 (ρ : R →+* R') (c : R) (y : R⸨X⸩) : tagInProof ρ (c • y) = ρ c • tagInProof ρ y := by
  ext; simp [tagIdentity_4]

theorem tagEqAlgebraMap (ρ : R →+* R') (c : R) :
    tagInProof ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), algebraMapIdentity_72, tagIdentity_5, map_one, ← algebraMapIdentity_72, mul_one]

theorem tagEqAeval (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    tagInProof ρ (aeval φ q) = aeval (tagInProof ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact tagEqAlgebraMap ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem sumMembership_28 (hvImpl : ∀ i ∈ s, CoeffCondition_2 (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    AbsoluteValueMvPolynomialCondition m (∑ i ∈ s, c i • v i) := AbsoluteValueMvPolynomialCondition.mprInProof fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact AbsoluteValueMvPolynomialCondition.aevalIff
  · exact ((hvImpl i hi).arithmeticInProof_124.mono (not_lt.1 h)).smul _

theorem coeffIdentity_43 (hw : InjOn w s) (hvImpl : ∀ i ∈ s, CoeffCondition_2 (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (hvImpl i hi).1, smul_eq_mul, mul_one]
  · intro j hj hNeInProof
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm hNeInProof
    · rw [(hvImpl j hj).2 _ (by omega), smul_zero]

theorem valueEqZero_587 (hw : InjOn w s) (hvImpl : ∀ i ∈ s, CoeffCondition_2 (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := hNeInProof; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((coeffIdentity_43 hw hvImpl hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem valueEqZero_614 (hw : InjOn w s) (hvImpl : ∀ i ∈ s, CoeffCondition_2 (w i) (v i))
    (h : AbsoluteValueMvPolynomialCondition m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  valueEqZero_587 hw hvImpl fun _ _ hm => h _ (by omega)

theorem valueEqZero_308 (hw : InjOn w s) (hvImpl : ∀ i ∈ s, CoeffCondition_2 (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  valueEqZero_614 (m := -1) hw hvImpl (h ▸ AbsoluteValueMvPolynomialCondition.aevalIff) i hi (by omega)

theorem coeffEqZero_41 (hw : InjOn w s) (hvImpl : ∀ i ∈ s, CoeffCondition_2 (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := hvImpl a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, CoeffCondition_2 (w i) (v i) := fun i hi => hvImpl i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, sumMembership_28 hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem monicInProof_2 {d : ℕ} (b : Fin d → ℂ) : (orderEqLeadingCoeff b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem natDegreeEqD {d : ℕ} (b : Fin d → ℂ) : (orderEqLeadingCoeff b).natDegree = d := by
  rw [orderEqLeadingCoeff, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem coeffIdentity_47 {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (orderEqLeadingCoeff b).coeff i = b i := by
  rw [orderEqLeadingCoeff, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem coeffEqD {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    orderEqLeadingCoeff (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [orderEqLeadingCoeff, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem injectiveInProof_79 {d : ℕ} : Function.Injective (orderEqLeadingCoeff : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← coeffIdentity_47 b, h, coeffIdentity_47]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem OrderEncardCondition.isomorphicImpl (h : OrderEncardCondition A γ) (h' : OrderEncardCondition A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem OrderEncardCondition.aEqZero (h : OrderEncardCondition A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : AbsoluteValueMvPolynomialCondition (-1) y) : y = 0 := by
  by_contra hNeInProof
  have h1 := (orderIff_9 hNeInProof).1 h0
  have h2 := h.1 y hy
  omega

theorem orderIffCoeffCondition {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, CoeffCondition_2 j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.orderIdentity_6, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | hNeInProof
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, CoeffCondition_2.ackMembership⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => hNeInProof (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, cardEqPow _ hy, ?_, AbsoluteValueMvPolynomialCondition.smul _ ((orderIff_9 hNeInProof).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem aevalEqEval_5 (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end Arithmetic.MilnorWood.PointedCurveAlgebra
