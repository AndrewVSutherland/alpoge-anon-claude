import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

namespace MulEdivSelfLeLtEdivAddOneMulSelfTheory

theorem aevalIdentity_107 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem aevalIdentity_27 {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem aevalEqZero_122 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def MvPolynomialIsHomogeneousCondition_101 {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem intermediateFieldAdjoinInduction_2 {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : MvPolynomialIsHomogeneousCondition_101 (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', hAevalAevalDistinct, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [hAevalGtElim, hAevalAevalDistinct]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h hAevalGtElim
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', hAevalAevalDistinct, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [hAevalGtElim, hAevalAevalDistinct]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem mvPolynomialEqAlgebraMap {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, hAevalGtElim, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', hAevalAevalDistinct, hPQ'⟩ := intermediateFieldAdjoinInduction_2 (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [hAevalGtElim, hAevalAevalDistinct]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section Variety

variable {k : Type} [Field k] (V : ProjVariety k)

theorem aevalEqAlgebraMap_7 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coordImpl p = algebraMap _ V.FracFieldInProof (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracFieldInProof :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracFieldInProof).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.coordImpl = f := MvPolynomial.algHom_ext fun i => by
    simp [f, ProjVariety.coordImpl]
  rw [hf]
  rfl

theorem aevalIffIdeal (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coordImpl p = 0 ↔ p ∈ V.ideal := by
  rw [aevalEqAlgebraMap_7, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem constantCoeffEqZero_4 {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem insertEqIdeal [Algebra k ℂ] :
    insert 0 {y : Space (V.M + 1) | V.IsPointInProof y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, ProjVariety.IsPointInProof]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, constantCoeffEqZero_4 V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem spaceIsPoint [Algebra k ℂ] : IsClosedInsertCondition {y : Space (V.M + 1) | V.IsPointInProof y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [insertEqIdeal]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : Space (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => aevalEqZero_122 _ _ fun m => ?_⟩
    have hcyImpl : c • y = fun i => c * y i := rfl
    rw [hcyImpl, aevalIdentity_107 (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end Variety


theorem mvPolynomialIsHomogeneous_48 {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : ProjVariety k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (Space (N + 1)))
    (hS : MvPolynomialIsHomogeneousCondition_18 (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA dBImpl : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (IsNoetherianRingIsAlgebraicCondition : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (hAevalNeZero_4 : aeval x IsNoetherianRingIsAlgebraicCondition ≠ 0)
    (aevalInProof_86 : ∀ i, aeval x (A i) = t i * aeval x IsNoetherianRingIsAlgebraicCondition) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (tendstoInProof_16 : ∀ l, (b l).IsHomogeneous (1 + dBImpl)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (hb0Impl : aeval t (b 0) ≠ 0) (hideal_2 : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (evalRingHomInProof_6 : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : Space (V.M + 1) | V.IsPointInProof y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have integerInProof_19 : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have hAevalIdentity_78 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x IsNoetherianRingIsAlgebraicCondition ^ m * aeval t p := fun p m hp => by
    rw [aevalIdentity_27]
    have : (fun i => aeval x (A i)) = fun i => aeval x IsNoetherianRingIsAlgebraicCondition * t i :=
      funext fun i => by rw [aevalInProof_86]; exact mul_comm _ _
    rw [this, aevalIdentity_107 hp]
  have hMvPolynomialIsHomogeneous_2 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x IsNoetherianRingIsAlgebraicCondition ^ m * aeval t p := fun p m hp => by
    rw [aevalIdentity_27]
    have : (fun i => aeval x (a i)) = fun i => aeval x IsNoetherianRingIsAlgebraicCondition * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, aevalInProof_86]
      exact mul_comm _ _
    rw [this, aevalIdentity_107 hp]
  have hvan : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + dBImpl, 1 + dA, a, b, X 0 ^ dBImpl * aeval A (b 0), by omega, tendstoInProof_16, integerInProof_19, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, hAevalIdentity_78 _ _ (tendstoInProof_16 0),
      hMvPolynomialIsHomogeneous_2 G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hAevalNeZero_4) hb0Impl) (mul_ne_zero (pow_ne_zero _ hAevalNeZero_4) evalRingHomInProof_6)
  · intro y hy
    have hvImpl : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases hv0Impl : (fun i => aeval y (a i)) = 0
      · exact Or.inl hv0Impl
      · refine Or.inr ⟨hv0Impl, fun p hp => aevalEqZero_122 _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← aevalIdentity_27 y a]
        refine hvan y hy _ _ (hq.aeval a integerInProof_19) ?_
        rw [hMvPolynomialIsHomogeneous_2 _ _ hq, hideal_2 _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + dBImpl)) :=
        ((isHomogeneous_X _ _).mul ((tendstoInProof_16 l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((tendstoInProof_16 0).aeval A hA))
      have h0 := hvan y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, hAevalIdentity_78 _ _ (tendstoInProof_16 l), hAevalIdentity_78 _ _ (tendstoInProof_16 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [hvImpl, aevalIdentity_107 (tendstoInProof_16 l), ← aevalIdentity_27 y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ dBImpl * h0

theorem functionFieldEqMvPolynomial {k : Type} [Field k] (V : ProjVariety k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.functionFieldInProof), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.functionFieldInProof, (z : V.FracFieldInProof) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.FracFieldInProof)) := by
  obtain ⟨i0, hi0Impl⟩ := V.relevant
  have hcneImpl : ∀ j, X j ∉ V.ideal → V.coordImpl j ≠ 0 := fun j hj h0 =>
    hj ((aevalIffIdeal V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := hcneImpl i0 hi0Impl
  have hIntermediateFieldDistinct : ∀ i, V.coordImpl i / V.coordImpl i0 ∈ V.functionFieldInProof := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, hi0Impl, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.functionFieldInProof,
      ∀ i, (t i : V.FracFieldInProof) = V.coordImpl i / V.coordImpl i0 :=
    ⟨fun i => ⟨_, hIntermediateFieldDistinct i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.FracFieldInProof)) = fun i => (V.coordImpl i0)⁻¹ * V.coordImpl i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.functionFieldInProof) : V.FracFieldInProof) =
        (V.coordImpl i0)⁻¹ ^ m * aeval V.coordImpl p := by
      exact (comp_aeval_apply t V.functionFieldInProof.val p).trans
        ((congrArg (aeval · p) htc).trans (aevalIdentity_107 hp _ _))
    rw [← aevalIffIdeal, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.functionFieldInProof ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := hcneImpl j hj
    have : V.coordImpl i / V.coordImpl j = (t i : V.FracFieldInProof) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem mvPolynomialNeZero_36 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (ht1Impl : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (dBImpl : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + dBImpl)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨dBImpl, B, valuationSubringInProof_4, hB, _, hValuationSubringNonneg_3, hIsCoprimeEqOfMulLeftRight⟩ := mvPolynomialEqAlgebraMap (k := k)
    (fun i => φ (t i)) i0 (by rw [ht1Impl, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t valuationSubringInProof_4 := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact hIsCoprimeEqOfMulLeftRight l)
  have hAevalNeMapZero_4 : aeval t valuationSubringInProof_4 ≠ 0 := fun h0 => hValuationSubringNonneg_3 (by rw [hφ, h0, map_zero])
  refine ⟨dBImpl, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, ht1Impl, one_mul, hBt, hx0]
  · simpa [ht1Impl, hBt, hx0] using hAevalNeMapZero_4

theorem mvPolynomialNeAeval_3 {k : Type} [Field k] [Algebra k ℂ] (V : ProjVariety k)
    (Y : Model k V.functionFieldInProof)
    (S : Set (Space (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x S) (hG : G.IsHomogeneous g) (hGNotMemIdeal : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : Space (V.M + 1) | V.IsPointInProof y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, ht1Impl, ht0Impl, hgen⟩ := functionFieldEqMvPolynomial V
  obtain ⟨dA, A, IsNoetherianRingIsAlgebraicCondition, hA, _, hAevalNeZero_4, aevalInProof_86⟩ := mvPolynomialEqAlgebraMap (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.adjoin_x]; exact IntermediateField.mem_top)
  obtain ⟨dBImpl, b, tendstoInProof_16, hbt, hb0Impl⟩ := mvPolynomialNeZero_36 V.functionFieldInProof.val t i0 ht1Impl Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact mvPolynomialIsHomogeneous_48 V Y.x Y.x_zero S hS G g hG t dA dBImpl A IsNoetherianRingIsAlgebraicCondition hA hAevalNeZero_4 aevalInProof_86 b tendstoInProof_16 hbt hb0Impl
    (fun p hp m hm => (ht0Impl p m hm).2 hp) (fun h0 => hGNotMemIdeal ((ht0Impl G g hG).1 h0))

end MulEdivSelfLeLtEdivAddOneMulSelfTheory

theorem birationalInProof_15 : BirationalImpl := by
  intro k _ _ V Y S G g hS hG hGNotMemIdeal
  exact ⟨MulEdivSelfLeLtEdivAddOneMulSelfTheory.spaceIsPoint V, MulEdivSelfLeLtEdivAddOneMulSelfTheory.mvPolynomialNeAeval_3 V Y S G g hS hG hGNotMemIdeal⟩

end Arithmetic.Hyperbolic

