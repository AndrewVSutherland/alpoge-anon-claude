import P.TranscendenceValuations.ProjectiveEndomorphisms.NumberFieldCardCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.LogHeightLogHeightEqZeroOfSubsingleton
set_option autoImplicit false

namespace EffectiveElimination.C
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.PolynomialElimination SubmoduleMatrixCondition Height
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (affineHeightImpl modularFormCard affineHeightEqLogHeight_2)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem monoLeSucc {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (arithmeticInProof_13 a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.ackBound (a := 4)).mul h))).lamInProof_2
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem xLePow {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded a p) (l : a ≤ b) : Bounded b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem boundedDegreeRename_10 {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : Bounded g p) :
    Bounded g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (renameEqSupport_3 i p).trans_le h.2⟩
theorem charZeroInProof_2 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
theorem gen {P : SubringMvPolynomialCarrier (Option γ)} (h : EqvAddSubmonoidCondition g P) (c : γ → AlgebraicClosureCarrier) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra AlgebraicClosureCarrier Ω] {a : Ω}
    (t : ¬IsAlgebraic AlgebraicClosureCarrier a) : ∃ μ, Bounded (arithmeticInProof_13 g g) μ ∧ isHomogeneousMemAlgebraMap c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra AlgebraicClosureCarrier Ω'] (b : Ω'), Polynomial.aeval b (isHomogeneousMemAlgebraMap c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap AlgebraicClosureCarrier Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap AlgebraicClosureCarrier Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, y1Impl, y2, hRLeY⟩ := h
  have := charZeroInProof_2 Ω
  obtain ⟨μ, R, r1, r2, addBound, zMod_4⟩ := EffectiveElimination.uNeFinrank _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap AlgebraicClosureCarrier Ω (c j)) y1Impl y2
  refine ⟨μ, xLePow r1 (Nat.sub_le _ _), fun z => r2 ((polynomialEqAeval_11 a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := charZeroInProof_2 Ω'
  rw [hRLeY, hRLeY]
  exact zMod_4 Ω' _ (fun z => n ((polynomialEqAeval_11 b).trans z)) fun r m => (polynomialEqAeval_11 b).symm.trans (by
    rw [show isHomogeneousMemAlgebraMap c r = 0 from by_contra fun z => t ⟨_, z, (polynomialEqAeval_11 a).trans (addBound r m).2⟩, map_zero])
theorem aevalNeZero_72 (d : MatrixDetCondition_4) {μ : MvPolynomial γ ℤ} (h : Bounded g μ) : EqvAddSubmonoidCondition (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : valuationSubringInProof (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, boundedDegreeRename_10 Sum.inr_injective h, fun Ω _ c => aevalIdentity_421 c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem dimIdentity {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, Bounded g r) :
    EqvAddSubmonoidCondition g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => boundedDegreeRename_10 Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [AevalElimCondition, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem existsCharZeroIsAlgClosed (d : MatrixDetCondition_4) {P : SubringMvPolynomialCarrier γ} (h : EqvAddSubmonoidCondition g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : SubringMvPolynomialCarrier γ, EqvAddSubmonoidCondition (2 * arithmeticInProof_13 g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, y1Impl, y2, hRLeY⟩ := h
  obtain ⟨μ, R, r1, r2, addBound, zMod_4⟩ := EffectiveElimination.uNeFinrank _ ι κ F g g Y c y1Impl y2
  have a := d.and (aevalNeZero_72 d (xLePow r1 (Nat.sub_le _ _))) (dimIdentity fun r m => (addBound r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (addBound r m).2⟩, fun Ω _ _ _ c' u p => n ((hRLeY F c).2 ((zMod_4 Ω c' u.1 u.2).1 ((hRLeY Ω c').1 p)))⟩
theorem aevalIdentity_45 (K : modularFormCard) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * affineHeightImpl ![1, (x : AlgebraicClosureCarrier)] := by
  rw [show ![1, (x : AlgebraicClosureCarrier)] = fun i => ((![1, x] i : K.F) : AlgebraicClosureCarrier) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), affineHeightEqLogHeight_2,
    mul_div_cancel₀ _ (ProjectiveDynamics.finrankStrictBound_2 K.F).ne']
theorem affineHeightLeAdd_2 (n : ℕ) : affineHeightImpl ![1, (n : AlgebraicClosureCarrier)] ≤ n + 1 := by
  have := logHeightLeFinrank_41 (K := (modularFormCard.gen ![0]).F) n
  rw [aevalIdentity_45] at this
  exact le_of_mul_le_mul_left this (ProjectiveDynamics.finrankStrictBound_2 _)
theorem affineHeightBound_21 [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : Bounded g μ) {c : γ → AlgebraicClosureCarrier} (n : isHomogeneousMemAlgebraMap c μ ≠ 0) {a : AlgebraicClosureCarrier}
    (h : (isHomogeneousMemAlgebraMap c μ).eval a = 0) : affineHeightImpl ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, affineHeightImpl ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : modularFormCard) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F AlgebraicClosureCarrier a' ∧ c = algebraMap K.F AlgebraicClosureCarrier ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, modularFormCard.genMembership _ none⟩, fun j => ⟨_, modularFormCard.genMembership _ (some j)⟩, rfl, rfl⟩
  rw [← aevalIdentityPolynomialEq] at n h
  have := pNeNatDegree b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F AlgebraicClosureCarrier).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [aevalIdentity_45] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (ProjectiveDynamics.finrankStrictBound_2 _)

theorem topEqAlg : ContainsSpecialLinearCardCondition_2 := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc AlgebraicClosureCarrier), ¬IsAlgebraic AlgebraicClosureCarrier t :=
    ⟨algebraMap (RatFunc AlgebraicClosureCarrier) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, prodEqMul, maxLeMaxRightMap⟩ := gen d c ht
  have e := monoLeSucc (Le.subInProof_2 (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize arithmeticInProof_13 g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := cMFieldProperties 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.subInProof_2 (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(isHomogeneousMemAlgebraMap c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (natDegreeLeTotalDegree_4.trans (m1.1.trans (cMFieldProperties 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots prodEqMul).2
      (by_contra fun z => ht (al _ t ((maxLeMaxRightMap AlgebraicClosureCarrier a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, affineHeightImpl ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((affineHeightBound_21 m1 prodEqMul ((Polynomial.mem_roots prodEqMul).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end EffectiveElimination.C
