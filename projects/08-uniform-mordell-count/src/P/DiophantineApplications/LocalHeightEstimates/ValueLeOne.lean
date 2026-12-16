module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition3
public import P.DiophantineApplications.LocalHeightEstimates.MatrixDerivative

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

namespace MemMapRangeIterateMapZeroTheory

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def subringInProof_310 : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def subringInProof_421 : Subring F[X] := (mapRingHom (subringInProof_310 w hw).subtype).range

private lemma subringIffCoeff_4 {p : F[X]} : p ∈ subringInProof_421 w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [subringInProof_421, mem_map_range, Subring.range_subtype]
  rfl

private lemma derivativeMemSubring {p : F[X]} (hp : p ∈ subringInProof_421 w hw) : derivative p ∈ subringInProof_421 w hw := by
  rw [subringIffCoeff_4] at *
  intro n
  rw [coeff_derivative]
  exact (subringInProof_310 w hw).mul_mem (hp _)
    ((subringInProof_310 w hw).add_mem (natCast_mem (subringInProof_310 w hw) n) (subringInProof_310 w hw).one_mem)

private lemma ratFuncMembership_2 {a : F} (ha : w a ≤ 1) : C a ∈ subringInProof_421 w hw := by
  rw [subringIffCoeff_4]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma evalBoundInProof_2 {p : F[X]} (hp : p ∈ subringInProof_421 w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (subringInProof_310 w hw).subtype p').eval c =
      (subringInProof_310 w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma detMemSubring_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ subringInProof_421 w hw) :
    M.det ∈ subringInProof_421 w hw ∧ ∀ i j, M.adjugate i j ∈ subringInProof_421 w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (subringInProof_310 w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma subringMembership_97 (hT : ∀ l l' a, T l l' a ∈ subringInProof_421 w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    matrixDerivative_2 m T l k a ∈ subringInProof_421 w hw := by
  have hC := ratFuncMembership_2 w hw hm
  obtain ⟨hdetImpl, hadj⟩ := detMemSubring_2 w hw (matrixInProof_406 m T) fun i j => hT i j 0
  have hSpanGtWithLp : ∀ l a, matrixInProof_443 m T l a ∈ subringInProof_421 w hw := fun l a => by
    simp only [matrixInProof_443, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (subringInProof_421 w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, matrixInProof_440 m T l a ∈ subringInProof_421 w hw := fun l a => by
    simp only [matrixInProof_440, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (subringInProof_421 w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (subringInProof_421 w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (subringInProof_421 w hw).mul_mem (derivativeMemSubring w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact hSpanGtWithLp l a
  | succ k ih =>
    simp only [matrixDerivative_2]
    refine (subringInProof_421 w hw).add_mem ((subringInProof_421 w hw).sub_mem
      ((subringInProof_421 w hw).mul_mem (derivativeMemSubring w hw (ih a)) hdetImpl)
      ((subringInProof_421 w hw).mul_mem ((subringInProof_421 w hw).mul_mem (natCast_mem (subringInProof_421 w hw) _) (ih a))
        (derivativeMemSubring w hw hdetImpl)))
      (Subring.sum_mem _ fun b _ => (subringInProof_421 w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valueEqC (hV : DerivationValuationCondition) (O : pointsImpl F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, valueImpl O (x + y) = valueImpl O x + valueImpl O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, valueImpl O (x * y) = valueImpl O x * valueImpl O y) ∧
    ∀ c : F, valueImpl O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : MatrixIsSymmHermiteHermiteData F K) (O : pointsImpl F K)

private def ValueCondition_2 (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (valueImpl O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma ValueCondition_2.tendstoBound {f : K} (hf : ValueCondition_2 w 𝓑 O f) : ValueCondition_2 w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma ValueCondition_2.valueCondition {f : K} (hf : f ∈ O.1) (hvImpl : w (valueImpl O f) ≤ 1)
    (hd : ValueCondition_2 w 𝓑 O (𝓑.D f)) : ValueCondition_2 w 𝓑 O f
  | 0 => ⟨hf, hvImpl⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma ValueCondition_2.const (hV : DerivationValuationCondition) {c : F} (hc : w c ≤ 1) :
    ValueCondition_2 w 𝓑 O (algebraMap F K c) := by
  refine ValueCondition_2.valueCondition (O.2.1 c) (by rwa [(valueEqC hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (valueEqC hV O).2.2, map_zero]
  exact zero_le_one

private lemma ValueCondition_2.add (hV : DerivationValuationCondition) (hw : IsNonarchimedean w) {f g : K}
    (hf : ValueCondition_2 w 𝓑 O f) (hg : ValueCondition_2 w 𝓑 O g) : ValueCondition_2 w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(valueEqC hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma ValueCondition_2.mul (hV : DerivationValuationCondition) (hw : IsNonarchimedean w) {f g : K}
    (hf : ValueCondition_2 w 𝓑 O f) (hg : ValueCondition_2 w 𝓑 O g) : ValueCondition_2 w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have rEqZero : f ∈ O.1 ∧ w (valueImpl O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (valueImpl O g) ≤ 1 := hg 0
    refine ⟨mul_mem rEqZero.1 hg0.1, ?_⟩
    change w (valueImpl O (f * g)) ≤ 1
    rw [(valueEqC hV O).2.1 _ rEqZero.1 _ hg0.1, map_mul]
    nlinarith [rEqZero.2, hg0.2, w.nonneg (valueImpl O f), w.nonneg (valueImpl O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.tendstoBound
    have h2 := ih hg hf.tendstoBound
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(valueEqC hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma ValueCondition_2.pow (hV : DerivationValuationCondition) (hw : IsNonarchimedean w) {f : K}
    (hf : ValueCondition_2 w 𝓑 O f) (k : ℕ) : ValueCondition_2 w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact ValueCondition_2.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem regAtEqMvPolynomial (hV : DerivationValuationCondition) (O : pointsImpl F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ valueImpl O (aeval t p) = p.eval (valueImpl O t) := by
  obtain ⟨haddImpl, hmul, hc⟩ := valueEqC hV O
  have hpowImpl : ∀ n : ℕ, t ^ n ∈ O.1 ∧ valueImpl O (t ^ n) = valueImpl O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, haddImpl _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (hpowImpl n).1, by rw [hmul _ ha _ (hpowImpl n).1, hc, (hpowImpl n).2]⟩

private theorem valueIdentity_4 (hV : DerivationValuationCondition) (O : pointsImpl F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valueImpl O (∑ i ∈ s, f i) = ∑ i ∈ s, valueImpl O (f i) := by
  classical
  obtain ⟨haddImpl, -, hc⟩ := valueEqC hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [haddImpl _ (hf a) _ ih.1, ih.2]⟩

private theorem valueEqTable_2 (hV : DerivationValuationCondition) (𝓑 : MatrixIsSymmHermiteHermiteData F K) (O : pointsImpl F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (hSpanGtWithLp : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    valueImpl O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (matrixDerivative_2 𝓑.m 𝓑.table l k a).eval (valueImpl O 𝓑.t) * valueImpl O (𝓑.ω a)) /
        (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := valueEqC hV O
  have hiterImpl : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact hSpanGtWithLp l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have integerInProof_21 : ∀ n : ℕ, aeval 𝓑.t (matrixDet_12 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      valueImpl O (aeval 𝓑.t (matrixDet_12 𝓑.m 𝓑.table) ^ n) =
        (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := regAtEqMvPolynomial hV O ht (matrixDet_12 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have htermImpl : ∀ a, aeval 𝓑.t (matrixDerivative_2 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (regAtEqMvPolynomial hV O ht _).1 (hω a)
  have h := congrArg (valueImpl O) (aevalIdentity_187 𝓑 l k)
  rw [hmul _ (integerInProof_21 (k + 1)).1 _ (hiterImpl k), (integerInProof_21 (k + 1)).2,
    (valueIdentity_4 hV O Finset.univ _ htermImpl).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (regAtEqMvPolynomial hV O ht _).1 _ (hω a), (regAtEqMvPolynomial hV O ht _).2]

theorem valueLeOne_2 (hV : DerivationValuationCondition) (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ) (O : pointsImpl F K)
    (hP : MvPolynomialLenData 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (htwImpl : w (valueImpl O 𝓑.t) ≤ 1) (valueInProof_7 : ∀ a, w (valueImpl O (𝓑.ω a)) ≤ 1)
    (tableInProof_17 : w ((matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.CardCarrier) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (valueImpl O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨hMem_2, hdisc, hAevalEqAlgebraMap_3⟩ := hP
  have hOMembership_3 : 𝓑.t ∈ O.1 := (hAevalEqAlgebraMap_3 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (hAevalEqAlgebraMap_3 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have hSpanGtWithLp : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (hAevalEqAlgebraMap_3 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ≠ 0 := hdisc
  have aevalEqEvalEval : ∀ l k a, matrixDerivative_2 𝓑.m 𝓑.table l k a ∈ subringInProof_421 w hw := fun l k a =>
    subringMembership_97 w hw 𝓑.m 𝓑.table (fun l l' a => (subringIffCoeff_4 w hw).2 (hT l l' a)) hm l k a
  have hValueConditionEqBy : ∀ l, ValueCondition_2 w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact hSpanGtWithLp l
      | succ j ih => rw [Function.iterate_succ_apply']; exact hMem_2 _ ih
    refine ⟨hk, ?_⟩
    rw [valueEqTable_2 hV 𝓑 O hMem_2 hOMembership_3 hω hSpanGtWithLp hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (matrixDerivative_2 𝓑.m 𝓑.table l k a).eval (valueImpl O 𝓑.t) *
        valueImpl O (𝓑.ω a)) ≤ 1 :=
      (subringInProof_310 w hw).sum_mem fun a _ => (subringInProof_310 w hw).mul_mem (evalBoundInProof_2 w hw (aevalEqEvalEval l k a) htwImpl)
        (valueInProof_7 a)
    have hpowImpl : w ((matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) tableInProof_17
    have h0 := pow_nonneg (w.nonneg ((matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (matrixDerivative_2 𝓑.m 𝓑.table l k a).eval (valueImpl O 𝓑.t) *
        valueImpl O (𝓑.ω a))]
  have hValueConditionEqBy_2 : ValueCondition_2 w 𝓑 O 𝓑.t := by
    refine ValueCondition_2.valueCondition hOMembership_3 htwImpl ?_
    rw [𝓑.hOneIdentity, ← (algebraMap F K).map_one]
    exact ValueCondition_2.const hV (by simp)
  exact ((hValueConditionEqBy_2.pow hV hw _).mul hV hw (hValueConditionEqBy b.1)) n

end Dual

end MemMapRangeIterateMapZeroTheory

end Corollaries.Curves
