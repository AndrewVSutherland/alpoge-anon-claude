import P.DiophantineApplications.SectorPacking.CutOutInWeight

noncomputable section
namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction.BinaryValues Arithmetic.Deduction.SectorPacking

namespace OfAlgHomApplyExistsRatGtTheory

def natDegreeNeEval {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem evalEqAdd_6 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (natDegreeNeEval a b c d 0) = a * x 0 + b * x 1 := by
  simp [natDegreeNeEval]

@[simp] theorem evalEqAdd_7 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (natDegreeNeEval a b c d 1) = c * x 0 + d * x 1 := by
  simp [natDegreeNeEval]

theorem mvPolynomialIdentity_23 {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem aevalEqAlgHom_4 {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (natDegreeNeEval a' b' c' d')).comp (aeval (natDegreeNeEval a b c d)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, mvPolynomialIdentity_23, evalEqAdd_6,
      evalEqAdd_7, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem mvPolynomialLeOne_5 {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem mvPolynomialLeOne_18 {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (natDegreeNeEval a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (mvPolynomialLeOne_5 _ _) (mvPolynomialLeOne_5 _ _))

theorem polynomialLeNatDegree {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem mulEqOne_68 (p : cardCharZero) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem mulEqOne_72 {R : Type*} [CommRing R] (p : cardCharZero) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (mulEqOne_68 p)
  push_cast at h
  exact h

def totalDegreeInProof_3 (p : cardCharZero) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem addIdentity_578 (p : cardCharZero) (w : ℤ × ℤ) :
    p.a * (totalDegreeInProof_3 p w).1 + p.b * (totalDegreeInProof_3 p w).2 = w.1 ∧ p.c * (totalDegreeInProof_3 p w).1 + p.d * (totalDegreeInProof_3 p w).2 = w.2 :=
  ⟨by simp only [totalDegreeInProof_3]; linear_combination w.1 * mulEqOne_68 p,
    by simp only [totalDegreeInProof_3]; linear_combination w.2 * mulEqOne_68 p⟩

theorem injectiveInProof_201 (p : cardCharZero) : Function.Injective (totalDegreeInProof_3 p) := fun w w' h => by
  have h1 := addIdentity_578 p w
  have h2 := addIdentity_578 p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem addIdentityMem {p : cardCharZero} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ arithmeticDeduction p.α) :
    (((totalDegreeInProof_3 p w).1 : ℚ), ((totalDegreeInProof_3 p w).2 : ℚ)) ∈ p.set := by
  have h := addIdentity_578 p w
  have e1 : (p.a : ℚ) * ((totalDegreeInProof_3 p w).1 : ℚ) + p.b * ((totalDegreeInProof_3 p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((totalDegreeInProof_3 p w).1 : ℚ) + p.d * ((totalDegreeInProof_3 p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ arithmeticDeduction p.α
  rw [e1, e2]
  exact hw

def binaryPolynomial_49 (p : cardCharZero) : Fin 2 → BinaryPolynomial := natDegreeNeEval (p.a : ℚ) p.b p.c p.d

def binaryPolynomial_20 (p : cardCharZero) : Fin 2 → BinaryPolynomial :=
  natDegreeNeEval (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem aevalEqAlgHom (p : cardCharZero) : (aeval (binaryPolynomial_20 p)).comp (aeval (binaryPolynomial_49 p)) = AlgHom.id ℚ BinaryPolynomial :=
  aevalEqAlgHom_4 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * mulEqOne_72 (R := ℚ) p,
      by linear_combination y * mulEqOne_72 (R := ℚ) p⟩

theorem aevalEqAlgHom_2 (p : cardCharZero) : (aeval (binaryPolynomial_49 p)).comp (aeval (binaryPolynomial_20 p)) = AlgHom.id ℚ BinaryPolynomial :=
  aevalEqAlgHom_4 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * mulEqOne_72 (R := ℚ) p,
      by linear_combination y * mulEqOne_72 (R := ℚ) p⟩

def subst (p : cardCharZero) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (aeval (binaryPolynomial_20 p)) (aeval (binaryPolynomial_49 p)) (aevalEqAlgHom p) (aevalEqAlgHom_2 p)

theorem addIdentity_1285 (p : cardCharZero) (z : ℚ × ℚ) : finsuppEqAdd (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [finsuppEqAdd, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, binaryPolynomial_20, evalEqAdd_6, evalEqAdd_7]
  simp

theorem addIdentityEq_3 (p : cardCharZero) (w : ℤ × ℤ) :
    finsuppEqAdd (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((totalDegreeInProof_3 p w).1 : ℚ), ((totalDegreeInProof_3 p w).2 : ℚ)) := by
  rw [addIdentity_1285]
  refine Prod.ext ?_ ?_ <;> simp only [totalDegreeInProof_3] <;> push_cast <;> ring

theorem totalDegreeIdentity_17 (p : cardCharZero) (f : BinaryPolynomial) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (polynomialLeNatDegree _ (mvPolynomialLeOne_18 _ _ _ _) f) ?_
  have h : aeval (binaryPolynomial_49 p) (subst p f) = f := AlgHom.congr_fun (aevalEqAlgHom_2 p) f
  calc f.totalDegree = (aeval (binaryPolynomial_49 p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := polynomialLeNatDegree _ (mvPolynomialLeOne_18                     _ _ _ _) _

theorem valueEqZero_839 (p : cardCharZero) : finsuppEqAdd (subst p) 0 = 0 := by
  rw [addIdentity_1285]
  simp

theorem existsAddIdentityLinearCombination (p : cardCharZero) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, finsuppEqAdd (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [addIdentity_1285]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * mulEqOne_72 (R := ℚ) p
  · linear_combination (z.2 : ℚ) * mulEqOne_72 (R := ℚ) p

theorem addIdentityLinearCombinationSubset (p : cardCharZero) : p.set ⊆ finsuppEqAdd (subst p) '' arithmeticDeduction p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [addIdentity_1285]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * mulEqOne_72 (R := ℚ) p
  · linear_combination z.2 * mulEqOne_72 (R := ℚ) p

theorem h0MulLeMulOfNonnegRightSubset {q α : ℝ} (hq : 0 < q) (hQBound_4 : q ≤ α) : arithmeticDeduction q ⊆ arithmeticDeduction α := by
  rintro z ⟨h0, h1⟩
  have h0Impl : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right hQBound_4 hx)⟩

theorem monoElim (hR : BinaryPolynomialTotalDegreeCondition_5) (hC : BinaryPolynomialInjOnCondition) {g : BinaryPolynomial} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α → 0 ≤ val g z) (hnt : ¬ ValFrameCondition g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (hQBound_4 : (q : ℝ) ≤ α) : IsHomogeneousEvalCondition_2 g (arithmeticDeduction q) := by
  have hsub := h0MulLeMulOfNonnegRightSubset (by exact_mod_cast hq) hQBound_4
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem irrationalInvPos_2 (hL : BinaryPolynomialCondition) (hR : BinaryPolynomialTotalDegreeCondition_5) (hY : SubmoduleMatrixCondition_3) (hC : BinaryPolynomialInjOnCondition)
    {g : BinaryPolynomial} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α → 0 ≤ val g z) (hnt : ¬ ValFrameCondition g)
    (hd : 3 ≤ g.totalDegree) : IsHomogeneousEvalCondition_2 g (arithmeticDeduction α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans hq1Impl
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right hq1Impl hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (monoElim hR hC hinj hnn hnt hd (by exact_mod_cast hq) hq2Impl.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h0Impl : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have e3Impl : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact monoElim hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem arithmeticDeductionTotalDegree (hL : BinaryPolynomialCondition) (hTr : MatrixCondition_5) (hR : BinaryPolynomialTotalDegreeCondition_5) (hY : SubmoduleMatrixCondition_3)
    (hC : BinaryPolynomialInjOnCondition) {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} (hnt : ¬ ValFrameCondition f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : cardCharZero) (hp : p.set ⊆ S) : IsHomogeneousEvalCondition_2 f p.set := by
  obtain ⟨logHeightLeFinrank, -, -, consValFinOne, -, -, hspImpl⟩ := hTr (subst p) f (arithmeticDeduction p.α) (valueEqZero_839 p)
  have hvalImpl : ∀ w : ℤ × ℤ, val (subst p f) w = val f (totalDegreeInProof_3 p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [logHeightLeFinrank, addIdentityEq_3]
  refine (hL f).1 _ _ (addIdentityLinearCombinationSubset p) (hspImpl (existsAddIdentityLinearCombination p)
    (irrationalInvPos_2 hL hR hY hC p.pos ?_ ?_ (fun h => hnt (consValFinOne h)) (by rw [totalDegreeIdentity_17]; exact hd)))
  · intro w hw w' hw' h
    rw [hvalImpl, hvalImpl] at h
    exact injectiveInProof_201 p (hinj (hp (addIdentityMem hw)) (hp (addIdentityMem hw')) h)
  · intro w hw
    rw [hvalImpl]
    exact hnn _ (hp (addIdentityMem hw))

end OfAlgHomApplyExistsRatGtTheory

open OfAlgHomApplyExistsRatGtTheory in
theorem surjOnInProof_3 : MatrixConditionCondition_26 := by
  intro hL hTr hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, errInProof_14⟩ := hS
  have hnt : ¬ ValFrameCondition f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List cardCharZero, (∀ p ∈ Q, p.set ⊆ S) → IsHomogeneousEvalCondition_2 f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (arithmeticDeductionTotalDegree hL hTr hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (errInProof_14 z).1 hz) (hU P fun p hp z hz => (errInProof_14 z).2 ⟨p, hp, hz⟩)

end Arithmetic.Deduction.AnySector
