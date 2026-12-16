import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.CoprimeSelfAddRightCoprimeOneRightTheory
open HahnSeries (single)

variable {R : Type} [CommRing R]

theorem hahnSeriesCoeffZero {R₁ : Type} [CommRing R₁] {a b : ℕ} {y z : R₁⸨X⸩}
    {F : MvPolynomial (Fin 2) R₁} (h : MvPolynomialAevalCondition_4 a b y z F) : SupportConditionAevalCondition a b y z F :=
  ⟨h.2, fun i j => by rw [h.1]; rfl⟩


theorem coeffCondition_21 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {y : R⸨X⸩} (hy : CoeffCondition_2 k y) :
    CoeffCondition_2 k (y.map ρ) :=
  ⟨by simp [hy.1], fun n hn => by simp [hy.2 n hn]⟩

theorem aevalIdentity_337 {R' : Type} [CommRing R'] (ρ : R →+* R') (y z : R⸨X⸩)
    (F : MvPolynomial (Fin 2) R) :
    aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ F) = (aeval ![y, z] F).map ρ := by
  have h1 : (BaseChange.toFunAlgebraMap ρ).comp (algebraMap R R⸨X⸩) = (algebraMap R' R'⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp [BaseChange.arithmeticGenusEq, algebraMapEqHahnSeries, BaseChange.singleIdentity_28]
  have h2 : (fun i => BaseChange.toFunAlgebraMap ρ (![y, z] i)) = ![y.map ρ, z.map ρ] := by
    funext i; fin_cases i <;> rfl
  rw [show (aeval ![y, z] F).map ρ = BaseChange.toFunAlgebraMap ρ (aeval ![y, z] F) from rfl, aeval_def, aeval_def,
    MvPolynomial.hom_eval₂, h1, h2, MvPolynomial.eval₂_map]

theorem mvPolynomialInProof_220 {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : MvPolynomialAevalCondition_4 a b y z F) :
    MvPolynomialAevalCondition_4 a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => h.2 m ?_⟩
  · rw [aevalIdentity_337, h.1, ← BaseChange.arithmeticGenusEq, map_zero]
  · have e : MvPolynomial.map ρ F - X 1 ^ a + X 0 ^ b = MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) := by
      simp
    rw [e] at hm
    exact MvPolynomial.support_map_subset _ _ hm

def ExpCardCondition (a b N : ℕ) (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ m ∈ P.support, m 0 * a + m 1 * b ≤ N

theorem ExpCardCondition.mono {a b N N' : ℕ} {P : MvPolynomial (Fin 2) R} (h : ExpCardCondition a b N P) (hN : N ≤ N') :
    ExpCardCondition a b N' P :=
  fun m hm => (h m hm).trans hN

theorem mvPolynomialInProof_384 (a b : ℕ) (c : R) : ExpCardCondition a b 0 (C c : MvPolynomial (Fin 2) R) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

theorem mvPolynomialInProof_389 (a b : ℕ) (i : Fin 2) :
    ExpCardCondition a b (if i = 0 then a else b) (X i : MvPolynomial (Fin 2) R) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with h
  · subst h; fin_cases i <;> simp
  · exact absurd rfl hm

theorem ExpCardCondition.add {a b N : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : ExpCardCondition a b N P)
    (hQ : ExpCardCondition a b N Q) : ExpCardCondition a b N (P + Q) := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hP m h, hQ m h]

theorem ExpCardCondition.existsCharZeroIsAlgClosed {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : ExpCardCondition a b N P) :
    ExpCardCondition a b N (-P) :=
  fun m hm => hP m (by rwa [MvPolynomial.support_neg] at hm)

theorem ExpCardCondition.intermediateFieldGt {a b N : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : ExpCardCondition a b N P)
    (hQ : ExpCardCondition a b N Q) : ExpCardCondition a b N (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.existsCharZeroIsAlgClosed

theorem ExpCardCondition.mul {a b N M : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : ExpCardCondition a b N P)
    (hQ : ExpCardCondition a b M Q) : ExpCardCondition a b (N + M) (P * Q) := by
  classical
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hm)
  have e₁ := hP m₁ h₁
  have e₂ := hQ m₂ h₂
  simp only [Finsupp.add_apply, add_mul]
  linarith

theorem ExpCardCondition.pow {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : ExpCardCondition a b N P) (n : ℕ) :
    ExpCardCondition a b (n * N) (P ^ n) := by
  induction n with
  | zero => simpa using mvPolynomialInProof_384 a b (1 : R)
  | succ n ih => rw [pow_succ]; exact (ih.mul hP).mono (by rw [add_mul, one_mul])

theorem ExpCardCondition.mprInProof {a b N : ℕ} {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) R)
    (h : ∀ i ∈ s, ExpCardCondition a b N (P i)) : ExpCardCondition a b N (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ExpCardCondition.accCard {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : ExpCardCondition a b N P) :
    ExpCardCondition a b N (bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] P) := by
  classical
  rw [P.as_sum, map_sum]
  refine ExpCardCondition.mprInProof _ _ fun m hm => ?_
  have e : bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) =
      C (P.coeff m) * ((X 0) ^ m 0 * (X 1 - 1) ^ m 1) := by
    rw [show bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) =
      aeval ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) from rfl,
      aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [MvPolynomial.algebraMap_eq]
  rw [e]
  have h1 : ExpCardCondition a b b (X 1 - 1 : MvPolynomial (Fin 2) R) :=
    (by simpa using mvPolynomialInProof_389 (R := R) a b 1 : ExpCardCondition a b b _).intermediateFieldGt
      ((by simpa using mvPolynomialInProof_384 (R := R) a b 1 : ExpCardCondition a b 0 _).mono (Nat.zero_le _))
  have h0 : ExpCardCondition a b a (X 0 : MvPolynomial (Fin 2) R) := by simpa using mvPolynomialInProof_389 (R := R) a b 0
  refine ((mvPolynomialInProof_384 a b _).mul ((h0.pow (m 0)).mul (h1.pow (m 1)))).mono ?_
  have := hP m hm
  rw [zero_add]
  exact this

theorem mvPolynomialInProof_911 (a b n : ℕ) :
    ExpCardCondition a b (n * b) ((X 1 - 1 : MvPolynomial (Fin 2) R) ^ (n + 1) - X 1 ^ (n + 1)) := by
  have h1 : ExpCardCondition a b b (X 1 : MvPolynomial (Fin 2) R) := by simpa using mvPolynomialInProof_389 (R := R) a b 1
  have hc : ExpCardCondition a b b (X 1 - 1 : MvPolynomial (Fin 2) R) :=
    h1.intermediateFieldGt ((by simpa using mvPolynomialInProof_384 (R := R) a b 1 : ExpCardCondition a b 0 _).mono (Nat.zero_le _))
  induction n with
  | zero =>
    have e : (X 1 - 1 : MvPolynomial (Fin 2) R) ^ (0 + 1) - X 1 ^ (0 + 1) = C (-1) := by simp
    rw [e]; exact (mvPolynomialInProof_384 a b _).mono (Nat.zero_le _)
  | succ n ih =>
    have e : (X 1 - 1 : MvPolynomial (Fin 2) R) ^ (n + 1 + 1) - X 1 ^ (n + 1 + 1) =
        (X 1 - 1) * ((X 1 - 1) ^ (n + 1) - X 1 ^ (n + 1)) - X 1 ^ (n + 1) := by ring
    rw [e]
    refine (hc.mul ih).mono (le_of_eq (by ring)) |>.intermediateFieldGt ?_
    exact (h1.pow (n + 1)).mono (le_of_eq (by ring))

theorem supportLtMul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {F : MvPolynomial (Fin 2) R}
    (hF : ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b) :
    ∀ m ∈ (bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have e : bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] F - X 1 ^ (n + 1) + X 0 ^ b =
      bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (F - X 1 ^ (n + 1) + X 0 ^ b) + ((X 1 - 1) ^ (n + 1) - X 1 ^ (n + 1)) := by
    simp only [map_add, map_sub, map_pow, bind₁_X_right]
    simp
    ring
  have hw : ExpCardCondition (n + 1) b ((n + 1) * b - 1) (F - X 1 ^ (n + 1) + X 0 ^ b) :=
    fun m hm => by have := hF m hm; omega
  have hw' := (hw.accCard).add ((mvPolynomialInProof_911 (R := R) (n + 1) b n).mono
    (show n * b ≤ (n + 1) * b - 1 by rw [add_mul, one_mul]; omega))
  intro m hm
  rw [e] at hm
  have := hw' m hm
  have : 0 < (n + 1) * b := Nat.mul_pos ha hb
  omega

theorem coeffCondition_29 {k : ℕ} {y : R⸨X⸩} (hk : 0 < k) (hy : CoeffCondition_2 k y) : CoeffCondition_2 k (y + 1) := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp [HahnSeries.coeff_one, hy.1, show (-(k : ℤ)) ≠ 0 by omega]
  · simp [HahnSeries.coeff_one, hy.2 n hn, show n ≠ 0 by omega]

theorem coprimeInProof_5 (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)


end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.CoprimeSelfAddRightCoprimeOneRightTheory
