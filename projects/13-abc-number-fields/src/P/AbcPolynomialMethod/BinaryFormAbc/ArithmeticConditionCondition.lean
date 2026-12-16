import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace MvPolynomialIsHomogeneousCondition_17

variable {R : Type} [CommRing R]

lemma polynomialIdentity_22 (j : R) : mvPolynomialDvdAeval j (X 0) = X 0 - C j * X 1 := by
  simp [mvPolynomialDvdAeval]

lemma algebraMapEqEq (j : R) : mvPolynomialDvdAeval j (X 1) = X 1 := by
  simp [mvPolynomialDvdAeval]

lemma polynomialIdentity_15 (j a : R) : mvPolynomialDvdAeval j (C a) = C a := by
  simp [mvPolynomialDvdAeval, algebraMap_eq]

lemma addIdentity_500 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPolynomialDvdAeval j (p + q) =
    mvPolynomialDvdAeval j p + mvPolynomialDvdAeval j q := by
  simp [mvPolynomialDvdAeval]

lemma mulIdentity_251 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPolynomialDvdAeval j (p * q) =
    mvPolynomialDvdAeval j p * mvPolynomialDvdAeval j q := by
  simp [mvPolynomialDvdAeval]

lemma mvPolynomialIdentity_23 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma rangeCoeffIdentity_13 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    rangeCoeff (mvPolynomialDvdAeval j G) (x + j * y) y = rangeCoeff G x y := by
  unfold rangeCoeff mvPolynomialDvdAeval
  rw [mvPolynomialIdentity_23]
  congr 2
  funext i
  fin_cases i <;> simp

lemma rangeCoeffIdentity_12 (j : R) (G : MvPolynomial (Fin 2) R) :
    rangeCoeff (mvPolynomialDvdAeval j G) 0 1 = rangeCoeff G (-j) 1 := by
  have h := rangeCoeffIdentity_13 j G (-j) 1
  simpa using h

lemma mvPolynomialIsHomogeneous_11 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (mvPolynomialDvdAeval j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold mvPolynomialDvdAeval
  exact h

lemma mvPolynomialInductionOnEq_2 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (mvPolynomialDvdAeval j G) = mvPolynomialDvdAeval (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialIdentity_15]
  | add p q hp hq => simp [addIdentity_500, hp, hq]
  | mul_X p n hp =>
    rw [mulIdentity_251, map_mul, hp, map_mul, mulIdentity_251, map_X]
    fin_cases n <;> simp [polynomialIdentity_22, algebraMapEqEq]

lemma polynomialIdentityAlgebraMapEqEq (j : R) : mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j (X 0)) = X 0 := by
  rw [polynomialIdentity_22]
  simp [mvPolynomialDvdAeval, algebraMap_eq]

lemma gIdentity_15 (j : R) (G : MvPolynomial (Fin 2) R) : mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialIdentity_15]
  | add p q hp hq => simp [addIdentity_500, hp, hq]
  | mul_X p n hp =>
    rw [mulIdentity_251, mulIdentity_251, hp]
    fin_cases n
    · show p * mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j (X 0)) = p * X 0
      rw [polynomialIdentityAlgebraMapEqEq]
    · simp [algebraMapEqEq]

end MvPolynomialIsHomogeneousCondition_17

open MvPolynomialIsHomogeneousCondition_17 in
theorem arithmeticInProof_47 : Arithmetic.BinaryForms.MvPolynomialIsHomogeneousCondition_17 := by
  intro R _ j G
  exact ⟨mvPolynomialIsHomogeneous_11 j G, rangeCoeffIdentity_13 j G, rangeCoeffIdentity_12 j G,
    fun S _ f => mvPolynomialInductionOnEq_2 f j G, gIdentity_15 j G⟩

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def NumberFieldMvPolynomialCondition_108 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → rangeCoeff G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, varLocalHeight (G.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)

def ArithmeticConditionCondition_30 : Prop := MvPolynomialIsHomogeneousCondition_21 → CharZeroMvPolynomialCondition_23 → NumberFieldPolynomialCondition_4 → NumberFieldMvPolynomialCondition_108

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace NumberFieldMvPolynomialCondition_36

theorem rangeCoeffEqCoeff {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : rangeCoeff G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [rangeCoeff, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeInProof
    have hdegImpl : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hNeInProof
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end NumberFieldMvPolynomialCondition_36

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace ArithmeticCondition_184

theorem mulIdentity_251 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    mvPolynomialDvdAeval j (a * b) = mvPolynomialDvdAeval j a * mvPolynomialDvdAeval j b := by
  unfold mvPolynomialDvdAeval
  exact map_mul _ a b

theorem unfoldMapDvdDvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    mvPolynomialDvdAeval j a ∣ mvPolynomialDvdAeval j b := by
  unfold mvPolynomialDvdAeval
  exact map_dvd _ h

theorem isUnitInProof_60 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (mvPolynomialDvdAeval j a) := by
  unfold mvPolynomialDvdAeval
  exact h.map _

end ArithmeticCondition_184

open ArithmeticCondition_184 in
theorem hbackMulIdentity : ArithmeticCondition_184 := by
  intro hA K _ j G hG x hx
  have hinv : mvPolynomialDvdAeval j (mvPolynomialDvdAeval (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hback : mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j G) = G := (hA K j G).2.2.2.2
  have hd : mvPolynomialDvdAeval (-j) x * mvPolynomialDvdAeval (-j) x ∣ G := by
    rw [← mulIdentity_251, ← hback]
    exact unfoldMapDvdDvd (-j) hx
  rw [← hinv]
  exact isUnitInProof_60 j (hG _ hd)

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace MvPolynomialIsHomogeneousCondition_21

theorem supportIdentity_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    polynomialInProof_7 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [polynomialInProof_7, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem coeffEqSupport_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (polynomialInProof_7 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [supportIdentity_12, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem mEqFinsupp {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem polynomialIdentity_24 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    polynomialInProof_7 (map f G) = (polynomialInProof_7 G).map f := by
  rw [polynomialInProof_7, polynomialInProof_7, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end MvPolynomialIsHomogeneousCondition_21

open MvPolynomialIsHomogeneousCondition_21 in
theorem polynomialIdentitySupport : MvPolynomialIsHomogeneousCondition_21 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => polynomialIdentity_24 f G⟩
  have hdegImpl : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coeffEqSupport_12]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [mEqFinsupp m (hdegImpl m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := hdegImpl m hm
    simp [show m 1 ≠ i by omega]

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

private lemma aevalEqPolynomial_9 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polynomialInProof_7 G := by
  rw [polynomialInProof_7, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma renameEqG_2 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hidImpl : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hidImpl, rename_id_apply]

private lemma polynomialEqRename_2 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polynomialInProof_7 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aevalEqPolynomial_9 G)

private lemma evalEqCoeff_12 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ existsDenCast hNeInProof
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem polynomialCoeff_2 : CharZeroMvPolynomialCondition_23 := by
  intro K _ _ q G hG hsq h01Impl
  have hH := polynomialEqRename_2 hG
  have hc : (polynomialInProof_7 G).coeff q ≠ 0 := by
    rw [← evalEqCoeff_12, hH]
    rw [rangeCoeff, ← renameEqG_2 G, eval_rename] at h01Impl
    convert h01Impl using 3
    funext i
    fin_cases i <;> simp
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp [rangeCoeff] at h01Impl
  have hle : (polynomialInProof_7 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hG0Impl).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [polynomialInProof_7] using h
  have hdegImpl : (polynomialInProof_7 G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hdegImpl, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have rEqZero : polynomialInProof_7 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hdegImpl, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have hprodImpl : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      renameEqG_2]
  have hunit := (hsq _ ⟨_, hprodImpl⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [renameEqG_2] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.F

namespace ArithmeticConditionCondition_30

theorem rangeCoeffIdentity_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : rangeCoeff (map f G) 0 1 = f (rangeCoeff G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [rangeCoeff, rangeCoeff, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house]

end ArithmeticConditionCondition_30

open ArithmeticConditionCondition_30 in
theorem hBHcoef : ArithmeticConditionCondition_30 := by
  intro hAC hASImpl hRD F _ _ q G B' hq hG hsq h01Impl hB' hcoefImpl
  obtain ⟨hHB, hPoint_4⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapDivIdentity : rangeCoeff (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [rangeCoeffIdentity_5]
    exact fun h => h01Impl (hinj (h.trans (map_zero _).symm))
  obtain ⟨hdegImpl, hsep⟩ := hASImpl F q _ (hG.map _) hsq hMapDivIdentity
  rw [hPoint_4] at hdegImpl hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hdegImpl
  refine hRD F q (polynomialInProof_7 G) B' hq hdegImpl hsep hB' fun i => ?_
  rw [hHB i]
  split_ifs
  · exact hcoefImpl _
  · rw [valueEqZero_189]; exact hB'

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace ArithmeticCondition_86

variable {F : Type} [Field F] [NumberField F]

theorem infinitePlaceEqLog (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = normFinrank y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold normFinrank
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem logIdentity_144 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end ArithmeticCondition_86

open ArithmeticCondition_86 in
theorem hySumAddDistrib : ArithmeticCondition_86 := by
  intro hunitInProof_7 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hunitInProof_7 F x y hy, ← infinitePlaceEqLog y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, logIdentity_144 w _ _ hy']

end Arithmetic.BinaryForms

end
