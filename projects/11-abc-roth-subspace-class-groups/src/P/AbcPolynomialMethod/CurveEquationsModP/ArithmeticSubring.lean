import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

variable {K : Type} [Field K]

def arithmeticSubring (d : ℕ) (c : K[X]) : Arithmetic.D.subringInProof_4 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem finsuppEqAdd_6 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem addEqD_4 {F : Arithmetic.D.subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsuppEqAdd_6]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem mvPolynomialEqPow_17 (m : Fin 2 →₀ ℕ) (c : K) :
    mvPolynomialAeval_11 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [mvPolynomialAeval_11, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem supportIdentity_29 (F : Arithmetic.D.subringInProof_4 K) :
    mvPolynomialAeval_11 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [mvPolynomialAeval_11, map_sum]
  exact Finset.sum_congr rfl fun m _ => mvPolynomialEqPow_17 m _

private theorem mulIdentity_903 (F F' : Arithmetic.D.subringInProof_4 K) :
    mvPolynomialAeval_11 (F * F') = mvPolynomialAeval_11 F * mvPolynomialAeval_11 F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem arithmeticSubringIsHomogeneous (d : ℕ) (c : K[X]) : (arithmeticSubring d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (finsuppEqAdd_6 _).trans (by simp at hj ⊢; omega)

theorem arithmeticSubringEqC {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    mvPolynomialAeval_11 (arithmeticSubring d c) = c := by
  rw [arithmeticSubring, mvPolynomialAeval_11, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (mvPolynomialEqPow_17 _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem natDegreeLeD_12 {F : Arithmetic.D.subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvPolynomialAeval_11 F).natDegree ≤ d := by
  rw [supportIdentity_29]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := addEqD_4 hF hm
  omega

private theorem coeffEqMvPolynomial_9 {F : Arithmetic.D.subringInProof_4 K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (mvPolynomialAeval_11 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [supportIdentity_29, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := addEqD_4 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem natDegreeEqD_2 {F : Arithmetic.D.subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (h01Impl : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (mvPolynomialAeval_11 F).natDegree = d :=
  (natDegreeLeD_12 hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [coeffEqMvPolynomial_9 hF]))

private def fractionRingArithmetic : FractionRing (Arithmetic.D.subringInProof_4 K) :=
  algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K)) (MvPolynomial.X 0)

private def derivationInProof_20 : K[X] →+* FractionRing (Arithmetic.D.subringInProof_4 K) :=
  eval₂RingHom ((algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K))).comp MvPolynomial.C)
    (algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K)) (MvPolynomial.X 1) / fractionRingArithmetic)

private theorem algebraMapIdentity_205 {F : Arithmetic.D.subringInProof_4 K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K)) F =
      fractionRingArithmetic ^ d * derivationInProof_20 (mvPolynomialAeval_11 F) := by
  have hx : (fractionRingArithmetic : FractionRing (Arithmetic.D.subringInProof_4 K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [supportIdentity_29, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← addEqD_4 hF hm, pow_add]
  simp only [derivationInProof_20, fractionRingArithmetic, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem fIdentity_45 {F F' : Arithmetic.D.subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : mvPolynomialAeval_11 F = mvPolynomialAeval_11 F') : F = F' :=
  IsFractionRing.injective (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K)) (by
    rw [algebraMapIdentity_205 hF, algebraMapIdentity_205 hF', h])

theorem arithmeticSubringDvdD {D : Arithmetic.D.subringInProof_4 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ mvPolynomialAeval_11 D) :
    arithmeticSubring h.natDegree h ∣ D := by
  by_cases h0 : mvPolynomialAeval_11 D = 0
  · rw [fIdentity_45 hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, mvPolynomialAeval_11, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have hk0Impl : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have listHeightLog : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have hdegImpl : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul listHeightLog hk0Impl, ← hk]; exact natDegreeLeD_12 hD
  refine ⟨arithmeticSubring (δ - h.natDegree) k, fIdentity_45 hD ?_ ?_⟩
  · have := (arithmeticSubringIsHomogeneous h.natDegree h).mul
      (arithmeticSubringIsHomogeneous (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [mulIdentity_903, arithmeticSubringEqC le_rfl,
      arithmeticSubringEqC (by omega), hk]

theorem arithmeticSubringEqNatDegree {h : K[X]} (h0 : h ≠ 0) :
    (arithmeticSubring h.natDegree h).totalDegree = h.natDegree :=
  (arithmeticSubringIsHomogeneous _ _).totalDegree fun e => h0 (by
    rw [← arithmeticSubringEqC (c := h) le_rfl, e, mvPolynomialAeval_11, map_zero])

theorem coeffEqOptionEquivLeft (G : (Arithmetic.D.subringInProof_4 K)[X]) (i : ℕ) :
    (mvPolynomialPolynomial_5 G).coeff i = mvPolynomialAeval_11 (G.coeff i) := by
  simp [mvPolynomialPolynomial_5, mvPolynomialAeval_11]

theorem monicInProof_16 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]} (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) :
    (mvPolynomialPolynomial_5 G).Monic :=
  hG.monic.map _

theorem natDegreeEqN_3 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]} (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) :
    (mvPolynomialPolynomial_5 G).natDegree = N := by
  rw [mvPolynomialPolynomial_5, hG.monic.natDegree_map, hG.deg]

private theorem derivationEqAlgebraMap_8 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) :
    ((mvPolynomialPolynomial_5 G).map derivationInProof_20).scaleRoots (fractionRingArithmetic ^ a) =
      G.map (algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeffEqOptionEquivLeft,
    (monicInProof_16 hG).natDegree_map, natDegreeEqN_3 hG]
  by_cases hi : i ≤ N
  · rw [algebraMapIdentity_205 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [mvPolynomialAeval_11]

theorem irreducibleInProof_4 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]} (hG : Arithmetic.D.SubfieldWittVectorCondition a N G)
    (hi : Irreducible G) :
    Irreducible (mvPolynomialPolynomial_5 G) := by
  have hiL : Irreducible (G.map (algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (monicInProof_16 hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← natDegreeEqN_3 hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have hprodImpl : G.map (algebraMap (Arithmetic.D.subringInProof_4 K) (FractionRing (Arithmetic.D.subringInProof_4 K))) =
      (f.map derivationInProof_20).scaleRoots (fractionRingArithmetic ^ a) *
        (g.map derivationInProof_20).scaleRoots (fractionRingArithmetic ^ a) := by
    rw [← derivationEqAlgebraMap_8 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (hiL.isUnit_or_isUnit hprodImpl).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map derivationInProof_20, ← natDegree_scaleRoots _ (fractionRingArithmetic ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map derivationInProof_20, ← natDegree_scaleRoots _ (fractionRingArithmetic ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end ExplicitBounds.CurvesImpl
