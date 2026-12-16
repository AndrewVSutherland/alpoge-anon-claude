import P.NumberFieldHouses.HomogeneousProjections.Lift

noncomputable section
namespace Arithmetic.D
open Polynomial

variable {K : Type} [Field K]

def isHomogeneousInProof (d : ℕ) (c : K[X]) : subringInProof_4 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem finsuppEqAdd_6 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem finsuppEqAdd_8 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact finsuppEqAdd_6 m

theorem addEqD_3 {F : subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsuppEqAdd_6]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem mvPolynomialEqPow_19 (m : Fin 2 →₀ ℕ) (c : K) : mvPolynomialAeval_8 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [mvPolynomialAeval_8, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem supportIdentity_20 (F : subringInProof_4 K) : mvPolynomialAeval_8 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [mvPolynomialAeval_8, map_sum]
  exact Finset.sum_congr rfl fun m _ => mvPolynomialEqPow_19 m _

theorem mulIdentity_1007 (F F' : subringInProof_4 K) : mvPolynomialAeval_8 (F * F') = mvPolynomialAeval_8 F * mvPolynomialAeval_8 F' := map_mul _ _ _

theorem isHomogeneousIsHomogeneous (d : ℕ) (c : K[X]) : (isHomogeneousInProof d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [finsuppEqAdd_8]; simp at hj ⊢; omega

theorem isHomogeneousEqC {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : mvPolynomialAeval_8 (isHomogeneousInProof d c) = c := by
  have e : mvPolynomialAeval_8 (isHomogeneousInProof d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [isHomogeneousInProof, mvPolynomialAeval_8, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvPolynomialAeval_8 _ = _
    rw [mvPolynomialEqPow_19]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem natDegreeLeD_6 {F : subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) : (mvPolynomialAeval_8 F).natDegree ≤ d := by
  rw [supportIdentity_20]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := addEqD_3 hF hm; omega

theorem coeffEqMvPolynomial_19 {F : subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvPolynomialAeval_8 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [supportIdentity_20, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := addEqD_3 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem natDegreeEqD_3 {F : subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) (h01Impl : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (mvPolynomialAeval_8 F).natDegree = d :=
  le_antisymm (natDegreeLeD_6 hF) (le_natDegree_of_ne_zero (by rwa [coeffEqMvPolynomial_19 hF]))

def mvPolynomialFractionRing_3 : K[X] →+* FractionRing (subringInProof_4 K) :=
  eval₂RingHom ((algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K))).comp MvPolynomial.C)
    (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 1) /
      algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0))

theorem algebraMapNeZero_20 : algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (subringInProof_4 K) (FractionRing (subringInProof_4 K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem algebraMapIdentity_205 {F : subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) F =
      algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0) ^ d * mvPolynomialFractionRing_3 (mvPolynomialAeval_8 F) := by
  have hx := (algebraMapNeZero_20 : algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [supportIdentity_20, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := addEqD_3 hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [mvPolynomialFractionRing_3, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem fIdentity_46 {F F' : subringInProof_4 K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : mvPolynomialAeval_8 F = mvPolynomialAeval_8 F') : F = F' :=
  IsFractionRing.injective (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (by
    rw [algebraMapIdentity_205 hF, algebraMapIdentity_205 hF', h])

theorem isHomogeneousDvdD {D : subringInProof_4 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ mvPolynomialAeval_8 D) :
    isHomogeneousInProof h.natDegree h ∣ D := by
  by_cases h0 : mvPolynomialAeval_8 D = 0
  · have : D = 0 := fIdentity_46 hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [mvPolynomialAeval_8])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have hk0Impl : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have listHeightLog : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have hdegImpl : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul listHeightLog hk0Impl, ← hk]; exact natDegreeLeD_6 hD
  refine ⟨isHomogeneousInProof (δ - h.natDegree) k, fIdentity_46 hD ?_ ?_⟩
  · have := (isHomogeneousIsHomogeneous h.natDegree h).mul (isHomogeneousIsHomogeneous (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [mulIdentity_1007, isHomogeneousEqC le_rfl, isHomogeneousEqC (by omega), hk]

theorem isHomogeneousEqNatDegree {h : K[X]} (h0 : h ≠ 0) : (isHomogeneousInProof h.natDegree h).totalDegree = h.natDegree :=
  (isHomogeneousIsHomogeneous _ _).totalDegree fun e => h0 (by
    have := isHomogeneousEqC (c := h) le_rfl; rw [e] at this; rw [← this]; simp [mvPolynomialAeval_8])

theorem coeffIdentity_33 (G : (subringInProof_4 K)[X]) (i : ℕ) : (aevalNeZero G).coeff i = mvPolynomialAeval_8 (G.coeff i) := by
  simp [aevalNeZero, mvPolynomialAeval_8]

theorem monicInProof_9 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) : (aevalNeZero G).Monic := hG.monic.map _

theorem natDegreeEqN {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) : (aevalNeZero G).natDegree = N := by
  rw [aevalNeZero, hG.monic.natDegree_map, hG.deg]

theorem scaleRootsEqAlgebraMap {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    ((aevalNeZero G).map mvPolynomialFractionRing_3).scaleRoots (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeffIdentity_33, (monicInProof_9 hG).natDegree_map, natDegreeEqN hG]
  by_cases hi : i ≤ N
  · rw [algebraMapIdentity_205 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [mvPolynomialAeval_8]

theorem irreducibleInProof {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (hi : Irreducible G) :
    Irreducible (aevalNeZero G) := by
  have hiL : Irreducible (G.map (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((monicInProof_9 hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := natDegreeEqN hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have hprodImpl : G.map (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K))) =
      (f.map mvPolynomialFractionRing_3).scaleRoots (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0) ^ a) *
        (g.map mvPolynomialFractionRing_3).scaleRoots (algebraMap (subringInProof_4 K) (FractionRing (subringInProof_4 K)) (MvPolynomial.X 0) ^ a) := by
    rw [← scaleRootsEqAlgebraMap hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map mvPolynomialFractionRing_3).leadingCoeff, (hg.map mvPolynomialFractionRing_3).leadingCoeff, mul_one]; exact one_ne_zero
  rcases hiL.isUnit_or_isUnit hprodImpl with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end Arithmetic.D
