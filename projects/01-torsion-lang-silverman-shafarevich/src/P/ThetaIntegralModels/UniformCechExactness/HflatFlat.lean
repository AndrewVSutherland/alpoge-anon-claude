module
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIdealCondition
public import P.ThetaIntegralModels.UniformCechExactness.SubmoduleSubtype
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial RankTwistDiffVertexData DecomposeLinearEquivMemGradeByIffTheory

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def finsuppEquivFunOnFinite_27 (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def chartMonomial (J : Finset ι) : MvPolynomial ι B := monomial (finsuppEquivFunOnFinite_27 J) 1

private theorem chartMonomialEqMonomial (J : Finset ι) (N : ℕ) :
    (chartMonomial J : MvPolynomial ι B) ^ N = monomial (N • finsuppEquivFunOnFinite_27 J) 1 := by
  rw [chartMonomial, monomial_pow, one_pow]

private theorem chartMonomialEqAddMonoidAlgebra (J : Finset ι) (N : ℕ) :
    mvPolynomialInProof_123 ι B (chartMonomial J ^ N) = AddMonoidAlgebra.single (arithmeticAbelianHeights_159 J N) 1 := by
  rw [chartMonomialEqMonomial, mvPolynomialEqAddMonoidAlgebra]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [toFunMapZero, finsuppEquivFunOnFinite_27, arithmeticAbelianHeights_159, hi]

private theorem chartMonomialDivisibility {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (chartMonomial J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [finsuppEquivFunOnFinite_27, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev localizationAwayInProof_13 := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev UnivAlgebraMapCondition := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (localizationAwayInProof_13 𝔞 c) (Ideal.Quotient.mk 𝔞 (chartMonomial J)))

private def mvPolynomialInProof_883 : MvPolynomial ι B →ₐ[B] UnivAlgebraMapCondition 𝔞 c J :=
  (IsScalarTower.toAlgHom B (localizationAwayInProof_13 𝔞 c) (UnivAlgebraMapCondition 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (localizationAwayInProof_13 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem mvPolynomialEqAlgebraMap_24 (p : MvPolynomial ι B) :
    mvPolynomialInProof_883 𝔞 c J p = algebraMap (localizationAwayInProof_13 𝔞 c) (UnivAlgebraMapCondition 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (localizationAwayInProof_13 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem isUnitMvPolynomial_4 {i : ι} (hi : i ∈ J) : IsUnit (mvPolynomialInProof_883 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (chartMonomialDivisibility hi)) ?_
  rw [mvPolynomialEqAlgebraMap_24]
  exact IsLocalization.Away.algebraMap_isUnit _

private def unitMvPolynomial (a : ι → ℤ) : UnivAlgebraMapCondition 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((isUnitMvPolynomial_4 𝔞 c h).unit ^ a i)
    else mvPolynomialInProof_883 𝔞 c J (X i) ^ (a i).toNat

private theorem oneIdentity_434 : unitMvPolynomial 𝔞 c J 0 = 1 := by
  simp [unitMvPolynomial]

variable {J} in
private theorem addEqMul_74 {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    unitMvPolynomial 𝔞 c J (a + b) = unitMvPolynomial 𝔞 c J a * unitMvPolynomial 𝔞 c J b := by
  rw [unitMvPolynomial, unitMvPolynomial, unitMvPolynomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem mulEqOne_102 {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    unitMvPolynomial 𝔞 c J (-a) * unitMvPolynomial 𝔞 c J a = 1 := by
  rw [← addEqMul_74 _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, oneIdentity_434]

private theorem mvPolynomialIdentity_394 (d : ι →₀ ℕ) :
    unitMvPolynomial 𝔞 c J (toFunMapZero ι d) = mvPolynomialInProof_883 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    unitMvPolynomial]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, toFunMapZero]
  · simp [h, toFunMapZero]

private def finsuppLinearCombination_3 : addMonoidAlgebra_2 ι B →ₗ[B] UnivAlgebraMapCondition 𝔞 c J :=
  Finsupp.linearCombination B (unitMvPolynomial 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem coeffIdentity_262 (f : addMonoidAlgebra_2 ι B) :
    finsuppLinearCombination_3 𝔞 c J f = f.coeff.sum fun a r => r • unitMvPolynomial 𝔞 c J a := by
  simp [finsuppLinearCombination_3, Finsupp.linearCombination_apply]

private theorem addMonoidAlgebraIdentity_2 (a : ι → ℤ) (r : B) :
    finsuppLinearCombination_3 𝔞 c J (AddMonoidAlgebra.single a r) = r • unitMvPolynomial 𝔞 c J a := by
  simp [finsuppLinearCombination_3]

variable {J} in
private theorem mulIdentity_1091 {f g : addMonoidAlgebra_2 ι B} (hf : RenamingDisjointCondition J f) (hg : RenamingDisjointCondition J g) :
    finsuppLinearCombination_3 𝔞 c J (f * g) = finsuppLinearCombination_3 𝔞 c J f * finsuppLinearCombination_3 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, coeffIdentity_262, coeffIdentity_262,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [addMonoidAlgebraIdentity_2, addEqMul_74 _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem mvPolynomialIdentity_627 (p : MvPolynomial ι B) :
    finsuppLinearCombination_3 𝔞 c J (mvPolynomialInProof_123 ι B p) = mvPolynomialInProof_883 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [mvPolynomialEqAddMonoidAlgebra, addMonoidAlgebraIdentity_2, mvPolynomialIdentity_394, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem addMonoidAlgebraEqMvPolynomial {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    finsuppLinearCombination_3 𝔞 c J (AddMonoidAlgebra.single a 1 * mvPolynomialInProof_123 ι B p) =
      unitMvPolynomial 𝔞 c J a * mvPolynomialInProof_883 𝔞 c J p := by
  rw [mulIdentity_1091 _ _ (addMonoidAlgebraSingle_5 ha 1) (aIdentity_60 J p), addMonoidAlgebraIdentity_2,
    one_smul, mvPolynomialIdentity_627]

end Ring

section EtaleCoordinates

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem castRingHomMemIdeal (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : mvPolynomialInProof_883 𝔞 c J q = 0) : ∃ K : ℕ, chartMonomial J ^ K * q ∈ 𝔞 := by
  rw [mvPolynomialEqAlgebraMap_24, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (localizationAwayInProof_13 𝔞 c) (Ideal.Quotient.mk 𝔞 (chartMonomial J))))] at hq
  obtain ⟨⟨_, hm⟩, hmqImpl⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (localizationAwayInProof_13 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (chartMonomial J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, hAddLeB⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have hChartMonomialEqBy : X c ^ k * (chartMonomial J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact hAddLeB
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (chartMonomialDivisibility (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : chartMonomial J ^ (k + n) * q = t * (X c ^ k * (chartMonomial J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t hChartMonomialEqBy

private theorem yIdentity_91 (hc : c ∈ J) (y : UnivAlgebraMapCondition 𝔞 c J) :
    ∃ f, RenamingDisjointCondition J f ∧ finsuppLinearCombination_3 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (localizationAwayInProof_13 𝔞 c) (Ideal.Quotient.mk 𝔞 (chartMonomial J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • finsuppEquivFunOnFinite_27 J + Finsupp.single c m
  have hb : ∀ i ∉ J, toFunMapZero ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [toFunMapZero, b, finsuppEquivFunOnFinite_27, hi, hci]
  have hmonImpl : (monomial b 1 : MvPolynomial ι B) = chartMonomial J ^ n * X c ^ m := by
    rw [chartMonomialEqMonomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * mvPolynomialInProof_883 𝔞 c J (monomial b 1) = mvPolynomialInProof_883 𝔞 c J q := by
    rw [hmonImpl, map_mul, map_pow, map_pow, mvPolynomialEqAlgebraMap_24, mvPolynomialEqAlgebraMap_24, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, mvPolynomialEqAlgebraMap_24]
  refine ⟨AddMonoidAlgebra.single (-toFunMapZero ι b) 1 * mvPolynomialInProof_123 ι B q,
    addMonoidAlgebraSingle_6 (fun i hi => by simp [hb i hi]) (aIdentity_60 J q), ?_⟩
  rw [addMonoidAlgebraEqMvPolynomial _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← mvPolynomialIdentity_394, mul_left_comm, mulEqOne_102 _ _ hb, mul_one]

end EtaleCoordinates

section Complex

variable [DecidableEq ι] [Fintype ι] (C : RankTwistDiffVertexData ι B) (J : Finset ι)

private def submoduleInProof_629 (n : ℕ) : Submodule B (Fin n → addMonoidAlgebra_2 ι B) :=
  Submodule.pi Set.univ fun _ => submoduleInProof_462 J

omit [DecidableEq ι] [Fintype ι] in
private theorem submoduleIff_63 {J : Finset ι} {n : ℕ} {v : Fin n → addMonoidAlgebra_2 ι B} :
    v ∈ submoduleInProof_629 J n ↔ ∀ l, RenamingDisjointCondition J (v l) := by
  simp [submoduleInProof_629, Submodule.mem_pi, submoduleIff_47]

private abbrev rankInProof_6 :
    (Fin (C.rank 1) → addMonoidAlgebra_2 ι B) →ₗ[B] (Fin (C.rank 0) → addMonoidAlgebra_2 ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (mvPolynomialInProof_123 ι B))).restrictScalars B

private abbrev submoduleRank_5 :=
  submoduleInProof_629 J (C.rank 0) ⧸ (Submodule.map (rankInProof_6 C) (submoduleInProof_629 J (C.rank 1))).comap
    (submoduleInProof_629 J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem rankEqDiff (s : addMonoidAlgebra_2 ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    rankInProof_6 C (s • (mvPolynomialInProof_123 ι B ∘ p)) = s • (mvPolynomialInProof_123 ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev rankInProof_7 :
    (Fin (C.rank 0) → addMonoidAlgebra_2 ι B) →ₗ[B] (Fin (C.rank 0) → UnivAlgebraMapCondition 𝔞 c J) :=
  LinearMap.compLeft (finsuppLinearCombination_3 𝔞 c J) _

variable {C J 𝔞 c}

private theorem rankEqZero
    (himgImpl : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → addMonoidAlgebra_2 ι B} (hw : ∀ l, RenamingDisjointCondition J (w l)) :
    rankInProof_7 C J 𝔞 c (rankInProof_6 C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := mvPolynomialEqAddMonoidAlgebra_2 w hw
  have hmem := (himgImpl _).1 ⟨p, rfl⟩
  funext k
  rw [rankEqDiff]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [addMonoidAlgebraEqMvPolynomial _ _ (valueNonneg_195 _), mvPolynomialEqAlgebraMap_24,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem rankEqV_2 (hc : c ∈ J)
    (himgImpl : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → addMonoidAlgebra_2 ι B} (hvImpl : ∀ k, RenamingDisjointCondition J (v k))
    (h0 : rankInProof_7 C J 𝔞 c v = 0) : ∃ w, (∀ l, RenamingDisjointCondition J (w l)) ∧ rankInProof_6 C w = v := by
  obtain ⟨N, p, rfl⟩ := mvPolynomialEqAddMonoidAlgebra_2 v hvImpl
  have hp : ∀ k, mvPolynomialInProof_883 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [addMonoidAlgebraEqMvPolynomial _ _ (valueNonneg_195 _)] at h
    have hu := mulEqOne_102 𝔞 c (J := J) (a := arithmeticAbelianHeights_159 J N)
      (fun i hi => by simp [arithmeticAbelianHeights_159, hi])
    calc mvPolynomialInProof_883 𝔞 c J (p k)
        = unitMvPolynomial 𝔞 c J (arithmeticAbelianHeights_159 J N) *
          (unitMvPolynomial 𝔞 c J (-arithmeticAbelianHeights_159 J N) * mvPolynomialInProof_883 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (unitMvPolynomial _ _ _ (arithmeticAbelianHeights_159 J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => castRingHomMemIdeal 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((chartMonomial J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (himgImpl _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-arithmeticAbelianHeights_159 J ↑(N + K')) (1 : B) • (mvPolynomialInProof_123 ι B ∘ u),
    fun l => addMonoidAlgebraSingle_6 (valueNonneg_195 _) (aIdentity_60 J _), ?_⟩
  have he : -arithmeticAbelianHeights_159 J ↑(N + K') + arithmeticAbelianHeights_159 J ↑K' = -arithmeticAbelianHeights_159 J N := by
    funext i
    simp only [arithmeticAbelianHeights_159, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [rankEqDiff, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    chartMonomialEqAddMonoidAlgebra, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def mvPolynomialInProof_429
    (himgImpl : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    submoduleRank_5 C J →ₗ[B] (Fin (C.rank 0) → UnivAlgebraMapCondition 𝔞 c J) :=
  Submodule.liftQ _ (rankInProof_7 C J 𝔞 c ∘ₗ (submoduleInProof_629 J (C.rank 0)).subtype) (by
    rintro ⟨v, hvImpl⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change rankInProof_6 C w = v at hwv
    rw [LinearMap.mem_ker]
    change rankInProof_7 C J 𝔞 c v = 0
    rw [← hwv]
    exact rankEqZero himgImpl (submoduleIff_63.1 hw))

private theorem bijectiveMvPolynomial_2 (hc : c ∈ J)
    (himgImpl : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (mvPolynomialInProof_429 (J := J) (c := c) himgImpl) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, hvImpl⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      rankEqV_2 hc himgImpl (submoduleIff_63.1 hvImpl) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, submoduleIff_63.2 hw, hwv⟩)
  · choose f hf using fun k => yIdentity_91 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, submoduleIff_63.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem flatSubmoduleRank [Finite ι] (hc : c ∈ J)
    (himgImpl : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (localizationAwayInProof_13 𝔞 c)] : Module.Flat B (submoduleRank_5 C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → UnivAlgebraMapCondition 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => UnivAlgebraMapCondition 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (bijectiveMvPolynomial_2 hc himgImpl))

end Complex

section Retract

variable [Fintype ι] (C : RankTwistDiffVertexData ι B) (J : Finset ι) (d : ℤ)

private def rankInProof_4 (k : ℕ) :
    (Fin (C.rank k) → addMonoidAlgebra_2 ι B) →ₗ[B] (Fin (C.rank k) → addMonoidAlgebra_2 ι B) :=
  LinearMap.pi fun l => submoduleSubtype (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem rankMembership {k : ℕ} {v : Fin (C.rank k) → addMonoidAlgebra_2 ι B}
    (hvImpl : ∀ l, RenamingDisjointCondition J (v l)) : rankInProof_4 C d k v ∈ C.submoduleRank k J d :=
  fun l => ⟨submoduleSubtype_2 _ (hvImpl l), submoduleIff_54.2 (submoduleSubtypeMemSubmodule _ _)⟩

private theorem rankEqV {k : ℕ} {v : Fin (C.rank k) → addMonoidAlgebra_2 ι B}
    (hvImpl : v ∈ C.submoduleRank k J d) : rankInProof_4 C d k v = v :=
  funext fun l => submoduleSubtypeEqF (submoduleIff_54.1 (hvImpl l).2)

private theorem submoduleBound_78 (k : ℕ) :
    C.submoduleRank k J d ≤ submoduleInProof_629 J (C.rank k) :=
  fun _ hvImpl => submoduleIff_63.2 fun l => (hvImpl l).1

private theorem rankIdentity_13 (w : Fin (C.rank 1) → addMonoidAlgebra_2 ι B) :
    rankInProof_4 C d 0 (rankInProof_6 C w) = rankInProof_6 C (rankInProof_4 C d 1 w) := by
  funext k
  simp only [rankInProof_4, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, submoduleSubtypeIdentity _ (mvPolynomialMemSubmodule_7 hh)]

private def submoduleRank_2 : C.SubmoduleRankSubmoduleCarrier J d →ₗ[B] submoduleRank_5 C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (submoduleBound_78 C J d 0)) (by
    rintro ⟨v, hvImpl⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, submoduleBound_78 C J d 1 hw, hwv⟩)))

private def submoduleRank_6 : submoduleRank_5 C J →ₗ[B] C.SubmoduleRankSubmoduleCarrier J d :=
  Submodule.mapQ _ _ ((rankInProof_4 C d 0 ∘ₗ (submoduleInProof_629 J (C.rank 0)).subtype).codRestrict
    (C.submoduleRank 0 J d) fun v => rankMembership C J d (submoduleIff_63.1 v.2)) (by
    rintro ⟨v, hvImpl⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change rankInProof_6 C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨rankInProof_4 C d 1 w, rankMembership C J d (submoduleIff_63.1 hw), ?_⟩))
    rw [← rankIdentity_13, hwv]
    rfl)

private theorem submoduleRankEqLinearMap :
    submoduleRank_6 C J d ∘ₗ submoduleRank_2 C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (rankEqV C J d v.2))

end Retract

theorem hflatFlat : IdealMvPolynomialCondition_46 := by
  intro ι B _ _ C 𝔞 _ himgImpl hflatImpl J hJImpl d
  classical
  obtain ⟨c, hc⟩ := hJImpl
  have := hflatImpl c
  have := flatSubmoduleRank hc himgImpl (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (submoduleRank_2 C J d) (submoduleRank_6 C J d)
    (submoduleRankEqLinearMap C J d)

end Arithmetic.AbelianHeights.UniformCechExactness
