import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.FixedDegreeInequality.Chart

noncomputable section
namespace Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition PrimeCharPCondition_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem monotoneInProof_3 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    submoduleInProof_17 p K n w k ≤ submoduleInProof_17 p K n w k' :=
  (hL p K n η S w).1 h

theorem mulMemAdd (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ submoduleInProof_17 p K n w a) (hz : z ∈ submoduleInProof_17 p K n w b) : y * z ∈ submoduleInProof_17 p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem powMemMul (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ submoduleInProof_17 p K n w a) : ∀ k : ℕ, y ^ k ∈ submoduleInProof_17 p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact mulMemAdd hL w (powMemMul hL w hy k) hy

theorem submoduleBound_24 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, OfEquivEquivCondition p K n w c (y l)) (k : ℝ) : submoduleInProof_17 p K n y k ≤
        submoduleInProof_17 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem gcongrInProof (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c' a := fun j hj =>
  monotoneInProof_3 hL w (by gcongr) (ha j hj)

theorem wittVector_40 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    OfEquivEquivCondition p K n w c (z : WittVector p S) :=
  gcongrInProof hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem wittVector_12 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) :
    OfEquivEquivCondition p K n w c (0 : WittVector p S) := by
  simpa using wittVector_40 (K := K) hL w c 0

theorem wittVector_62 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) :
    OfEquivEquivCondition p K n w c (1 : WittVector p S) := by
  simpa using wittVector_40 (K := K) hL w c 1

theorem arithmeticFixedDegree_9 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (l : η) : OfEquivEquivCondition p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem arithmeticFixedDegree (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) (hb : OfEquivEquivCondition p K n w c b) : OfEquivEquivCondition p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem arithmeticFixedDegree_4 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem subEqAddNeg_5 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) (hb : OfEquivEquivCondition p K n w c b) : OfEquivEquivCondition p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact arithmeticFixedDegree hL w ha (arithmeticFixedDegree_4 hL w hb)

theorem lenInProof (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) (hb : OfEquivEquivCondition p K n w c' b) : OfEquivEquivCondition p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem sumMembership_4 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCondition p K n w c (f i)) :
        OfEquivEquivCondition p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact arithmeticFixedDegree hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cardMembership_2 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCondition p K n w (c i) (f i)) :
    OfEquivEquivCondition p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_62 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact lenInProof hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cardMembership_10 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCondition p K n w c (f i)) :
    OfEquivEquivCondition p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact cardMembership_2 hL w s h

theorem wittVectorSucc (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) : ∀ k : ℕ, OfEquivEquivCondition p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using wittVector_62 hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact lenInProof hL w (wittVectorSucc hL w ha k) ha

theorem cardDet (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, OfEquivEquivCondition p K n w c (M i j)) :
    OfEquivEquivCondition p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sumMembership_4 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := lenInProof hL w (wittVector_40 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (cardMembership_10 hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem cardAdjugate (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, OfEquivEquivCondition p K n w c (M i j)) (i j : ι) :
    OfEquivEquivCondition p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine cardDet hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact wittVector_62 hL w c
    · exact wittVector_12 hL w c
  · exact h a b

omit [CharP K p] in
theorem wittVectorTeichmuller_9 {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeffMembership_15 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ submoduleInProof_17 p K n w 1 := by
  refine monotoneInProof_3 hL w ?_ (arithmeticFixedDegree_9 hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeffMembership_10 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ submoduleInProof_17 p K n w k := by
  simpa using powMemMul hL w (coeffMembership_15 hL w hn l) k

theorem coeffEqOne_5 {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem haHb_2 (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : FilterAevalIdentityCondition p m K w c a) (hb : FilterAevalIdentityCondition p m K w c' b) :
        FilterAevalIdentityCondition p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', haaImpl, ha'⟩ := ha
  obtain ⟨hb, b', hbbImpl, hb'⟩ := hb
  exact ⟨lenInProof hL w ha hb, a' * b', by rw [mul_mul_mul_comm, haaImpl, hbbImpl, one_mul],
      lenInProof hL w ha' hb'⟩

theorem haMulPow (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : FilterAevalIdentityCondition p m K w c a) (k : ℕ) : FilterAevalIdentityCondition p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', haaImpl, ha'⟩ := ha
  exact ⟨wittVectorSucc hL w ha k, a' ^ k, by rw [← mul_pow, haaImpl, one_pow], wittVectorSucc hL w ha' k⟩

theorem haGcongr (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : FilterAevalIdentityCondition p m K w c a) : FilterAevalIdentityCondition p m K w c' a := by
  obtain ⟨ha, a', haaImpl, ha'⟩ := ha
  exact ⟨gcongrInProof hL w (by exact_mod_cast h) ha, a', haaImpl,
      gcongrInProof hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem isUnitCoeff {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : FilterAevalIdentityCondition p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', haaImpl, -⟩ := ha
  have h := coeffEqOne_5 haaImpl
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem matrixMulApply_9 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, OfEquivEquivCondition p K n w c (A i k))
    (hB : ∀ k j, OfEquivEquivCondition p K n w c' (B k j)) (i : ι) (j : μ) :
        OfEquivEquivCondition p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sumMembership_4 hL w _ fun k _ => lenInProof hL w (hA i k) (hB k j)

theorem mulEqCard_2 (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, OfEquivEquivCondition p K (m + 1) w c (M i j))
    (hd : FilterAevalIdentityCondition p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, OfEquivEquivCondition p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', hdd, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hdd, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hdd, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact lenInProof hL w hd' (cardAdjugate hL w M h i j)

end Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition PrimeCharPCondition_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory

namespace WittVectorCondition_8

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem cardInProof_82 {ι : Type} [Fintype ι] (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, FilterAevalIdentityCondition p m K w c (f i)) :
    FilterAevalIdentityCondition p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact cardMembership_10 hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact cardMembership_10 hL w Finset.univ fun i _ => hf' i

theorem mulEqBlockTriangular {N : ℕ} (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, OfEquivEquivCondition p K (m + 1) w c (a i k)) (hd : ∀ i, FilterAevalIdentityCondition p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, OfEquivEquivCondition p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have hdetImpl : FilterAevalIdentityCondition p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := cardInProof_82 hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := mulEqCard_2 hL w a h hdetImpl
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem degreeLeTotalDegree {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end WittVectorCondition_8

open WittVectorCondition_8 in
theorem linUnits : WittVectorCondition_8 := by
  intro hL lin traceEqZero p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI hdegImpl
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.addLtCard
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, elimSym_2⟩ := hC.completionIdentityGt
  obtain ⟨-, -, hFEqMvPolynomial⟩ := elimSym_2 f
  obtain ⟨-, hzeroImpl, hfr, -⟩ := hFEqMvPolynomial j
  obtain ⟨⟨-, u', huu', -⟩, ⟨hvImpl, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hHvIdentity : FilterAevalIdentityCondition p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', hvImpl⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, OfEquivEquivCondition p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hspanImpl : ∀ i k, OfEquivEquivCondition p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact gcongrInProof hL w (by exact_mod_cast Nat.add_le_add_left
                                       (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (lenInProof hL w (hb (i, k)) (wittVectorSucc hL w hv' (P.σ j k)))
  have hdiag : ∀ i, FilterAevalIdentityCondition p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact haGcongr hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (haHb_2 hL w ((hU j).2 f i) (haMulPow hL w hHvIdentity (P.σ j i)))
  have htriImpl : a.BlockTriangular id := fun i k hki => by
    rw [ha, hzeroImpl (i, k) hki, zero_mul]
  obtain ⟨M, haM, flipCondition_12, hM⟩ := mulEqBlockTriangular hL w a htriImpl hspanImpl hdiag
  have hShapeEqMulPow : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixInProof_75 z j = P.chartImpl z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [ShapeKindData.matrixInProof_75, ShapeKindData.chartImpl, Matrix.mul_apply, ha]
    calc z.x l * P.fieldIdentity z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.fieldIdentity z j l k) := by
          linear_combination (-(z.x l * P.fieldIdentity z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.fieldIdentity z j l k * hShapeEqMulPow (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hchart : P.chartImpl z j f = P.matrixInProof_75 z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := traceEqZero hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.matrixInProof_75 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => flipCondition_12 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 hdegImpl)
  rw [hchart]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (monotoneInProof_3 hL w ?_) key
  exact_mod_cast degreeLeTotalDegree (s := s) (r := r) (by omega) (by omega)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeCharPCondition_5

theorem sumEqFinsupp {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjectiveVarietiesCondition dep) :
    ∑ l, mapDomainEqDegree p b l = Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) b := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem finsuppLeIndex_2 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (fun v : elimInr (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have hvImpl : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem prodMemSupport {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have hpowImpl : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact hmul _ _ _ _ (hpowImpl v (b v)) ih

end PrimeCharPCondition_5

open PrimeCharPCondition_5 in
theorem matrixInProof_252 : PrimeCharPCondition_5 := by
  intro hSLImpl locInProof_62 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := locInProof_62 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hSLImpl p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : elimInr (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have logHeightLeFinrank : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [logHeightLeFinrank, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases hUnivGtGood : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, hvImpl, hi, hk⟩ := hUnivGtGood
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero hvImpl ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp hvImpl]
    simp [hz]
  push Not at hUnivGtGood
  obtain ⟨mulLeAdd, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hzeroImpl : ∀ i k, i ∉ A → k ∈ A → mapDomainEqDegree p b (i, k) = 0 := by
    intro i k hi hk
    simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v hvImpl => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (hUnivGtGood v hvImpl (h ▸ hi))
    · simp
  have hsizeInProof_2 : Finsupp.weight (fun v : elimInr (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : elimInr (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sumEqFinsupp, ← sumEqFinsupp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have dependsOnInProof_14 := finsuppLeIndex_2 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, mapDomainEqDegree p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, mapDomainEqDegree p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← mulLeAdd i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => hzeroImpl i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, mapDomainEqDegree p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, mapDomainEqDegree p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hprodImpl := prodMemSupport (submoduleInProof_17 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ hprodImpl
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : elimInr (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : elimInr (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : elimInr (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end Arithmetic.FixedDegree

end
