import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index

noncomputable section
namespace Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition PrimeCharPCondition_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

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

theorem submoduleBound_24 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, OfEquivEquivCondition p K n w c (y l)) (k : ℝ) : submoduleInProof_17 p K n y k ≤ submoduleInProof_17 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem gcongrInProof (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c' a := fun j hj =>
  monotoneInProof_3 hL w (by gcongr) (ha j hj)

theorem wittVector_40 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    OfEquivEquivCondition p K n w c (z : WittVector p S) :=
  gcongrInProof hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem wittVector_12 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) : OfEquivEquivCondition p K n w c (0 : WittVector p S) := by
  simpa using wittVector_40 (K := K) hL w c 0

theorem wittVector_62 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) : OfEquivEquivCondition p K n w c (1 : WittVector p S) := by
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
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCondition p K n w c (f i)) : OfEquivEquivCondition p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact arithmeticFixedDegree hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cardMembership_2 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCondition p K n w (c i) (f i)) :
    OfEquivEquivCondition p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_62 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact lenInProof hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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

theorem cardDet (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, OfEquivEquivCondition p K n w c (M i j)) :
    OfEquivEquivCondition p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sumMembership_4 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := lenInProof hL w (wittVector_40 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (cardMembership_10 hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem cardAdjugate (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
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

theorem coeffMembership_10 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ submoduleInProof_17 p K n w k := by
  simpa using powMemMul hL w (coeffMembership_15 hL w hn l) k

theorem coeffEqOne_5 {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem haHb_2 (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : FilterAevalIdentityCondition p m K w c a) (hb : FilterAevalIdentityCondition p m K w c' b) : FilterAevalIdentityCondition p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', haaImpl, ha'⟩ := ha
  obtain ⟨hb, b', hbbImpl, hb'⟩ := hb
  exact ⟨lenInProof hL w ha hb, a' * b', by rw [mul_mul_mul_comm, haaImpl, hbbImpl, one_mul], lenInProof hL w ha' hb'⟩

theorem haMulPow (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : FilterAevalIdentityCondition p m K w c a) (k : ℕ) : FilterAevalIdentityCondition p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', haaImpl, ha'⟩ := ha
  exact ⟨wittVectorSucc hL w ha k, a' ^ k, by rw [← mul_pow, haaImpl, one_pow], wittVectorSucc hL w ha' k⟩

theorem haGcongr (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : FilterAevalIdentityCondition p m K w c a) : FilterAevalIdentityCondition p m K w c' a := by
  obtain ⟨ha, a', haaImpl, ha'⟩ := ha
  exact ⟨gcongrInProof hL w (by exact_mod_cast h) ha, a', haaImpl, gcongrInProof hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem isUnitCoeff {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : FilterAevalIdentityCondition p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', haaImpl, -⟩ := ha
  have h := coeffEqOne_5 haaImpl
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem matrixMulApply_9 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, OfEquivEquivCondition p K n w c (A i k))
    (hB : ∀ k j, OfEquivEquivCondition p K n w c' (B k j)) (i : ι) (j : μ) : OfEquivEquivCondition p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sumMembership_4 hL w _ fun k _ => lenInProof hL w (hA i k) (hB k j)

theorem mulEqCard_2 (hL : PrimeCharPCondition_2) {m : ℕ} (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, OfEquivEquivCondition p K (m + 1) w c (M i j))
    (hd : FilterAevalIdentityCondition p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, OfEquivEquivCondition p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', hdd, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hdd, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hdd, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact lenInProof hL w hd' (cardAdjugate hL w M h i j)

end Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
