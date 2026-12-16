import P.NumberFieldAbc.CharPElimination.PowZeroPowOne

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem addLePow_23 {n N t T c bAImpl : ℕ} (hT : 2 ≤ T) (hMem_21 : bAImpl ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * bAImpl + 1) ≤ c ∧ n * bAImpl * N ≤ (n * N + 1) * bAImpl + 1 ∧
    2 * ((n * N + 1) * bAImpl + 1) + n * N * (2 * ((n * N + 1) * bAImpl + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * bAImpl + n * (2 * ((n * N + 1) * bAImpl + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * bAImpl + 1)) + n * bAImpl ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * bAImpl * N = n * N * bAImpl := by ring
  have e2 : (n * bAImpl + n * (2 * ((n * N + 1) * bAImpl + 1) - 1)) * N ≤
      n * N * (bAImpl + 2 * ((n * N + 1) * bAImpl + 1)) := by
    generalize 2 * ((n * N + 1) * bAImpl + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * bAImpl + n * (x - 1)) * N ≤ (n * bAImpl + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (bAImpl + x) := by ring
  have e3Impl : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [e3Impl] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * bAImpl + bAImpl = (u + 1) * bAImpl := by ring
  have hb : (u + 1) * bAImpl ≤ (u + 1) * T := Nat.mul_le_mul_left _ hMem_21
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have hcY : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have hc2Impl : 2 * ((u + 1) * bAImpl + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * bAImpl + 1) + u * (2 * ((u + 1) * bAImpl + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * bAImpl + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 hc2Impl).trans hcc
  · have h3 : bAImpl + 2 * ((u + 1) * bAImpl + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have h6Impl := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * bAImpl + 1) + bAImpl ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * bAImpl + 1)) + n * bAImpl = n * (2 * ((u + 1) * bAImpl + 1) + bAImpl) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.WittVectorMethod.IntegerPointTransfer

private def algebIdentity (j : ℕ) : Submodule (PrimeFieldClosure p) D.Field where
  carrier := {y | ∃ Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α, algebraMap _ D.Field Q =
      algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * y ∧
    D.mvPolynomialElimInr Q ∈ (D.dataAt j ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem dataAtBound_4 (j : ℕ) : D.dataAt j ≤ D.dataAt (j + 1) := by
  simp only [dataAt, submoduleSubfield_6, Arithmetic.null]
  exact le_sup_left

private theorem dataAtBound_3 (a : ℕ) : D.dataAt (3 * a) ≤ D.dataAt (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.dataAtBound_4 _).trans ((D.dataAtBound_4 _).trans (D.dataAtBound_4 _))

private theorem idealBound_10 {b : ℝ} (m : ℕ) : D.isUnitGtElim b ^ m ≤ D.isUnitGtElim (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.mvPolynomialMemIdeal
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.idealBound_5 _ _).trans (D.iSupMonoLe ?_))
    push_cast
    linarith

private theorem addBound_391 (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.evalEqZero_4 ≤ D.isUnitGtElim ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.mulBoundInProof_45.trans (D.iSupMonoLe (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.iSupMonoLe (Nat.cast_le.2 (by nlinarith)))

private theorem addLeMatrixIdentity : (D.N + 1) * D.k + D.k ≤ D.matrixIdentity_59 := by
  unfold matrixIdentity_59
  nlinarith

private theorem mulLeMatrixIdentity (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixIdentity_59 :=
  (mul_le_mul' (D.addBound_391 𝒞 h𝒞 ha) le_rfl).trans ((D.idealBound_5 _ _).trans
    (D.iSupMonoLe (by exact_mod_cast D.addLeMatrixIdentity)))

private theorem lamEqCoprime {y : D.Field} (hy : y ∈ D.isUnitGtElim D.matrixIdentityLen) :
    ∃ Q ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * D.matrixIdentityLen : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * y :=
  D.mvPolynomialIdentity_29 hy

private theorem mvPolynomialEqValue (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.evalEqZero_4) :
    ∃ (P R : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ submoduleDep p _ (PrimeFieldClosure p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k ∧
          R ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k ∧
        D.subfieldInProof_22 (P - aevalIdentityInl_2 p (PrimeFieldClosure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ∧
      o ∈ D.isUnitGtElim D.k ∧ v ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ∧ q = D.subfieldInProof_22 P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.iSupMonoLe (Nat.cast_nonneg D.k) D.mvPolynomialMemIdeal)

private theorem pullIdentity_13 (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) : D.subfieldInProof_34 (pull p (PrimeFieldClosure p) D.n .inl F) =
    D.mvPolynomialElimInr F := by
  have h1 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PrimeFieldClosure p) _ (fun s => aevalIdentity p (fun _ : α ⊕ β => D.n) (PrimeFieldClosure p) (Sum.inl s)) F := rfl
  rw [subfieldInProof_34, mvPolynomialElimInr, h1, Arithmetic.WittVectorMethod.CharPElimination.pullEqWittVector]
  simp only [Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalIdentity_3]
  rfl

private theorem subfieldMemSubmoduleDep_20 : D.mvPolynomialElimInr D.subfieldInProof_12 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.N := by
  have : CharP (PrimeFieldClosure p) p := inferInstance
  rw [← D.pullIdentity_13, D.pullEqSubfield]
  exact (D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.denSubmoduleDep
          (β := β) D.nStrictBound D.hDenLeN)

private theorem submoduleDepMembership_14 {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α}
    (hQ : Q ∈ submoduleDep p _ (PrimeFieldClosure p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.mvPolynomialElimInr Q ∈ submoduleDep p _ (PrimeFieldClosure p) ω b :=
  (D.primeCharP_2 (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem aMemMul {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ι} (h : Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b) : Q ∈ submoduleDep p _ (PrimeFieldClosure p) ω (b * t) := by
  refine depIffSupport.2 fun m hm => (supportIdentitySumLeSumLe (ω' := fun _ => t) hω m).trans ?_
  have e : asIdealEqP p (fun _ : ι => t) m = asIdealEqP p 1 m * t := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (depIffSupport.1 h m hm) ht

private theorem prodMemDep {ι : Type} (s : Finset ι) (f : ι → MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b) : ∏ i ∈ s, f i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (K := PrimeFieldClosure p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep
      (mulMemDep (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem submoduleLeOne (m : ℕ) : (m : Submodule (PrimeFieldClosure p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem mulLeAdd_32 {A B : Submodule (PrimeFieldClosure p) D.Field} {x y : ℝ} (hA : A ≤ D.isUnitGtElim x)
    (hB : B ≤ D.isUnitGtElim y) :
    A * B ≤ D.isUnitGtElim (x + y) :=
  (mul_le_mul' hA hB).trans (D.idealBound_5 x y)

private def IntegralIdentityLogCondition (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) (P : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)) : Prop :=
  ∃ R : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β), P ∈ submoduleDep p _ (PrimeFieldClosure p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k ∧
    R ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k ∧ D.subfieldInProof_22 (P - aevalIdentityInl_2 p (PrimeFieldClosure p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k

private def submoduleSubfield_36 (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) : Submodule (PrimeFieldClosure p) D.Field :=
  Submodule.span (PrimeFieldClosure p) (D.subfieldInProof_22 '' {P | D.IntegralIdentityLogCondition 𝒞 a P})

private def submoduleSubfield_45 (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a j : ℕ) : Submodule (PrimeFieldClosure p) D.Field :=
  Submodule.span (PrimeFieldClosure p)
    {y | ∃ P : Fin j → MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β), (∀ i, D.IntegralIdentityLogCondition 𝒞 a (P i)) ∧ y =
        D.subfieldInProof_22 (∏ i, P i)}

private theorem submoduleSubfieldLeAdd (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) :
    D.submoduleSubfield_36 𝒞 a ≤ D.isUnitGtElim ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.addMembership_6 hP)

private theorem submoduleSubfieldBound_8 (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a j : ℕ) :
    D.submoduleSubfield_36 𝒞 a ^ j ≤ D.submoduleSubfield_45 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [submoduleSubfield_36, submoduleSubfield_45, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem powBoundInProof_774 (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPolynomial_7 a) ≤ D.isUnitGtElim D.matrixIdentityLen := by
  refine (D.mulLeAdd_32 ((pow_le_pow_left' (D.addBound_391 𝒞 h𝒞 ha) _).trans (D.idealBound_10 _))
    le_rfl).trans (D.iSupMonoLe ?_)
  have h := D.powBoundInProof_149 ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomialMvPolynomial_7 a : ℕ) : ℝ) ≤ D.matrixIdentityLen := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomialMvPolynomial_7 a ≤ D.matrixIdentityLen)
  push_cast at h' ⊢
  linarith

private theorem powLeAlgebIdentity (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (lenInProof_12 : D.ContainsSpecialLinearNumberField 𝒞 a) :
    (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPolynomial_7 a) ≤ D.algebIdentity (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.lamEqCoprime (D.powBoundInProof_774 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, lenInProof_12 y hy Q hQ⟩

private theorem valuationCondition_6 {i j : ℕ} (h : D.dataAt i ≤ D.dataAt j) : D.algebIdentity i ≤ D.algebIdentity j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem subfieldMemAlgebIdentity (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a < D.len)
    (lenInProof_12 : D.ContainsSpecialLinearNumberField 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β))
    (hP : ∀ i, D.IntegralIdentityLogCondition 𝒞 a (P i)) {z : D.Field} {elimInProof_5 : ℕ} (hz : z ∈ D.isUnitGtElim elimInProof_5)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + elimInProof_5 ≤ D.matrixIdentityLen) :
    D.subfieldInProof_22 (∏ i, P i) * z ∈ D.algebIdentity (3 * (a + 1)) := by
  choose R hR using hP
  have gam_3 : ∏ i, P i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.prodMemDep Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.addMembership_6 gam_3
  have hy : D.subfieldInProof_22 (∏ i, P i) * z ∈ D.isUnitGtElim D.matrixIdentityLen :=
    D.iSupMonoLe (by exact_mod_cast hb) (D.idealBound_5 _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.isUnitGtElim D.matrixIdentityLen := D.iSupMonoLe
      (by exact_mod_cast (show elimInProof_5 ≤ D.matrixIdentityLen by omega)) hz
  obtain ⟨Q, hNatDegreeLeN_2, hQ⟩ := D.lamEqCoprime hy
  obtain ⟨O, hHz, hO⟩ := D.lamEqCoprime hz'
  obtain ⟨FixMemMvPolynomialSymplecticGroup, hAddEqSup_2, hOneLeMul_3⟩ := D.mvPolynomialIdentity_29 hgA
  refine ⟨Q, hQ, ?_⟩
  have hT2Impl : 2 ≤ D.matrixIdentityLen := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.matrixIdentity_59 := Nat.mul_pos (by omega) (by omega)
    unfold matrixIdentityLen
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, hLeTransIdentity, hPowEqLeTrans_12, hPowEqLeSelfPow_6, hPowEqPowPos_6⟩ := addLePow_23 (t := D.t) hT2Impl
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.matrixIdentityLen by omega) D.addBound_59
  set bAImpl := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with hMem_21
  set b := (D.n * D.N + 1) * bAImpl + 1 with hb'
  have hrel : FixMemMvPolynomialSymplecticGroup * O = D.subfieldInProof_12 ^ (D.n * bAImpl) * Q := by
    apply IsFractionRing.injective (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, hOneLeMul_3, hO, hQ, show D.mvPolynomialInProof_80 = D.n * D.matrixIdentityLen from rfl]
    ring
  have hst : D.subfieldInProof_34 (D.T (∏ i, P i)) ∈ D.dataAt (3 * a + 2) :=
    D.prodMemDataAt 𝒞 h𝒞 ha lenInProof_12 P R hR
  have hbkImpl : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.hPowBound_30)
  have hAb : ∏ i, P i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ bAImpl := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : bAImpl ≤ (D.n * D.N + 1) * bAImpl := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep gam_3 (by exact_mod_cast h3)
  have hSubmoduleDepIdentity_9 : FixMemMvPolynomialSymplecticGroup ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (b : ℝ) :=
    Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hAddEqSup_2
        (by exact_mod_cast (show (D.n * D.N + 1) * bAImpl ≤ b by omega))
  have htrImpl := D.transfer (by omega) hbkImpl hn2 hAb hSubmoduleDepIdentity_9 hOneLeMul_3.symm
  have hEvalIdentity_2 : D.mvPolynomialElimInr FixMemMvPolynomialSymplecticGroup * D.mvPolynomialElimInr O = D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * bAImpl) * D.mvPolynomialElimInr Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have hidImpl : D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b) + D.n * bAImpl) * D.mvPolynomialElimInr Q =
      D.subfieldInProof_34 (D.T (∏ i, P i)) * (D.mvPolynomialElimInr O * D.mvPolynomialElimInr
          D.subfieldInProof_12 ^ (D.n * bAImpl + D.n * (2 * b - 1))) -
        (D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * bAImpl + D.n * (2 * b - 1)) * D.subfieldInProof_34 (D.T (∏ i, P i)) -
          D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b)) * D.mvPolynomialElimInr FixMemMvPolynomialSymplecticGroup) * D.mvPolynomialElimInr O := by
    linear_combination (-(D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b)))) * hEvalIdentity_2
  have hSubmoduleDepIdentity_10 : D.mvPolynomialElimInr O ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (((D.n * D.N + 1) * D.matrixIdentityLen : ℕ) : ℝ) :=
    D.submoduleDepMembership_14 (by rw [Pi.one_comp]; exact hHz)
  have hmult := mulMemDep hSubmoduleDepIdentity_10 (powMemDep D.subfieldMemSubmoduleDep_20 (D.n * bAImpl + D.n * (2 * b - 1)))
  have hmem : D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b) + D.n * bAImpl) * D.mvPolynomialElimInr Q ∈
      (D.dataAt (3 * a + 2) ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [hidImpl]
    refine sub_mem ?_ ?_
    · refine xMemDep le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) hmult)
      exact_mod_cast hLeTransIdentity
    · refine xMemDep le_sup_right ?_ (mulMemDep_2 htrImpl hSubmoduleDepIdentity_10)
      exact_mod_cast hn3
  have hB : D.mvPolynomialElimInr Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (D.c : ℝ) :=
    Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (D.submoduleDepMembership_14 (by rw [Pi.one_comp]; exact hNatDegreeLeN_2))
      (by exact_mod_cast hPowEqLeSelfPow_6)
  have hBMemSubmoduleDep : D.mvPolynomialElimInr Q ∈ submoduleDep p _ (PrimeFieldClosure p) D.τ (D.c : ℝ) :=
    Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (D.submoduleDepMembership_14
      (D.aMemMul (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.hValueNonneg_11 _).2) hNatDegreeLeN_2)) (by exact_mod_cast hPowEqPowPos_6)
  have hcan := D.bMemDataAt (j := 3 * a + 2) (by omega) hPowEqLeTrans_12 le_rfl hB hBMemSubmoduleDep hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.mvPolynomialElimInr Q * 1 ∈ (D.dataAt (3 * a + 2 + 1) ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (depMembership_2 (by positivity))
  rwa [mul_one] at h1

theorem algebIdentityHQ (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ} (ha : a < D.len)
    (lenInProof_12 : D.ContainsSpecialLinearNumberField 𝒞 a) : D.ContainsSpecialLinearNumberField 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.algebIdentity (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have hValuedStrictBound : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.matrixIdentity_59 + D.polynomialMvPolynomial_7 (a + 1) ≤
      D.polynomialMvPolynomial_7 a := by
    have h := D.matrixIdentityBound ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.matrixIdentity_59 ≤
        D.matrixIdentity_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have hByIdentity_296 : D.polynomialMvPolynomial_7 a ≤ D.matrixIdentityLen := by
    have := D.powBoundInProof_149 ha.le; omega
  have complexInProof_8 : (D.N + 1) * D.k + D.k ≤ D.matrixIdentity_59 := D.addLeMatrixIdentity
  have hCardEqCardLeUniv : D.isUnitGtElim D.k ≤ D.isUnitGtElim D.k := le_rfl
  have hInrMvPolynomial : D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixIdentity_59 :=
    (D.mulLeAdd_32 (D.submoduleSubfieldLeAdd 𝒞 a) hCardEqCardLeUniv).trans (D.iSupMonoLe (by exact_mod_cast complexInProof_8))
  have hMulEqAevalIdentity : (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixIdentity_59 := D.mulLeMatrixIdentity 𝒞 h𝒞 ha.le
  have hAevalEqPow : ∀ {Z : Submodule (PrimeFieldClosure p) D.Field} {x : ℕ}, Z ≤ D.isUnitGtElim x → ∀ j : ℕ, Z ^ j ≤
      D.isUnitGtElim (j * x : ℕ) :=
    fun hZImpl j => (pow_le_pow_left' hZImpl j).trans ((D.idealBound_10 j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.evalEqZero_4 ≤
      D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k ⊔ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, hvImpl, rfl⟩ := D.mvPolynomialEqValue 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, hvImpl, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.algebIdentity (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have hJLeM : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.submoduleLeOne _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at hJLeM hValuedStrictBound ⊢
  generalize hm : (D.H + 2) ^ a = m at hJLeM hValuedStrictBound ⊢
  rcases le_or_gt j L with hjL | hjL
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ j *
        ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m + L - j) *
        D.isUnitGtElim (D.polynomialMvPolynomial_7 (a + 1)) = (𝒞 a ⊔ D.evalEqZero_4) ^ m * (D.isUnitGtElim D.k ^ m *
          ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ r * (D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ j *
            D.isUnitGtElim (D.polynomialMvPolynomial_7 (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.evalEqZero_4) ^ m * D.isUnitGtElim (D.polynomialMvPolynomial_7 a) ≤ D.algebIdentity (3 * a) by
      rw [← hm]; exact D.powLeAlgebIdentity 𝒞 h𝒞 ha.le lenInProof_12).trans
      (D.valuationCondition_6 (D.dataAtBound_3 a)))
    refine (D.mulLeAdd_32 (D.mulLeAdd_32 (D.mulLeAdd_32 (hAevalEqPow hCardEqCardLeUniv m) (hAevalEqPow hMulEqAevalIdentity r)) (hAevalEqPow hInrMvPolynomial j))
        le_rfl).trans
      (D.iSupMonoLe ?_)
    have : m * D.k + r * D.matrixIdentity_59 + j * D.matrixIdentity_59 + D.polynomialMvPolynomial_7 (a + 1) ≤ D.polynomialMvPolynomial_7 a := by
      have h1 : m * D.k ≤ m * D.matrixIdentity_59 := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.matrixIdentity_59 + j * D.matrixIdentity_59 = L * D.matrixIdentity_59 := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.matrixIdentity_59 = m * D.matrixIdentity_59 + L * D.matrixIdentity_59 := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m + L - (L + s)) *
        D.isUnitGtElim (D.polynomialMvPolynomial_7 (a + 1)) = D.submoduleSubfield_36 𝒞 a ^ L * (D.isUnitGtElim D.k ^ L *
          (D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ s * ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m - s) *
            D.isUnitGtElim (D.polynomialMvPolynomial_7 (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have hAddEqSup : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.matrixIdentity_59 + (m - s) * D.matrixIdentity_59 + D.polynomialMvPolynomial_7 (a + 1)) ≤ D.matrixIdentityLen := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.matrixIdentity_59 := by
        have := Nat.mul_le_mul_left L complexInProof_8
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.matrixIdentity_59 + (m - s) * D.matrixIdentity_59 = m * D.matrixIdentity_59 := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.matrixIdentity_59 = m * D.matrixIdentity_59 + L * D.matrixIdentity_59 := Nat.add_mul _ _ _
      omega
    have hspanImpl : D.isUnitGtElim D.k ^ L * (D.submoduleSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ s *
        ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m - s) * D.isUnitGtElim (D.polynomialMvPolynomial_7 (a + 1)) ≤
          D.isUnitGtElim (L * D.k + s * D.matrixIdentity_59 + (m - s) * D.matrixIdentity_59 + D.polynomialMvPolynomial_7 (a + 1) : ℕ) :=
      (D.mulLeAdd_32 (D.mulLeAdd_32 (D.mulLeAdd_32 (hAevalEqPow hCardEqCardLeUniv L) (hAevalEqPow hInrMvPolynomial s)) (hAevalEqPow hMulEqAevalIdentity (m - s)))
          le_rfl).trans
        (D.iSupMonoLe (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.submoduleSubfieldBound_8 𝒞 a L) hspanImpl).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.algebIdentity (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.subfieldMemAlgebIdentity 𝒞 h𝒞 ha lenInProof_12 P hP hz hAddEqSup
    · rw [zero_mul]; exact (D.algebIdentity (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
