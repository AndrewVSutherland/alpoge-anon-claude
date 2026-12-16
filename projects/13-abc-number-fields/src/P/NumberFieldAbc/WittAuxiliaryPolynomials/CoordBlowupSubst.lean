import P.NumberFieldAbc.WittAuxiliaryPolynomials.Count
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Count
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open scoped ENNReal

theorem finsuppEqMul_3 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (analyticAtMatrix p) (Finsupp.equivFunOnFinite.symm a) = p * WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wittVector_10 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • analyticAtMatrix p v) (fun _ => zero_smul ℕ _),
      WittVectorDegrees.ProjectiveVarietiesCondition.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, analyticAtMatrix, WittVectorDegrees.wittVector_10, pow_succ]
  ring

theorem finsuppEqMul_4 (p : ℕ) {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a) =
        p * WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wittVector_8 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • mvPolynomialWittVector_3 p i v)
      (fun _ => zero_smul ℕ _), WittVectorDegrees.ProjectiveVarietiesCondition.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mvPolynomialWittVector_3, WittVectorDegrees.wittVector_8]
  split_ifs <;> ring

theorem finsuppIdentity_50 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞)
    (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    eNNReal_3 p (m := m + 1) x A =
      WittVectorDegrees.eNNRealLeMetric (n := s) (m := m) (x ^ p) (WittVectorDegrees.wittVector_10 p)
          (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold eNNReal_3 WittVectorDegrees.eNNRealLeMetric
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsuppEqMul_3, pow_mul]
  · simp only [h, ↓reduceIte]

theorem finsuppWeight_14 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * eNNReal_3 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      2 * 2 ^ h * eNNReal_3 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsuppIdentity_50, finsuppIdentity_50, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WittVectorDegrees.eNNRealLeMetric ((z ^ p) ^ 2) (WittVectorDegrees.wittVector_10 p)
        (fun a => K < Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WittVectorDegrees.eNNRealLeMetric ((z ^ p) ^ 2) (WittVectorDegrees.wittVector_10 p)
          (fun a => 2 * u * p ^ m < a.wt (WittVectorDegrees.wittVector_8 p i)) := by
        gcongr
        refine WittVectorDegrees.CountImpl.sumLeSumOfSubsetOfNonnegLogNonnegLe _ _ fun a ha => ?_
        rw [finsuppEqMul_4] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WittVectorDegrees.matrixIdentity_88 hp hz' hh i

theorem finsuppWeight_16 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * eNNReal_3 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with ratFunc_83
  have hz2 : z ^ 2 = x := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsuppWeight_14 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := eNNReal_3 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (mvPolynomialWittVector_3 p i) b)
  set Z := eNNReal_3 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNeInProof : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hNeInProof hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end Arithmetic.WittVectorMethod.CharPAuxiliary

theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_3 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.ENNRealENNRealCondition_3 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic.WittVectorMethod.CharPAuxiliary.finsuppWeight_16 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary.WeightSubsingletonOrNontrivialTheory
open MvPolynomial WittVectorDegrees

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def addSubgroupMvPolynomial (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem supportIff_4 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem supportIffCApplyMem (a : R) : C a ∈ addSubgroupMvPolynomial (σ := σ) w 0 := (supportIff_4 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem mvPolynomialMembership_12 (v : σ) : (X v : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (w v) :=
  (supportIff_4 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def mvPolynomialInProof_97 : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPolynomial w
  one := C_1 (R := R) ▸ supportIffCApplyMem w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem monotoneMvPolynomial_3 : Monotone (mvPolynomialInProof_97 (R := R) w).F := fun _ _ hxy _ hP =>
  (supportIff_4 w).2 fun b hb => ((supportIff_4 w).1 hP b hb).trans hxy

theorem iffSupportIffCastLe {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w (N : ℤ) ↔ PolynomialCondition w N P := by
  simp only [supportIff_4, PolynomialCondition, Nat.cast_le]

theorem powMemMul_2 {S : Type} [CommRing S] (Φ : MulCompatibleAddSubgroups S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem prodMemFinsupp {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ addSubgroupMvPolynomial w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ addSubgroupMvPolynomial w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (mvPolynomialInProof_97 w').one
    | insert v t hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl, Nat.cast_add]
      have h1 := powMemMul_2 (mvPolynomialInProof_97 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (mvPolynomialInProof_97 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem aevalMembership_5 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ addSubgroupMvPolynomial w x) :
    aeval φ Q ∈ addSubgroupMvPolynomial w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvPolynomialInProof_97 w').mul (supportIffCApplyMem w' (Q.coeff b)) (prodMemFinsupp w w' φ hφ b)
  rw [zero_add] at h
  exact monotoneMvPolynomial_3 w' ((supportIff_4 w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem wittVectorIdentity_13 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A)
    (y : Fin m → A) :
    WittVector.map g (inlIdentity p x₀ y) = inlIdentity p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [inlIdentity]
  · simp only [inlIdentity, WittVector.coeff_mk]
    split_ifs <;> simp

def wittVector_70 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  inlIdentity p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else inlIdentity p 1 fun j => y (i, j))

theorem wittVectorIdentity_53 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittVector_70 p y n i₀ i) = wittVector_70 p (fun v => g (y v)) n i₀ i := by
  unfold wittVector_70
  split_ifs <;> simp [wittVectorIdentity_13]

def wittVectorToNat (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    mvPolynomialWittVector_2 R s m :=
  (wittVector_70 p (X : Fin s × Fin m → mvPolynomialWittVector_2 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem aevalIdentity_161 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    aevalInlIdentity p R m e i₀ = aeval (wittVectorToNat p R m e i₀) :=
  rfl

theorem mvPolynomialInProof_358 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    CoeffCondition_3 (mvPolynomialInProof_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
            (inlIdentity p (A := mvPolynomialWittVector_2 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlIdentity] using (mvPolynomialInProof_97 (R := R) (analyticAtMatrix p (s := s) (m := m))).one
  · simp only [inlIdentity, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPolynomial_3 _ (le_of_eq ?_)
          (mvPolynomialMembership_12 (R := R) (analyticAtMatrix p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [analyticAtMatrix]
      push_cast
      ring
    · exact zero_mem _

theorem coeffMembership_8 {R : Type} [CommRing R] {s m : ℕ} [CharP (mvPolynomialWittVector_2 R s m) p] (n : ℕ)
    (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (wittVector_70 p (X : Fin s × Fin m → mvPolynomialWittVector_2 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      addSubgroupMvPolynomial (analyticAtMatrix p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPolynomial_3 (R := R) (analyticAtMatrix p (s := s) (m := m))
  have h1 : CoeffCondition_3 (mvPolynomialInProof_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else inlIdentity p (A := mvPolynomialWittVector_2 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact AnalyticAtCondition.toR hm AnalyticAtCondition.ackMembership
    · exact mvPolynomialInProof_358 p v.1
  have h : CoeffCondition_3 (mvPolynomialInProof_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (wittVector_70 p (X : Fin s × Fin m → mvPolynomialWittVector_2 R s m) n i₀ v.1) := by
    unfold wittVector_70
    simpa only [add_zero] using CoeffCondition_3.mul hm (CoeffCondition_3.pow hm (mvPolynomialInProof_358 p i₀) n) h1
  have hvImpl := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem subsingletonOrNontrivialAbsurd_3 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mvPolynomialWittVector_2 R s m) (N : ℕ) (hQ : PolynomialCondition (analyticAtMatrix p) N Q) : PolynomialCondition (analyticAtMatrix p) N (aevalInlIdentity p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (mvPolynomialWittVector_2 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (mvPolynomialWittVector_2 R s m)).injective p
    rw [← iffSupportIffCastLe] at hQ ⊢
    rw [aevalIdentity_161]
    exact aevalMembership_5 _ _ _ (fun v => coeffMembership_8 p _ i₀ v) hQ

theorem coeffMemV {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s)
    (Q : mvPolynomialWittVector_2 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (aevalInlIdentity p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      wittVectorToNat p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
          fun v =>
    RingHom.mem_range.2 ⟨wittVectorToNat p K m e i₀ v, by
      unfold wittVectorToNat
      rw [← WittVector.map_coeff, wittVectorIdentity_53]
      simp [map_X]⟩
  rw [aevalIdentity_161, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hprodImpl : (c.prod fun v k => wittVectorToNat p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, wittVectorToNat p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hprodImpl
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem evalIdentity_264 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mvPolynomialWittVector_2 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (aevalInlIdentity p R m e i₀ Q) =
      eval₂ f (fun v => (wittVector_70 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (mvPolynomialWittVector_2 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (aevalInlIdentity p R m e i₀ Q) = _
  rw [aevalIdentity_161, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, wittVectorToNat]
  rw [← WittVector.map_coeff, wittVectorIdentity_53]
  simp

end Arithmetic.WittVectorMethod.CharPAuxiliary.WeightSubsingletonOrNontrivialTheory

open Arithmetic.WittVectorMethod.CharPAuxiliary.WeightSubsingletonOrNontrivialTheory in
theorem Arithmetic.WittVectorMethod.CharPAuxiliary.coordBlowupSubst : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.WittVectorMethod.CharPAuxiliary.SubmoduleCoeffCondition p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => subsingletonOrNontrivialAbsurd_3 p K e i₀ Q N hN, fun V hV b => coeffMemV p K e i₀ Q V hV b,
    fun A _ f v' => evalIdentity_264 p e i₀ Q f v'⟩

end

end
