import P.NumberFieldAbc.WittAuxiliaryPolynomials.FinsuppSingle
import P.NumberFieldAbc.WittAuxiliaryPolynomials.CoordBlowupSubst

section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution.HqSubsingletonOrNontrivialTheory
open MvPolynomial WittVectorDegrees Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.CharPAuxiliary.WeightSubsingletonOrNontrivialTheory

variable (p : ℕ) [Fact p.Prime]

abbrev arithmeticSubmoduleMatrix_58 (s m : ℕ) := Option (Fin s) × Fin m

def arithmeticSubmoduleMatrix_60 {s m : ℕ} (v : arithmeticSubmoduleMatrix_58 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def arithmeticSubmoduleMatrix_52 {s m : ℕ} (v : arithmeticSubmoduleMatrix_58 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def wittVector_95 {A : Type} [CommRing A] {s m : ℕ} (y : arithmeticSubmoduleMatrix_58 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  inlIdentity p 1 (fun j => y (none, j)) ^ n * inlIdentity p 1 (fun j => y (some i, j))

def mvPolynomialInProof_628 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R :=
  (wittVector_95 p (X : arithmeticSubmoduleMatrix_58 s m → MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def mvPolynomialInProof_601 (R : Type) [CommRing R] {s m : ℕ} : arithmeticSubmoduleMatrix_58 s m → MvPolynomial (jacInProof s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def coeffInProof_25 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : arithmeticSubmoduleMatrix_58 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def mvPolynomialInProof_430 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : mvPolynomialWittVector_2 R s m) :
    MvPolynomial (jacInProof s m) R :=
  ∑ b ∈ (aeval (mvPolynomialInProof_628 p R e) q).support, C ((aeval (mvPolynomialInProof_628 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (arithmeticSubmoduleMatrix_52 p) b) * ∏ v ∈ b.support,
        mvPolynomialInProof_601 p R v ^ b v

theorem inlIdentityIdentity_6 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (inlIdentity p x₀ y).coeff 0 = x₀ := by
  simp [inlIdentity]

theorem inlIdentityIdentity_4 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (inlIdentity p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [inlIdentity, h]

theorem coeffIdentity_4 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem wittVectorIdentity_110 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : arithmeticSubmoduleMatrix_58 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (wittVector_95 p y n i) =
        wittVector_95 p (fun v => g (y v)) n i := by
  simp [wittVector_95, wittVectorIdentity_13]

theorem mvPolynomialInProof_650 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    CoeffCondition_3 (mvPolynomialInProof_97 (R := R) (arithmeticSubmoduleMatrix_60 p (s := s) (m := m))) 0 m
      (inlIdentity p (A := MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlIdentity] using (mvPolynomialInProof_97 (R := R) (arithmeticSubmoduleMatrix_60 p (s := s) (m := m))).one
  · simp only [inlIdentity, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPolynomial_3 _ (le_of_eq ?_)
          (mvPolynomialMembership_12 (R := R) (arithmeticSubmoduleMatrix_60 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [arithmeticSubmoduleMatrix_60]
      push_cast
      ring
    · exact zero_mem _

theorem mvPolynomialMembership_47 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : mvPolynomialInProof_628 p R e v ∈ addSubgroupMvPolynomial (arithmeticSubmoduleMatrix_60 p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPolynomial_3 (R := R) (arithmeticSubmoduleMatrix_60 p (s := s) (m := m))
  have h : CoeffCondition_3 (mvPolynomialInProof_97 (R := R) (arithmeticSubmoduleMatrix_60 p (s := s) (m := m))) 0 m
      (wittVector_95 p (X : arithmeticSubmoduleMatrix_58 s m → MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold wittVector_95
    simpa only [add_zero] using
      CoeffCondition_3.mul hm (CoeffCondition_3.pow hm (mvPolynomialInProof_650 p none) _) (mvPolynomialInProof_650 p (some v.1))
  have hvImpl := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring

theorem aevalMvPolynomial_13 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolynomialWittVector_2 R s m) (hq : PolynomialCondition (analyticAtMatrix p) W q) :
        PolynomialCondition (arithmeticSubmoduleMatrix_60 p) W (aeval (mvPolynomialInProof_628 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R)).injective p
    rw [← iffSupportIffCastLe] at hq ⊢
    exact aevalMembership_5 _ _ _ (fun v => mvPolynomialMembership_47 p e v) hq

theorem finsuppBound_20 {s m : ℕ} (b : arithmeticSubmoduleMatrix_58 s m →₀ ℕ) :
    Finsupp.weight (arithmeticSubmoduleMatrix_52 p) b ≤ Finsupp.weight (arithmeticSubmoduleMatrix_60 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, arithmeticSubmoduleMatrix_52, arithmeticSubmoduleMatrix_60]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem algebraMapRange {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem aevalMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : mvPolynomialWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : arithmeticSubmoduleMatrix_58 s m →₀ ℕ) :
    (aeval (mvPolynomialInProof_628 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvPolynomialInProof_628 p R e v ∈ (MvPolynomial.map (σ := arithmeticSubmoduleMatrix_58 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨mvPolynomialInProof_628 p K e v, by
      unfold mvPolynomialInProof_628
      rw [← WittVector.map_coeff, wittVectorIdentity_110]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprodImpl : (c.prod fun v k => mvPolynomialInProof_628 p R e v ^ k) ∈
      (MvPolynomial.map (σ := arithmeticSubmoduleMatrix_58 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, mvPolynomialInProof_628 p R e v ^ c v) ∈ _)
  exact algebraMapRange V (hq c) hprodImpl b

theorem mvPolynomialMemMul {R : Type} [CommRing R] {s m : ℕ} (v : arithmeticSubmoduleMatrix_58 s m) :
    mvPolynomialInProof_601 p R v ∈ addSubgroupMvPolynomial (smoothTransitionLog p) ((2 * arithmeticSubmoduleMatrix_52 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotoneMvPolynomial_3 _ (Nat.cast_le.2 ?_)
        (mvPolynomialMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, j.succ)))
    simp only [smoothTransitionLog, arithmeticSubmoduleMatrix_52, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvPolynomialInProof_97 (R := R) (smoothTransitionLog p (s := s) (m := m))).mul
      (powMemMul_2 (mvPolynomialInProof_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
        (mvPolynomialMembership_12 (R := R) (smoothTransitionLog p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvPolynomialMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (some i, j.succ)))
    refine monotoneMvPolynomial_3 _ (le_of_eq ?_) h
    simp only [smoothTransitionLog, arithmeticSubmoduleMatrix_52, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem mvPolynomialInProof_408 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolynomialWittVector_2 R s m) (hq : PolynomialCondition (analyticAtMatrix p) W q) :
        PolynomialCondition (smoothTransitionLog p) (2 * W) (mvPolynomialInProof_430 p R W e q) := by
  classical
  have hq'' := aevalMvPolynomial_13 p K e q hq
  rw [← iffSupportIffCastLe]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (arithmeticSubmoduleMatrix_52 p) b ≤ W := (finsuppBound_20 p b).trans (hq'' b hb)
  have hG := prodMemFinsupp (fun v => 2 * arithmeticSubmoduleMatrix_52 p v) (smoothTransitionLog p) (mvPolynomialInProof_601 p R)
      (mvPolynomialMemMul p) b
  rw [Finsupp.prod] at hG
  have h := (mvPolynomialInProof_97 (smoothTransitionLog p)).mul ((mvPolynomialInProof_97 (smoothTransitionLog p)).mul
    (supportIffCApplyMem (smoothTransitionLog p) ((aeval (mvPolynomialInProof_628 p R e) q).coeff b))
    (powMemMul_2 (mvPolynomialInProof_97 (smoothTransitionLog p))
        (mvPolynomialMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, 0) : jacInProof s m))
      (W - Finsupp.weight (arithmeticSubmoduleMatrix_52 p) b))) hG
  refine monotoneMvPolynomial_3 (smoothTransitionLog p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * arithmeticSubmoduleMatrix_52 p v) b = 2 * Finsupp.weight (arithmeticSubmoduleMatrix_52 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : smoothTransitionLog p (Sum.inl (none, 0) : jacInProof s m) = 1 := by simp [smoothTransitionLog]
  have hFinsuppEqCastLe : (Finsupp.weight (arithmeticSubmoduleMatrix_52 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem mvPolynomialMemV_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : mvPolynomialWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : jacInProof s m →₀ ℕ) :
    (mvPolynomialInProof_430 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : jacInProof s m,
      (X v : MvPolynomial (jacInProof s m) R) ∈
          (MvPolynomial.map (σ := jacInProof s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : arithmeticSubmoduleMatrix_58 s m,
      mvPolynomialInProof_601 p R v ∈ (MvPolynomial.map (σ := jacInProof s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [mvPolynomialInProof_601]
      exact hX _
    · simp only [mvPolynomialInProof_601]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvPolynomialInProof_430, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact algebraMapRange V (aevalMemV p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem evalIdentity_261 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : mvPolynomialWittVector_2 R s m)
    (f : R →+* A) (y : arithmeticSubmoduleMatrix_58 s m → A) :
    eval₂ f y (aeval (mvPolynomialInProof_628 p R e) q) =
      eval₂ f (fun v => (wittVector_95 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (arithmeticSubmoduleMatrix_58 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (mvPolynomialInProof_628 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvPolynomialInProof_628]
  rw [← WittVector.map_coeff, wittVectorIdentity_110]
  simp

theorem powEqMul_39 {A : Type} [CommRing A] {x₀ x' u₀ wittVector_125 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * wittVector_125 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * wittVector_125) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem wittVectorCoeff_4 {A : Type} [CommRing A] [CharP A p] (wittVector_115 : CharPWittVectorCondition_2 p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittVector_95 p (coeffInProof_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (inlIdentity p 1 fun j =>
      coeffInProof_25 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WittVectorDegrees.wittVectorIffCoeff]
    intro j hj
    rw [WittVectorDegrees.wittVectorEqCoeff]
    rcases j with _ | j
    · rw [inlIdentityIdentity_6, pow_zero, pow_one]
      linear_combination -ha
    · rw [inlIdentityIdentity_4 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (inlIdentity p 1 fun j => coeffInProof_25 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WittVectorDegrees.wittVectorIffCoeff]
    intro j hj
    rw [WittVectorDegrees.wittVectorEqCoeff]
    rcases j with _ | j
    · rw [inlIdentityIdentity_6, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [inlIdentityIdentity_4 p _ _ (by omega : j < m)]
      rfl
  have htrImpl : WittVector.truncate (m + 1)
      (wittVector_95 p (coeffInProof_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittVector_95, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffIdentity_4, coeffIdentity_4] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      powEqMul_39 (hx i) ha (ht i) h0
  rw [WittVectorDegrees.wittVectorIffCoeff.1 htrImpl n hn, ← hc,
      ← wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WittVectorDegrees.wittVectorEqCoeff]

theorem inlCoeff_4 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : arithmeticSubmoduleMatrix_58 s m) :
    elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ arithmeticSubmoduleMatrix_52 p v * coeffInProof_25 p u u' a
        (fun i => t i * a) v =
      eval₂ f (elimCoeff p u u' t) (mvPolynomialInProof_601 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolynomialInProof_601, coeffInProof_25, arithmeticSubmoduleMatrix_52, eval₂_X, elimCoeff, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolynomialInProof_601, coeffInProof_25, arithmeticSubmoduleMatrix_52, eval₂_mul, eval₂_pow, eval₂_X, elimCoeff, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end Arithmetic.WittVectorMethod.BlowupSubstitution.HqSubsingletonOrNontrivialTheory

open MvPolynomial Arithmetic.WittVectorMethod.BlowupSubstitution.HqSubsingletonOrNontrivialTheory in
theorem Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_4 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.WittVectorMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition_7 p K := by
  intro p _ K _ _ wittVector_115 familyInProof_3 R _ _ s m W V q hV hW e
  unfold Arithmetic.WittVectorMethod.BlowupSubstitution.SubalgebraEndMvPolynomialCondition
  refine ⟨mvPolynomialInProof_430 p R W e q, mvPolynomialMemV_2 p e q V hV, mvPolynomialInProof_408 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : Arithmetic.WittVectorMethod.BlowupSubstitution.elimCoeff p u u' t (Sum.inl (none, 0) : Arithmetic.WittVectorMethod.BlowupSubstitution.jacInProof s m) =
      u.coeff 0 := by
    simp [Arithmetic.WittVectorMethod.BlowupSubstitution.elimCoeff]
  have key := familyInProof_3 R A (arithmeticSubmoduleMatrix_58 s m) (Arithmetic.WittVectorMethod.BlowupSubstitution.jacInProof s m) f.toRingHom (arithmeticSubmoduleMatrix_52 p) W
    (aeval (mvPolynomialInProof_628 p R e) q) (coeffInProof_25 p u u' a fun i => t i * a) (mvPolynomialInProof_601 p R)
        (Arithmetic.WittVectorMethod.BlowupSubstitution.elimCoeff p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (finsuppBound_20 p b).trans (aevalMvPolynomial_13 p K e q hW b hb))
    (inlCoeff_4 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [mvPolynomialInProof_430]
  refine Eq.trans ?_ key
  rw [evalIdentity_261]
  congr 2
  funext v
  rw [wittVectorCoeff_4 p wittVector_115 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
