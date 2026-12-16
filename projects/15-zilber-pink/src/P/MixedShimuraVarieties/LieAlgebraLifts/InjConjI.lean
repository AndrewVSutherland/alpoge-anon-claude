import Mathlib

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.subringConditionYPairCondition
open Matrix Complex Module

def cjImpl {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem addIdentity_509 (A B : Matrix m n ℂ) : cjImpl (A + B) = cjImpl A + cjImpl B := by ext; simp [cjImpl]
theorem subIffAdd (A B : Matrix m n ℂ) : cjImpl (A - B) = cjImpl A - cjImpl B := by ext; simp [cjImpl]
theorem matrixEqZero_59 : cjImpl (0 : Matrix m n ℂ) = 0 := by ext; simp [cjImpl]
theorem zIdentity_13 (A : Matrix m n ℂ) : cjImpl (cjImpl A) = A := by ext; simp [cjImpl]
theorem starRingEndIdentity_12 (t : ℂ) (A : Matrix m n ℂ) : cjImpl (t • A) = (starRingEnd ℂ t) • cjImpl A := by ext; simp [cjImpl]
theorem mulIdentity_1322 (t : ℝ) (A : Matrix m n ℂ) : cjImpl ((t * I) • A) = -(t * I) • cjImpl A := by ext; simp [cjImpl]
theorem mulIdentity_51 [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : cjImpl (A * B) = cjImpl A * cjImpl B := Matrix.map_mul

def grpOver (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | cjImpl A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, addIdentity_509]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, matrixEqZero_59]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, starRingEndIdentity_12]; exact K.smul_mem _ a

theorem finrankIdentity_135 (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (grpOver K) = finrank ℂ K := by
  let e : grpOver K ≃+ K :=
    { toFun := fun A => ⟨cjImpl A.1, A.2⟩
      invFun := fun A => ⟨cjImpl A.1, show cjImpl (cjImpl A.1) ∈ K by rw [zIdentity_13]; exact A.2⟩
      left_inv := fun A => Subtype.ext (zIdentity_13 _)
      right_inv := fun A => Subtype.ext (zIdentity_13 _)
      map_add' := fun A B => Subtype.ext (addIdentity_509 _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (starRingEndIdentity_12 _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem cardIdentityIdentity_4 {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem linearCombinationNormEq {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [cardIdentityIdentity_4]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem equivEqZero {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem finrankIdentity_129 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure RealDepData (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  bkImpl : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, bkImpl p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  colIdentity : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', bkImpl b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, cjImpl (el (c, a, b, S)) = el (starRingEnd ℂ c, cjImpl a, cjImpl b, cjImpl S)
  hMem_18 : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, cjImpl A ∈ h

namespace RealDepData
variable (X : RealDepData n m r)

structure SubfieldIntermediateFieldCondition (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  sq0Impl : j * j = -1
  re : cjImpl j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def submoduleMatrix_5 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def submoduleMatrix_9 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def submoduleMatrix : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def submoduleMatrix_16 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def submoduleMatrix_10 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.submoduleMatrix_5 J ⊔ X.submoduleMatrix ⊔ grpOver (X.submoduleMatrix_9 J)
def submoduleMatrix_4 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.submoduleMatrix_5 J ⊓ X.submoduleMatrix ⊔ X.submoduleMatrix_16 ⊔ grpOver (X.submoduleMatrix_5 J ⊓ X.submoduleMatrix)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem submoduleMatrixIffMul_2 {A : Matrix n n ℂ} : A ∈ X.submoduleMatrix_5 J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem submoduleMatrixIffMul {A : Matrix n n ℂ} : A ∈ X.submoduleMatrix_9 J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem submoduleMatrixIff_8 {A : Matrix n n ℂ} : A ∈ X.submoduleMatrix ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem submoduleMatrixIff_5 {A : Matrix n n ℂ} : A ∈ X.submoduleMatrix_16 ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem SubfieldIntermediateFieldCondition.D (P : X.SubfieldIntermediateFieldCondition J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.colIdentity _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem SubfieldIntermediateFieldCondition.oneBound_21 (P : X.SubfieldIntermediateFieldCondition J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.bkImpl x b - (2 * I) • S) := by
  rw [P.eq, X.colIdentity _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem SubfieldIntermediateFieldCondition.jjImpl (P : X.SubfieldIntermediateFieldCondition J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.sq0Impl, Matrix.neg_mul, Matrix.one_mul]

theorem SubfieldIntermediateFieldCondition.depIdentity_8 (P : X.SubfieldIntermediateFieldCondition J j x y) (a : Matrix m m ℂ) : cjImpl (ad j a) = ad j (cjImpl a) := by
  rw [cardIdentityIdentity_4, subIffAdd, mulIdentity_51, mulIdentity_51, P.re, cardIdentityIdentity_4]

theorem SubfieldIntermediateFieldCondition.valuationBound_7 (P : X.SubfieldIntermediateFieldCondition J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.submoduleMatrix_5 J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (submoduleMatrixIffMul_2.1 h).2
  obtain ⟨b1Impl, S1, e1⟩ := P.D c ha b S
  obtain ⟨b2Impl, S2Impl, e2⟩ := P.D 0 (X.hMem_18 _ P.sp _ ha) b1Impl S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem SubfieldIntermediateFieldCondition.valuationEqOne_3 (P : X.SubfieldIntermediateFieldCondition J j x y) {A : Matrix n n ℂ} (h : A ∈ grpOver (X.submoduleMatrix_9 J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := submoduleMatrixIffMul.1 h
  refine ⟨zIdentity_13 A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨b1Impl, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨k1Impl, k2Impl, k3⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : cjImpl A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (equivEqZero i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, k1Impl, k2Impl, k3, ← map_smul]
    simp
  refine ⟨cjImpl a, cjImpl b, cjImpl S, by rw [← zIdentity_13 A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.depIdentity_8, k1Impl]
    simpa using mulIdentity_1322 2 a
  · have a1 : a = 0 := by rw [← zIdentity_13 a, a0, matrixEqZero_59]
    rw [e2, a1, P.oneBound_21, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, l2Impl⟩ := X.inj _ _ _ _ h2
    have hLogNonnegIdentity : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have b0Impl : b = 0 := by
      have := P.jjImpl b
      rw [hLogNonnegIdentity, Matrix.mul_smul, hLogNonnegIdentity] at this
      exact equivEqZero (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have hOutIdentity : X.bkImpl x b - (2 * I) • S - (2 * I) • S = 0 := l2Impl
    rw [b0Impl, map_zero] at hOutIdentity
    have S0 : S = 0 := equivEqZero (t := 4 * I) (by simp) (by linear_combination (norm := module) -hOutIdentity)
    rw [← zIdentity_13 A, e2, a1, b0Impl, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, matrixEqZero_59]

theorem SubfieldIntermediateFieldCondition.matrixEqZero_15 (P : X.SubfieldIntermediateFieldCondition J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.bkImpl x b = (2 * I) • S := by
  rw [P.oneBound_21, P.oneBound_21, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, l2Impl⟩ := X.inj _ _ _ _ h
  have hLogNonnegIdentity : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have hOutIdentity : X.bkImpl x (j * b - I • b) - (2 * I) • (X.bkImpl x b - (2 * I) • S) -
    (2 * I) • (X.bkImpl x b - (2 * I) • S) = 0 := l2Impl
  rw [Matrix.mul_sub, Matrix.mul_smul, P.jjImpl] at hLogNonnegIdentity
  have k : j * b - I • b = 0 :=
    equivEqZero (t := 4 * I) (by simp) (by linear_combination (norm := module) -hLogNonnegIdentity - I_mul_I • b)
  rw [k, map_zero] at hOutIdentity
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (equivEqZero (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -hOutIdentity))⟩

theorem aevalElim {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact equivEqZero (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem SubfieldIntermediateFieldCondition.mulEqSubring (P : X.SubfieldIntermediateFieldCondition J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.submoduleMatrix_5 J ⊔ X.submoduleMatrix) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.submoduleMatrix_5 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, b1Impl, S1, rfl⟩ := submoduleMatrixIff_8.1 hq
  have e1 : p = X.el (c, a, b - b1Impl, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, b2Impl, S2Impl, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.valuationBound_7 ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem SubfieldIntermediateFieldCondition.submoduleMatrixEqFinrank_2 (P : X.SubfieldIntermediateFieldCondition J j x y) : X.submoduleMatrix_10 J ≤ X.h ∧ finrank ℂ (X.submoduleMatrix_10 J) + finrank ℂ ↥(X.submoduleMatrix_5 J ⊓ X.submoduleMatrix) =
    finrank ℂ (X.submoduleMatrix_5 J) + finrank ℂ X.submoduleMatrix + finrank ℂ (X.submoduleMatrix_9 J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.valuationEqOne_3 h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.submoduleMatrix_5 J) X.submoduleMatrix
  have h2 := finrankIdentity_129 (X.submoduleMatrix_5 J ⊔ X.submoduleMatrix) (grpOver (X.submoduleMatrix_9 J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, k1Impl, k2Impl⟩ := P.valuationEqOne_3 b
    exact k2Impl (aevalElim (P.mulEqSubring a).1 k1Impl))
  rw [finrankIdentity_135] at h2
  unfold submoduleMatrix_10
  omega

theorem SubfieldIntermediateFieldCondition.submoduleMatrixEqFinrank (P : X.SubfieldIntermediateFieldCondition J j x y) : X.submoduleMatrix_4 J ≤ X.submoduleMatrix ∧ finrank ℂ (X.submoduleMatrix_4 J) =
    2 * finrank ℂ ↥(X.submoduleMatrix_5 J ⊓ X.submoduleMatrix) + finrank ℂ X.submoduleMatrix_16 := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.submoduleMatrix_5 J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.matrixEqZero_15 h.2).2
    rw [map_zero] at this
    rw [equivEqZero (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => submoduleMatrixIff_8.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := submoduleMatrixIff_8.1 h.2
    exact submoduleMatrixIff_8.2 ⟨zIdentity_13 A ▸ X.hc _ a, cjImpl b, cjImpl S, by rw [← zIdentity_13 A, ← e, X.conj, map_zero, matrixEqZero_59]⟩
  have h1 := finrankIdentity_129 (X.submoduleMatrix_5 J ⊓ X.submoduleMatrix) X.submoduleMatrix_16 (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := finrankIdentity_129 (X.submoduleMatrix_5 J ⊓ X.submoduleMatrix ⊔ X.submoduleMatrix_16) (grpOver (X.submoduleMatrix_5 J ⊓ X.submoduleMatrix)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, b1Impl, S1, rfl⟩ := submoduleMatrixIff_8.1 hp.2
    obtain ⟨-, S2Impl, rfl⟩ := submoduleMatrixIff_5.1 hq
    have b' : cjImpl (X.el (0, 0, b1Impl, S1) + X.el (0, 0, 0, S2Impl)) ∈ X.submoduleMatrix_5 J := b.1
    have e : cjImpl (X.el (0, 0, b1Impl, S1) + X.el (0, 0, 0, S2Impl)) = X.el (0, 0, cjImpl b1Impl, cjImpl (S1 + S2Impl)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, matrixEqZero_59]
    rw [e] at b'
    have k1Impl := congrArg cjImpl (P.matrixEqZero_15 hp.1.2).1
    rw [mulIdentity_51, P.re, starRingEndIdentity_12, conj_I, (P.matrixEqZero_15 b'.2).1] at k1Impl
    have k2Impl : cjImpl b1Impl = 0 := equivEqZero (t := 2 * I) (by simp) (by linear_combination (norm := module) k1Impl)
    rw [k2Impl] at b' e
    rw [← zIdentity_13 (_ + _), e, z _ b', matrixEqZero_59])
  rw [finrankIdentity_135] at h2
  unfold submoduleMatrix_4
  omega

theorem SubfieldIntermediateFieldCondition.submoduleMembership_2 (P : X.SubfieldIntermediateFieldCondition J j x y) (hJImpl : J ∈ X.h) : X.h ≤ X.submoduleMatrix_10 J ∧ X.submoduleMatrix ≤ X.submoduleMatrix_4 J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ hJImpl _ (X.hb _ hJImpl _ h)) (X.h.smul_mem _ (X.hb _ hJImpl _ h)))
  have mvPolynomialInProof : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.submoduleMatrix_5 J := fun A h =>
    submoduleMatrixIffMul_2.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, linearCombinationNormEq P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have k1Impl : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.submoduleMatrix_9 J := fun A h =>
    submoduleMatrixIffMul.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, linearCombinationNormEq P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨b1Impl, S1, e1⟩ := P.D c ha b S
    obtain ⟨b2Impl, S2Impl, e2⟩ := P.D 0 (X.hMem_18 _ P.sp _ ha) b1Impl S1
    refine ⟨(8 : ℂ)⁻¹ • (b2Impl - t • b1Impl), (8 : ℂ)⁻¹ • (S2Impl - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have isUnitEqMul : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.oneBound_21, P.oneBound_21, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.jjImpl]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have e3Impl : cjImpl a' = a := by
      have := congrArg cjImpl e'
      rw [zIdentity_13, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨b1Impl, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨b2Impl, S2Impl, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := mvPolynomialInProof A h
    have prodEqMul := k1Impl _ (X.hc A h)
    have maxLeMaxRightMap := hm (2 * I) A h
    rw [e1] at m1 maxLeMaxRightMap
    rw [e2] at prodEqMul
    have modelInProof : cjImpl _ ∈ grpOver (X.submoduleMatrix_9 J) := show cjImpl (cjImpl _) ∈ X.submoduleMatrix_9 J by rw [zIdentity_13]; exact prodEqMul
    have sizeInProof := sub_mem (X.hc _ prodEqMul.1) maxLeMaxRightMap
    have modelInProof_3 := submoduleMatrixIff_8.2 ⟨sizeInProof, cjImpl b2Impl - b1Impl, cjImpl S2Impl - S1, by
      rw [X.conj, ← map_sub, starRingEndIdentity_12, subIffAdd, starRingEndIdentity_12, P.depIdentity_8, P.depIdentity_8, e3Impl]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := grpOver (X.submoduleMatrix_9 J)) (Submodule.add_mem_sup m1 modelInProof_3))
      (Submodule.mem_sup_right modelInProof)
    unfold submoduleMatrix_10
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := submoduleMatrixIff_8.1 h
    have kkImpl : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.submoduleMatrix_5 J ⊓ X.submoduleMatrix := by
      intro b S a
      obtain ⟨S', e⟩ := isUnitEqMul b S
      have m1 := hm (2 * I) _ a
      have prodEqMul := mvPolynomialInProof _ a
      rw [e] at m1 prodEqMul
      exact ⟨S', m1, prodEqMul, add_mem (submoduleMatrixIff_8.2 ⟨a, _, _, rfl⟩) (submoduleMatrixIff_8.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, prodEqMul⟩ := kkImpl b S a
    have maxLeMaxRightMap := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, matrixEqZero_59] at e0
    obtain ⟨S2Impl, modelInProof, sizeInProof⟩ := kkImpl _ _ (e0 ▸ maxLeMaxRightMap)
    have e1 : j * cjImpl (-(2⁻¹ * I) • (j * b - I • b)) - I • cjImpl (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [starRingEndIdentity_12, subIffAdd, mulIdentity_51, P.re, starRingEndIdentity_12, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.jjImpl]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • cjImpl b)
    rw [e1, smul_zero] at modelInProof sizeInProof
    rw [← e0] at sizeInProof
    have modelInProof_3 : cjImpl _ ∈ grpOver (X.submoduleMatrix_5 J ⊓ X.submoduleMatrix) := show cjImpl (cjImpl _) ∈ X.submoduleMatrix_5 J ⊓ X.submoduleMatrix by rw [zIdentity_13]; exact sizeInProof
    have lieInProof_5 : cjImpl (X.el (0, 0, 0, S2Impl)) ∈ X.submoduleMatrix_16 :=
      submoduleMatrixIff_5.2 ⟨X.hc _ modelInProof, cjImpl S2Impl, by rw [X.conj, map_zero, matrixEqZero_59, matrixEqZero_59]⟩
    have := sub_mem (Submodule.mem_sup_left (T := grpOver (X.submoduleMatrix_5 J ⊓ X.submoduleMatrix)) (Submodule.add_mem_sup prodEqMul lieInProof_5))
      (Submodule.mem_sup_right modelInProof_3)
    rw [addIdentity_509, zIdentity_13] at this
    unfold submoduleMatrix_4
    convert this using 1
    abel

theorem SubfieldIntermediateFieldCondition.split (P : X.SubfieldIntermediateFieldCondition J j x y) (hf : X.h ≤ X.submoduleMatrix_10 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z b1Impl S1 b2Impl S2Impl, X.el (0, z, b1Impl, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, b2Impl, S2Impl) ∈ X.submoduleMatrix_5 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨mvPolynomialInProof, z, b1Impl, S1, rfl, k1Impl, -⟩ := P.valuationEqOne_3 hq
  have e1 : p = X.el (c, a - z, b - b1Impl, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨k2Impl, b2Impl, S2Impl, k3⟩ := P.mulEqSubring (e1 ▸ hp)
  exact ⟨z, b1Impl, S1, b2Impl, S2Impl, mvPolynomialInProof, k1Impl, k2Impl, k3⟩

theorem SubfieldIntermediateFieldCondition.norm (P : X.SubfieldIntermediateFieldCondition J j x y) (hf : X.h ≤ X.submoduleMatrix_10 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, b1Impl, S1, b2Impl, S2Impl, mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := P.split hf h
  obtain ⟨z', b3Impl, NumberFieldIndepConditionCondition, -, -, analyticAtInProof, l1, l2Impl, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ k3.1)
  have hValueNeZero_32 := X.hc _ analyticAtInProof
  have hLogNonnegIdentity := congrArg cjImpl l1
  have hOutIdentity := congrArg cjImpl l2Impl
  rw [X.conj, map_zero] at hValueNeZero_32
  simp only [subIffAdd, starRingEndIdentity_12, P.depIdentity_8, zIdentity_13, matrixEqZero_59, map_neg, map_mul, conj_I, map_ofNat] at hLogNonnegIdentity hOutIdentity
  simp only [map_sub, hLogNonnegIdentity, k1Impl, map_smul] at k2Impl hOutIdentity
  have e : ad j a = (2 * I) • (cjImpl z' - z) := sub_eq_zero.1 (equivEqZero (t := 4 * I) (by simp)
    (by linear_combination (norm := module) hOutIdentity - k2Impl))
  refine ⟨(2 * I) • (cjImpl b3Impl - b1Impl), (2 * I) • (cjImpl NumberFieldIndepConditionCondition - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem hValueNeZero_32 mvPolynomialInProof) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem SubfieldIntermediateFieldCondition.zModIff (P : X.SubfieldIntermediateFieldCondition J j x y) (hf : X.h ≤ X.submoduleMatrix_10 J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, b2Impl, S2Impl, -, k1Impl, k2Impl, k3⟩ := P.split hf h
  have jjImpl : ad j j = 0 := sub_self _
  have z0 : z = 0 := aevalElim (by
    simp only [map_sub, jjImpl, map_zero] at k2Impl
    linear_combination (norm := module) -k2Impl) k1Impl
  rw [z0, sub_zero] at k3
  obtain ⟨f, rfl⟩ : ∃ f, b2Impl = x - f := ⟨x - b2Impl, by abel⟩
  have e : X.el (0, 0, f, y - S2Impl) = J - X.el (I, j, x - f, S2Impl) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.matrixEqZero_15 (b := f) (S := y - S2Impl) (by
    have idealInProof_4 : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, idealInProof_4, map_zero]
    linear_combination (norm := module) -(submoduleMatrixIffMul_2.1 k3).2)
  have x1 := congrArg cjImpl P.ev
  have f3Impl := congrArg cjImpl f1
  simp only [mulIdentity_51, P.re, starRingEndIdentity_12, map_neg, conj_I] at x1 f3Impl
  have u1 := X.hb _ k3.1 _ (X.hb _ k3.1 _ (X.hc _ k3.1))
  rw [X.conj, P.re, X.colIdentity _ _ _ _ _ _ _ _ P.sp P.sp, jjImpl, X.colIdentity _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨NumberFieldIndepConditionCondition, primrecGtUnpair⟩ : ∃ NumberFieldIndepConditionCondition, X.el (0, 0, (4 : ℂ) • cjImpl f, NumberFieldIndepConditionCondition) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [subIffAdd, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, f3Impl, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • cjImpl f⟩
  obtain ⟨mvPolynomialInProof_18, wittVector⟩ : ∃ mvPolynomialInProof_18, X.el (0, 0, f, mvPolynomialInProof_18) ∈ X.h := ⟨(4 : ℂ)⁻¹ • cjImpl NumberFieldIndepConditionCondition, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ primrecGtUnpair) using 1
    rw [X.conj, ← map_smul]
    simp [starRingEndIdentity_12, zIdentity_13, matrixEqZero_59, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ k3.1 _ wittVector)
  rw [X.colIdentity _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem k3.1 wittVector) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = S2Impl + mvPolynomialInProof_18 + -(2⁻¹ * I) • (X.bkImpl (x - f) f + (2 * (0 : ℂ)) • S2Impl - (2 * I) • mvPolynomialInProof_18)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - S2Impl - mvPolynomialInProof_18)

theorem SubfieldIntermediateFieldCondition.aevalIdentity_5 (P : X.SubfieldIntermediateFieldCondition J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.SubfieldIntermediateFieldCondition J' j' x' y') (hJImpl : J' ∈ X.h) :
    finrank ℂ (X.submoduleMatrix_5 J) + finrank ℂ (X.submoduleMatrix_9 J) ≤ finrank ℂ (X.submoduleMatrix_5 J') + finrank ℂ (X.submoduleMatrix_9 J') ∧
    (finrank ℂ (X.submoduleMatrix_5 J') + finrank ℂ (X.submoduleMatrix_9 J') ≤ finrank ℂ (X.submoduleMatrix_5 J) + finrank ℂ (X.submoduleMatrix_9 J) → X.h ≤ X.submoduleMatrix_10 J) := by
  have a1 := Submodule.finrank_mono P.submoduleMatrixEqFinrank_2.1
  have a2 := Submodule.finrank_mono P.submoduleMatrixEqFinrank.1
  have b1Impl := Submodule.finrank_mono (P'.submoduleMembership_2 hJImpl).1
  have b2Impl := Submodule.finrank_mono (P'.submoduleMembership_2 hJImpl).2
  have c1 := P.submoduleMatrixEqFinrank_2.2
  have c2 := P.submoduleMatrixEqFinrank.2
  have d1 := P'.submoduleMatrixEqFinrank_2.2
  have d2 := P'.submoduleMatrixEqFinrank.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.submoduleMatrixEqFinrank_2.1 (by omega)).ge⟩

end RealDepData
end OptimalSubvarieties.subringConditionYPairCondition
