import P.AbcPolynomialMethod.WittTaylorShifts.FinsuppWeightCondition
import P.AbcPolynomialMethod.WittTaylorShifts.EvalIdentity

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial WittVectorDegrees

theorem pderivEqZero {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem wittVectorIdentity_38 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (SharpInequalityReduction.wittVector_65 p K z Q).coeff 0 = f (SharpInequalityReduction.evalAlgebraMapInProof p K w Q) := by
  change WittVector.constantCoeff (SharpInequalityReduction.wittVector_65 p K z Q) = f.toRingHom
      (SharpInequalityReduction.evalAlgebraMapInProof p K w Q)
  rw [SharpInequalityReduction.wittVector_65, eval₂_comp_left, SharpInequalityReduction.evalAlgebraMapInProof, eval₂_comp_left]
  congr 1
  · ext c
    simp [coeffEqSupport, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem wittVectorIdentity_91 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (SharpInequalityReduction.wittVector_65 p K z Q) = SharpInequalityReduction.wittVector_65 p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [SharpInequalityReduction.wittVector_65, eval₂_comp_left, SharpInequalityReduction.wittVector_65]
  congr 1
  ext c n
  simp [coeffEqSupport, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def wittVector_47 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def wittVector_72 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def wittVector_67 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : SharpInequalityReduction.mvPolynomialInProof_51 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def wittVector_60 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → SharpInequalityReduction.mvPolynomialInProof_51 R s m) :
    Option (Fin s) → WittVector p (SharpInequalityReduction.mvPolynomialInProof_51 R s m) :=
  fun o => o.elim (wittVector_47 p (C y) (wittVector_72 n v)) fun i =>
    wittVector_47 p (C (ξ i)) (wittVector_72 n (wittVector_67 m R i))

def sumPolynomialInProof_2 (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  SharpInequalityReduction.evalAlgebraMapInProof p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def sumPolynomialWittVector (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (n : ℕ) (v : ℕ → SharpInequalityReduction.mvPolynomialInProof_51 R s m) :
    SharpInequalityReduction.mvPolynomialInProof_51 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (sumPolynomialInProof_2 p E (some i) ^ p ^ (n + 1)) * wittVector_67 m R i n +
    (SharpInequalityReduction.wittVector_65 p K (wittVector_60 p m y ξ n v) E.P).coeff (n + 1))

def wittVector_90 (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) : ℕ → ℕ → SharpInequalityReduction.mvPolynomialInProof_51 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then sumPolynomialWittVector p m E n (wittVector_90 E n) else wittVector_90 E n k

def wittVector_69 (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (k : ℕ) : SharpInequalityReduction.mvPolynomialInProof_51 R s m :=
  wittVector_90 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem wittVectorIdentity_59 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (wittVector_47 p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem wittVectorIdentity_55 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittVector_47 p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem wittVectorIdentity_137 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    wittVector_72 n (wittVector_72 n v) = wittVector_72 n v := by
  funext k
  simp only [wittVector_72]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem wittVectorEq (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (n : ℕ)
    (v : ℕ → SharpInequalityReduction.mvPolynomialInProof_51 R s m) :
    sumPolynomialWittVector p m E n (wittVector_72 n v) = sumPolynomialWittVector p m E n v := by
  have e : wittVector_60 p m y ξ n (wittVector_72 n v) = wittVector_60 p m y ξ n v := by
    funext o
    simp only [wittVector_60, wittVectorIdentity_137]
  simp only [sumPolynomialWittVector, e]

omit [CharP K p] in
private theorem succEq (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (n : ℕ) :
    wittVector_90 p m E n = wittVector_72 n (wittVector_69 p m E) := by
  induction n with
  | zero => funext k; simp [wittVector_90, wittVector_72]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [wittVector_90, ih, wittVector_72, h, h.ne, h.trans n.lt_succ_self]
    · simp [wittVector_90, wittVector_72, wittVector_69]
    · simp [wittVector_90, ih, wittVector_72, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem succEqEq (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) (n : ℕ) :
    wittVector_69 p m E n = sumPolynomialWittVector p m E n (wittVector_69 p m E) := by
  rw [← wittVectorEq, ← succEq]
  simp [wittVector_69, wittVector_90]

theorem coeffEqEval_4 (E : SharpInequalityReduction.IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (SharpInequalityReduction.wittVector_65 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (wittVector_69 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : SharpInequalityReduction.mvPolynomialInProof_51 R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have hPolynomialEqEval : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hOneIdentity_17 : ∀ c, φ (algebraMap K (SharpInequalityReduction.mvPolynomialInProof_51 R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, hPolynomialEqEval]
    exact f.commutes c
  have hMvPolynomialEqMkQ : ∀ i n, n < m → φ (wittVector_67 m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [wittVector_67, h, φ]
  have equationInProof : ∀ o, (SharpInequalityReduction.wittVector_65 p K z (pderiv o E.P)).coeff 0 = f (sumPolynomialInProof_2 p E o) :=
    fun o => wittVectorIdentity_38 f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have htrImpl : ∀ o, subsemiringDep.algebraicIndependentEqZero k (z o) = WittVector.map φ (wittVector_60 p m y ξ k (wittVector_69 p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, subsemiringDep.algebraicIndependentEqZero, WittVector.map_coeff, wittVector_60, wittVectorIdentity_59, hY, hPolynomialEqEval]
      · simp only [z, subsemiringDep.algebraicIndependentEqZero, WittVector.coeff_mk, WittVector.map_coeff, wittVector_60, Option.elim,
          wittVectorIdentity_55, wittVector_72]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, subsemiringDep.algebraicIndependentEqZero, WittVector.map_coeff, wittVector_60, wittVectorIdentity_59, hx, hPolynomialEqEval]
      · simp only [z, subsemiringDep.algebraicIndependentEqZero, WittVector.coeff_mk, WittVector.map_coeff, wittVector_60, Option.elim,
          wittVectorIdentity_55, wittVector_72]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, hMvPolynomialEqMkQ i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := ExplicitBounds.evalIdentity_139 p (coeffEqSupport p K A) z E.P k
    change (SharpInequalityReduction.wittVector_65 p K z E.P).coeff (k + 1) =
      ∑ o, (SharpInequalityReduction.wittVector_65 p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (SharpInequalityReduction.wittVector_65 p K (fun o => subsemiringDep.algebraicIndependentEqZero k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext htrImpl, ← wittVectorIdentity_91 φ hOneIdentity_17, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [equationInProof, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (sumPolynomialInProof_2 p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, sumPolynomialInProof_2, E.hElimEqOne, map_one, one_pow]
    change Y.coeff (k + 1) = φ (wittVector_69 p m E k)
    rw [succEqEq, sumPolynomialWittVector]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, hPolynomialEqEval, hMvPolynomialEqMkQ _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end ExplicitBounds.PrimeCharPCondition_6
