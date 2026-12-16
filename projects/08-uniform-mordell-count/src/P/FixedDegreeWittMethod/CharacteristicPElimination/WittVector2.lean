module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open MvPolynomial WittVectorDegrees

namespace MonotoneConditionCondition_5

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pderivEqZero {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem powMemSpace (Φ : TotalDegreeTopCondition K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem spaceMembership_3 {σ : Type} [Fintype σ] (Φ : TotalDegreeTopCondition K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : evalIffAeval_2 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [evalIffAeval_2, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have hprodImpl : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using powMemSpace Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (hprodImpl Finset.univ))

theorem wittVectorIdentity_38 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (wittVector_22 p K z Q).coeff 0 = f (evalIffAeval_2 p K w Q) := by
  change WittVector.constantCoeff (wittVector_22 p K z Q) = f.toRingHom (evalIffAeval_2 p K w Q)
  rw [wittVector_22, eval₂_comp_left, evalIffAeval_2, eval₂_comp_left]
  congr 1
  · ext c
    simp [coeffEqSupport, WittVector.map_coeff]
  · funext i; simp [hz]

theorem wittVectorIdentity_91 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (wittVector_22 p K z Q) = wittVector_22 p K (fun i => WittVector.map φ (z i)) Q := by
  rw [wittVector_22, eval₂_comp_left, wittVector_22]
  congr 1
  ext c n
  simp [coeffEqSupport, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def wittVector_47 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def wittVector_72 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def wittVector_67 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : mvPolynomialWittVector_2 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : TotalDegreeTopCondition K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def wittVector_60 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → mvPolynomialWittVector_2 R s m) :
    Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m) :=
  fun o => o.elim (wittVector_47 p (C y) (wittVector_72 n v)) fun i => wittVector_47 p (C (ξ i)) (wittVector_72 n (wittVector_67 m R i))

def sumPolynomialInProof_2 (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (o : Option (Fin s)) : R :=
  evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def sumPolynomialWittVector (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (n : ℕ) (v : ℕ → mvPolynomialWittVector_2 R s m) : mvPolynomialWittVector_2 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (sumPolynomialInProof_2 p E (some i) ^ p ^ (n + 1)) * wittVector_67 m R i n +
    (wittVector_22 p K (wittVector_60 p m y ξ n v) E.P).coeff (n + 1))

def wittVector_90 (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) : ℕ → ℕ → mvPolynomialWittVector_2 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then sumPolynomialWittVector p m E n (wittVector_90 E n) else wittVector_90 E n k

def wittVector_69 (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (k : ℕ) : mvPolynomialWittVector_2 R s m := wittVector_90 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem wittVectorIdentity_59 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (wittVector_47 p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem wittVectorIdentity_55 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittVector_47 p x₀ v).coeff (k + 1) = v k := rfl

theorem wittVectorIdentity_137 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : wittVector_72 n (wittVector_72 n v) = wittVector_72 n v := by
  funext k; simp only [wittVector_72]; split_ifs <;> rfl

theorem wittVectorEq (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (n : ℕ) (v : ℕ → mvPolynomialWittVector_2 R s m) :
    sumPolynomialWittVector p m E n (wittVector_72 n v) = sumPolynomialWittVector p m E n v := by
  have e : wittVector_60 p m y ξ n (wittVector_72 n v) = wittVector_60 p m y ξ n v := by
    funext o; simp only [wittVector_60, wittVectorIdentity_137]
  simp only [sumPolynomialWittVector, e]

theorem succEq (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (n : ℕ) : wittVector_90 p m E n = wittVector_72 n (wittVector_69 p m E) := by
  induction n with
  | zero => funext k; simp [wittVector_90, wittVector_72]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [wittVector_90, wittVector_72, wittVector_69]
    · have e : wittVector_90 p m E (n + 1) k = wittVector_90 p m E n k := by simp [wittVector_90, hk]
      rw [e, ih]; simp only [wittVector_72]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem succEqEq (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) (n : ℕ) : wittVector_69 p m E n = sumPolynomialWittVector p m E n (wittVector_69 p m E) := by
  have e : wittVector_69 p m E n = sumPolynomialWittVector p m E n (wittVector_90 p m E n) := by simp [wittVector_69, wittVector_90]
  rw [e, succEq, wittVectorEq]

theorem coeffEqEval_4 [CharP K p] (hTop : CharPWittVectorCondition p) (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (wittVector_22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (wittVector_69 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : mvPolynomialWittVector_2 R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have hPolynomialEqEval : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hOneIdentity_17 : ∀ c, φ (algebraMap K (mvPolynomialWittVector_2 R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, hPolynomialEqEval]; exact f.commutes c
  have hMvPolynomialEqMkQ : ∀ i n, n < m → φ (wittVector_67 m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [wittVector_67, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have htrImpl : ∀ o, subsemiringDep.algebraicIndependentEqZero k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (wittVector_60 p m y ξ k (wittVector_69 p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [subsemiringDep.algebraicIndependentEqZero, WittVector.map_coeff, wittVector_60, wittVectorIdentity_59, hY, hPolynomialEqEval]
      · simp only [subsemiringDep.algebraicIndependentEqZero, WittVector.coeff_mk, WittVector.map_coeff, wittVector_60, Option.elim, wittVectorIdentity_55, wittVector_72]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [subsemiringDep.algebraicIndependentEqZero, WittVector.map_coeff, wittVector_60, wittVectorIdentity_59, hx, hPolynomialEqEval]
      · simp only [subsemiringDep.algebraicIndependentEqZero, WittVector.coeff_mk, WittVector.map_coeff, wittVector_60, Option.elim, wittVectorIdentity_55, wittVector_72]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, hMvPolynomialEqMkQ i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (coeffEqSupport p K A) (fun o => o.elim Y x) E.P k
    change (wittVector_22 p K _ E.P).coeff (k + 1) = ∑ o, (wittVector_22 p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (wittVector_22 p K (fun o => subsemiringDep.algebraicIndependentEqZero k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext htrImpl, ← wittVectorIdentity_91 φ hOneIdentity_17, WittVector.map_coeff, Fintype.sum_option] at hT
    have hlev : ∀ o, (wittVector_22 p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (sumPolynomialInProof_2 p E o) :=
      fun o => wittVectorIdentity_38 f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [hlev, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (sumPolynomialInProof_2 p E none) = 1 := by rw [← map_mul, sumPolynomialInProof_2, E.hu, map_one]
    change Y.coeff (k + 1) = φ (wittVector_69 p m E k)
    rw [succEqEq, sumPolynomialWittVector, map_mul, map_neg, hPolynomialEqEval, map_add, map_sum]
    simp only [map_mul, hPolynomialEqEval, map_pow, hMvPolynomialEqMkQ _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (sumPolynomialInProof_2 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : MulCompatibleAddSubgroups S}

omit [Fact p.Prime] in
theorem coeffCondition_65 (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : CoeffCondition_6 p Φ α γ m a) : CoeffCondition_6 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem wittVectorEqW (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittVector_47 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [wittVectorIdentity_59]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), wittVectorIdentity_55, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem coeffCondition_99 (hW : CharPMonotoneCondition p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : CoeffCondition_6 p Φ α γ m a) (hb : CoeffCondition_6 p Φ α δ m b) : CoeffCondition_6 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem coeffConditionMembership_6 (hW : CharPMonotoneCondition p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, CoeffCondition_6 p Φ α γ m (a i)) : CoeffCondition_6 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem coeffMembership_14 (hW : CharPMonotoneCondition p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, CoeffCondition_6 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem coeffConditionEval (hW : CharPMonotoneCondition p) (hT : MvPolynomialMonotoneCondition) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, CoeffCondition_6 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, CoeffCondition_6 p Φ α κ m (a i)) (hh : ∀ i, CoeffCondition_6 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    CoeffCondition_6 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      CoeffCondition_6 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, hMatrixBound_2, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P hMatrixBound_2 (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section EtaleCoordinatesGenusCondition
variable {m g : ℕ} {Φ : TotalDegreeTopCondition K R s H} {y : R} {ξ : Fin s → R}

theorem wittVectorMemPow_2 [CharP (mvPolynomialWittVector_2 R s m) p] (hW : CharPMonotoneCondition p) (wittVector_119 : MvPolynomialMonotoneCondition)
    (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : MulCompatibleAddSubgroups (mvPolynomialWittVector_2 R s m)} (hΨ : Monotone Ψ.F)
    (naturalInProof_62 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (finiteIndexInProof_28 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, wittVector_69 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittVector_22 p K (wittVector_60 p m y ξ j (wittVector_69 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := wittVector_60 p m y ξ j (wittVector_69 p m E) with ratFunc_83
  set a : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with hAEqAdd_2
  set h : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m) := fun o => wittVector_47 p 0 (fun k => (z o).coeff (k + 1))
    with isLocalInProof
  have hz : z = a + h := funext fun o => (wittVectorEqW (z o)).symm
  have hz0Impl : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with matrixInProof_982
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, CoeffCondition_6 p Ψ α' 0 m (coeffEqSupport p K (mvPolynomialWittVector_2 R s m) x) := by
    intro α' x k _
    rw [coeffEqSupport, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (naturalInProof_62 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, CoeffCondition_6 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [hAEqAdd_2, WittVector.teichmuller_coeff_zero, hz0Impl]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using naturalInProof_62 1 _ this
    · rw [hAEqAdd_2, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, CoeffCondition_6 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [isLocalInProof, wittVectorIdentity_55]
    rcases o with _ | i
    · change wittVector_72 j (wittVector_69 p m E) k ∈ _
      simp only [wittVector_72]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change wittVector_72 j (wittVector_67 m R i) k ∈ _
      simp only [wittVector_72]
      split_ifs with hkj
      · have hX := finiteIndexInProof_28 (i, ⟨k, by omega⟩)
        rw [show wittVector_67 m R i k = X (i, ⟨k, by omega⟩) by simp [wittVector_67, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ arithmeticSubmoduleMatrix_9 g E.i₀ i := by
          unfold arithmeticSubmoduleMatrix_9; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have algOfSize_108 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [isLocalInProof, wittVectorIdentity_55]
    rcases o with _ | i
    · change wittVector_72 j (wittVector_69 p m E) j = 0; simp [wittVector_72]
    · change wittVector_72 j (wittVector_67 m R i) j = 0; simp [wittVector_72]
  have boundedDegree_141 : E.P.totalDegree ≤ g := E.deg.le
  have hdegImpl : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (pderivEqZero o E.P).trans boundedDegree_141
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      AnalyticAtCondition Ψ (g : ℤ) m (wittVector_22 p K a Q) := by
    intro Q hQ k hk
    have := (coeffConditionEval hW wittVector_119 hΨ (α := 0) (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [wittVector_22] using this
  have hball := (hW (mvPolynomialWittVector_2 R s m) Ψ α m hΨ).2.1
  have hWittVectorIdentity_15 : (wittVector_22 p K a E.P).coeff 0 = 0 := by
    rw [wittVectorIdentity_38 (IsScalarTower.toAlgHom K R (mvPolynomialWittVector_2 R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [hAEqAdd_2, hz0Impl, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : CoeffCondition_6 p Ψ α ((g : ℤ) - α) m (wittVector_22 p K a E.P) := (hball _ _ (hI _ boundedDegree_141)).2 hWittVectorIdentity_15
  set b : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m) := fun o => wittVector_22 p K a (pderiv o E.P) with hBEqMatrix
  set tb : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with wittVector_135
  set vb : Option (Fin s) → WittVector p (mvPolynomialWittVector_2 R s m) := fun o => wittVector_47 p 0 (fun k => (b o).coeff (k + 1))
    with wittVector_136
  have htbImpl : ∀ o, CoeffCondition_6 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [wittVector_135] using hI _ (hdegImpl o) 0 (Nat.zero_le _)
    · rw [wittVector_135, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, CoeffCondition_6 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [wittVector_136, wittVectorIdentity_55]; exact hI _ (hdegImpl o) (k + 1) hk
  have hR := (coeffConditionEval hW wittVector_119 hΨ (α := α) (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P boundedDegree_141).2
  have hsplit : wittVector_22 p K z E.P = wittVector_22 p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) (a + h) E.P - eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) a E.P -
        ∑ o, eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (wittVectorEqW (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [wittVector_22]
    abel
  rw [hsplit]
  have coefficientNormInProof : CoeffCondition_6 p Ψ α (g : ℤ) m (wittVector_22 p K a E.P) := coeffCondition_65 hΨ (by linarith) hPa
  have hT2Impl : CoeffCondition_6 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    coeffConditionMembership_6 hW hΨ _ fun o _ => coeffCondition_99 hW hΨ (htbImpl o) (hh o)
  have coefficientNormMvPolynomial : CoeffCondition_6 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    coeffConditionMembership_6 hW hΨ _ fun o _ => coeffCondition_99 hW hΨ (hvb o) (hh o)
  have c1 : (wittVector_22 p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeffMembership_14 hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => coeffCondition_99 hW hΨ (htbImpl o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [wittVector_135, wittVectorEqCoeff, algOfSize_108, mul_zero]; exact zero_mem _
  have c3Impl : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    coeffMembership_14 hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => coeffCondition_99 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (coeffCondition_99 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have ofNatCond := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have hcoordEach_2 := coeffCondition_65 hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := coeffMembership_14 hW hΨ (Finset.univ : Finset (Fin 4)) ![wittVector_22 p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) (a + h) E.P - eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) a E.P -
        ∑ o, eval₂ (coeffEqSupport p K (mvPolynomialWittVector_2 R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact coefficientNormInProof
        · exact coeffCondition_65 hΨ (by push_cast; linarith) hT2Impl
        · exact coeffCondition_65 hΨ (by push_cast; linarith) coefficientNormMvPolynomial
        · exact hcoordEach_2)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact c3Impl
        · exact ofNatCond)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem powMembership_33 [CharP (mvPolynomialWittVector_2 R s m) p] (hW : CharPMonotoneCondition p) (wittVector_119 : MvPolynomialMonotoneCondition)
    (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : MulCompatibleAddSubgroups (mvPolynomialWittVector_2 R s m)} (hΨ : Monotone Ψ.F)
    (naturalInProof_62 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (finiteIndexInProof_28 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := wittVectorMemPow_2 hW wittVector_119 E hα hΨ naturalInProof_62 finiteIndexInProof_28 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have hslImpl : ∀ o, sumPolynomialInProof_2 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := pderivEqZero o E.P; have := E.deg; omega) (spaceMembership_3 Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (hslImpl (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have boundedDegree_139 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [MvPolynomialWittVectorDegJacData.M']; linear_combination (-E.u') * this
  have hMulEqOne_2 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [MvPolynomialWittVectorDegJacData.M, MvPolynomialWittVectorDegJacData.M']
    linear_combination (E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with rangePolynomial_2
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (sumPolynomialInProof_2 p E (some i) ^ q) * wittVector_67 m R i j
  set T := (wittVector_22 p K (wittVector_60 p m y ξ j (wittVector_69 p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * wittVector_69 p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [succEqEq, sumPolynomialWittVector, ← boundedDegree_139, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := finiteIndexInProof_28 (i, ⟨j, hj⟩)
    rw [show wittVector_67 m R i j = X (i, ⟨j, hj⟩) by simp [wittVector_67, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * sumPolynomialInProof_2 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [sumPolynomialInProof_2]; linear_combination -this
      rw [h1]
      have hC := naturalInProof_62 _ _ (powMemSpace Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [arithmeticSubmoduleMatrix_9]
    · have hC := naturalInProof_62 _ _ (powMemSpace Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (hslImpl (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [arithmeticSubmoduleMatrix_9, ite_eq_right hi, rangePolynomial_2]; push_cast; ring
  have hTuImpl : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := naturalInProof_62 _ _ (powMemSpace Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [rangePolynomial_2]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS hTuImpl
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : wittVector_69 p m E j = C (E.M ^ q) * (C (E.M' ^ q) * wittVector_69 p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMulEqOne_2, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (naturalInProof_62 _ _ (powMemSpace Φ hM q)) h1)
  rw [rangePolynomial_2]; push_cast; ring

end EtaleCoordinatesGenusCondition

end MonotoneConditionCondition_5

open MonotoneConditionCondition_5 in
theorem isLtLtSuccSelf (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : MonotoneConditionCondition_5 p K := by
  intro hW wittVector_119 hTop wittVector_138 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => wittVector_69 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeffEqEval_4 hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, monotoneInProof_93, hΨ, naturalInProof_62, finiteIndexInProof_28⟩ := wittVector_138 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (mvPolynomialWittVector_2 R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (mvPolynomialWittVector_2 R s m) p := charP_of_injective_algebraMap (algebraMap K (mvPolynomialWittVector_2 R s m)).injective p
  exact (hΨ _ _).1 (powMembership_33 hW wittVector_119 E hα monotoneInProof_93 naturalInProof_62 finiteIndexInProof_28 hg j j.isLt).1

end Arithmetic.WittVectorMethod.CharPAuxiliary
