import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def submoduleCompletion (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem monotoneSub {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ submoduleCompletion A g N) :
    p ∈ submoduleCompletion A g N' := by
  rw [submoduleCompletion, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem mulMemSubmoduleCompletion {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ submoduleCompletion A g N) (hq : q ∈ submoduleCompletion A g N') :
    p * q ∈ submoduleCompletion A g (N + N') := by
  classical
  rw [submoduleCompletion, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem mvPolynomialMemSubmoduleCompletion (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ submoduleCompletion A g 0 := by
  classical
  rw [submoduleCompletion, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem mvPolynomialMemSubmoduleCompletion_2 {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ submoduleCompletion A g (g x) := by
  classical
  rw [submoduleCompletion, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem powMemSubmoduleCompletion {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ submoduleCompletion A g N) (n : ℕ) :
    p ^ n ∈ submoduleCompletion A g (n * N) := by
  induction n with
  | zero => simpa using mvPolynomialMemSubmoduleCompletion (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mulMemSubmoduleCompletion ih hp

theorem submoduleCompletionGtProd {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ submoduleCompletion A g (a i)) : (∏ i ∈ t, f i) ∈ submoduleCompletion A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mvPolynomialMemSubmoduleCompletion (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemSubmoduleCompletion (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submoduleCompletionMembership {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ submoduleCompletion B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ submoduleCompletion A g N) :
    φ p ∈ submoduleCompletion B g' N' := by
  rw [submoduleCompletion, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem pderivMemSubmoduleCompletion {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ submoduleCompletion A g N) :
    pderiv x p ∈ submoduleCompletion A g N := by
  classical
  refine submoduleCompletionMembership (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, submoduleCompletion, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem polynomialMemSubmoduleCompletion {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ submoduleCompletion A g 0) :
    Polynomial.aeval q P ∈ submoduleCompletion A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact monotoneSub (Nat.zero_le _) (by simpa using powMemSubmoduleCompletion hq i)

theorem finsuppIdentity_27 {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ submoduleCompletion A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [submoduleCompletion, mem_restrictSupport_iff]
  rfl

end Graded

def inlInProof_56 (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ castAddNatAdd J}

def elimInProof_157 : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem castAddMembership {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ castAddNatAdd J :=
  ⟨i, hi, Or.inl rfl⟩

theorem natAddMembership {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ castAddNatAdd J :=
  ⟨i, hi, Or.inr rfl⟩

theorem submoduleCompletionMembership_10 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : mvPolynomialInl i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 1 :=
  mvPolynomialMemSubmoduleCompletion_2 (g := elimInProof_157) (fun k hk => by cases hk; exact castAddMembership hi)

theorem submoduleCompletionMembership_7 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : mvPolynomialInl_2 i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 1 :=
  mvPolynomialMemSubmoduleCompletion_2 (g := elimInProof_157) (fun k hk => by cases hk; exact natAddMembership hi)

theorem submoduleCompletionMembership_6 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : mvPolynomialInr i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N :=
  monotoneSub (Nat.zero_le _) (mvPolynomialMemSubmoduleCompletion_2 (g := elimInProof_157) (fun k hk => by cases hk))

theorem submoduleCompletionMembership_8 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : rangeInclusionDep i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N :=
  monotoneSub (Nat.zero_le _) (mvPolynomialMemSubmoduleCompletion_2 (g := elimInProof_157) (fun k hk => by cases hk))

theorem submoduleCompletionMembership_4 (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    mvPolynomialArrIdentity l i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 3 := by
  have h1 : mvPolynomialInl_2 i - rangeInclusionDep i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 1 := Submodule.sub_mem _ (submoduleCompletionMembership_7 hi) (submoduleCompletionMembership_8 i)
  have h2 : mvPolynomialInl i - mvPolynomialInr i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 1 := Submodule.sub_mem _ (submoduleCompletionMembership_10 hi) (submoduleCompletionMembership_6 i)
  have h3 : MvPolynomial.C (arrIdentity l) + mvPolynomialInl i + mvPolynomialInr i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (monotoneSub (Nat.zero_le _) (mvPolynomialMemSubmoduleCompletion _)) (submoduleCompletionMembership_10 hi))
      (submoduleCompletionMembership_6 i)
  have := mulMemSubmoduleCompletion h3 (powMemSubmoduleCompletion h2 2)
  exact Submodule.sub_mem _ (monotoneSub (by norm_num) (powMemSubmoduleCompletion h1 2)) this

theorem submoduleCompletionMembership_3 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : PowBoundAddBoundLamSqLeData l J D F ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (mvPolynomialInl i - mvPolynomialInr i) ^ (2 * D - 2 * m i) * mvPolynomialArrIdentity l i ^ m i else mvPolynomialInr i ^ m i) ∈
        submoduleCompletion (inlInProof_56 J) elimInProof_157 (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : mvPolynomialInl i - mvPolynomialInr i ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 1 := Submodule.sub_mem _ (submoduleCompletionMembership_10 hi) (submoduleCompletionMembership_6 i)
      refine monotoneSub ?_ (mulMemSubmoduleCompletion (powMemSubmoduleCompletion h2 _) (powMemSubmoduleCompletion (submoduleCompletionMembership_4 l hi) _))
      omega
    · exact monotoneSub (Nat.zero_le _) (by simpa using powMemSubmoduleCompletion (submoduleCompletionMembership_6 (J := J) (N := 0) i) (m i))
  have := submoduleCompletionGtProd Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using mulMemSubmoduleCompletion (mvPolynomialMemSubmoduleCompletion (A := inlInProof_56 J) (g := elimInProof_157) (F.coeff m)) this

theorem submoduleCompletionMembership_5 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : MvPolynomialCarrier_6}
    (hq : q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N) : derivationInProof_38 Λ i q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N := by
  simp only [derivationInProof_38, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := mulMemSubmoduleCompletion (submoduleCompletionMembership_8 (J := J) (N := 0) i) (pderivMemSubmoduleCompletion (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := mulMemSubmoduleCompletion (polynomialMemSubmoduleCompletion (N := 0) (Polynomial.derivative (Λ.traceEqZero i)) (submoduleCompletionMembership_6 (J := J) (N := 0) i))
      (pderivMemSubmoduleCompletion (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem submoduleCompletionMembership_9 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : MvPolynomialCarrier_6}
    (hq : q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N) : derivationInProof_36 Λ v q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • derivationInProof_38 Λ i) q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (submoduleCompletionMembership_5 Λ j hq)) ih
  exact key Finset.univ

theorem submoduleCompletionMembership_2 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : MvPolynomialCarrier_6}
    (hq : q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N) : derivationInProof_34 Λ κ q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : MvPolynomialCarrier_6), r ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N →
      (⇑(derivationInProof_36 Λ v))^[k] r ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact submoduleCompletionMembership_9 Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem specIdentity_27 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem specIdentity_43 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem specMemSubmoduleCompletion {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : MvPolynomialCarrier_6}
    (hq : q ∈ submoduleCompletion (inlInProof_56 J) elimInProof_157 N) : spec a q ∈ submoduleCompletion (castAddNatAdd J) (fun _ => 1) N := by
  classical
  refine submoduleCompletionMembership (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ submoduleCompletion (castAddNatAdd J) (fun _ => 1) (s x * elimInProof_157 x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [specIdentity_27]
      by_cases hk : k ∈ castAddNatAdd J
      · have := powMemSubmoduleCompletion (mvPolynomialMemSubmoduleCompletion_2 (A := castAddNatAdd J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [elimInProof_157, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using mvPolynomialMemSubmoduleCompletion (A := castAddNatAdd J) (g := fun _ => 1) (1 : ℂ)
    · rw [specIdentity_43]
      have := powMemSubmoduleCompletion (mvPolynomialMemSubmoduleCompletion (A := castAddNatAdd J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [elimInProof_157, Sum.elim_inr, mul_zero] using this
  have := submoduleCompletionGtProd s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * elimInProof_157 x = Finsupp.weight elimInProof_157 s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := mulMemSubmoduleCompletion (mvPolynomialMemSubmoduleCompletion (A := castAddNatAdd J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact monotoneSub hw h2

theorem mvPolynomialLeN_3 {J : Finset (Fin 4)} {N : ℕ} {b : addSubmonoidInProof} (hb : b ∈ submoduleCompletion (castAddNatAdd J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (castAddNatAdd J) ∧ b.totalDegree ≤ N := by
  rw [finsuppIdentity_27] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, factorialInProof_2⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp factorialInProof_2) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

theorem memRestrictSupportIff : Z.MvPolynomialIdealCondition_10 := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact mvPolynomialLeN_3 (specMemSubmoduleCompletion _ (submoduleCompletionMembership_2 Λ κ (submoduleCompletionMembership_3 l J D F hF)))

end IsogenyEstimates.TranscendenceMethod

