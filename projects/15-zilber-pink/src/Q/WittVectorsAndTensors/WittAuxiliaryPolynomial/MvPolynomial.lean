module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace InlRoleUniqGrindData
variable {σ k : Type*} [Field k]

def mvPolynomialInProof_625 (u : σ → ℤ) (e : ℤ) : MulCompatibleAddSubgroups (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    show ∀ a, ∀ c ∈ ((1 : (MvPolynomial σ k)[X]).coeff a).support, Finsupp.weight u c + e * a ≤ 0
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 hc]; simp
    · simp at hc
  mul := by
    intro _ _ G H hG hH
    rename_i x y
    show ∀ a, ∀ c ∈ ((G * H).coeff a).support, Finsupp.weight u c + e * a ≤ x + y
    intro a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨d, hd, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc)
    have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : Finsupp.weight u d + e * p.1 ≤ x := hG p.1 d hd
    have h2 : Finsupp.weight u f + e * p.2 ≤ y := hH p.2 f hf
    rw [map_add, ← h0]; push_cast; linarith

theorem mvPolynomialIffCoeff_4 {u : σ → ℤ} {e x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (mvPolynomialInProof_625 u e).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x := Iff.rfl
theorem monotoneMvPolynomial_5 (u : σ → ℤ) (e : ℤ) : Monotone (mvPolynomialInProof_625 (k := k) u e).F := by
  intro x y hxy G hG
  exact mvPolynomialIffCoeff_4.2 fun a c hc => (mvPolynomialIffCoeff_4.1 hG a c hc).trans hxy
theorem algebraMapMemMvPolynomial_3 (u : σ → ℤ) (e : ℤ) (c : k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (mvPolynomialInProof_625 u e).F 0 := by
  refine mvPolynomialIffCoeff_4.2 fun n d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · rw [MvPolynomial.algebraMap_eq] at hd
    rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 hd, h]
    simp
  · simp at hd
theorem subsetAdjoinAddMemMem (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℤ) (e x : ℤ)
    (P : MvPolynomial σ k) (hg : ∀ v ∈ P.vars, T (X v) ∈ (mvPolynomialInProof_625 u e).F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) : T P ∈ (mvPolynomialInProof_625 u e).F x := by
  rw [DFunLike.congr_fun (MvPolynomial.aeval_unique T) P]
  exact MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (monotoneMvPolynomial_5 u e) (algebraMapMemMvPolynomial_3 u e) u _ x P hg hP
theorem finsuppIdentity_16 {w : σ → ℕ} (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← finsuppIdentity_2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem coeffMemSupported_3 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℕ) (t : Set σ)
    (hu : ∀ v ∈ t, u v = 0) (htwImpl : ∀ Q : MvPolynomial σ k, Q ∈ supported k t ↔ PolynomialCondition u 0 Q)
    (hT : ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P : MvPolynomial σ k}
    (hP : P ∈ supported k t) (a : ℕ) : (T P).coeff a ∈ supported k t := by
  rw [htwImpl]
  intro c hc
  have := mvPolynomialIffCoeff_4.1 (subsetAdjoinAddMemMem T (fun v => (u v : ℤ)) 0 0 P (fun v hvImpl => mvPolynomialIffCoeff_4.2 fun b c hc => by
      have hvt : v ∈ t := mem_supported.1 hP (Finset.mem_coe.2 hvImpl)
      have := (htwImpl _).1 (hT v hvt b) c hc
      simp only [finsuppIdentity_2, hu v hvt]
      omega) fun b hb => by simpa [finsuppIdentity_2] using (htwImpl P).1 hP b hb) a c hc
  simp only [finsuppIdentity_2] at this
  omega
end InlRoleUniqGrindData

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem LocSubmoduleCondition_2.finsuppLeN (hT : LocSubmoduleCondition_2 w rk T) {P : MvPolynomial σ k} {N : ℕ} (h : PolynomialCondition w N P) (i : α)
    (a : ℕ) : ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c + a ≤ N := by
  intro c hc
  have := InlRoleUniqGrindData.mvPolynomialIffCoeff_4.1 (InlRoleUniqGrindData.subsetAdjoinAddMemMem (T i) (fun v => (w v : ℤ)) 1 N P
    (fun v _ => InlRoleUniqGrindData.mvPolynomialIffCoeff_4.2 fun b c hc => by
      have := hT.hom i v b c hc; simp only [finsuppIdentity_2]; omega)
    fun b hb => by simpa [finsuppIdentity_2] using h b hb) a c hc
  simp only [finsuppIdentity_2] at this
  omega
theorem LocSubmoduleCondition_2.coeffInProof_29 (hT : LocSubmoduleCondition_2 w rk T) {P : MvPolynomial σ k} {s : ℕ} (h : SupportFinsuppCondition w s P) (i : α)
    (a : ℕ) : SupportFinsuppCondition w (s - a) ((T i P).coeff a) := by
  intro c hc
  have := InlRoleUniqGrindData.mvPolynomialIffCoeff_4.1 (InlRoleUniqGrindData.subsetAdjoinAddMemMem (T i) (fun v => -(w v : ℤ)) (-1) (-s) P
    (fun v _ => InlRoleUniqGrindData.mvPolynomialIffCoeff_4.2 fun b c hc => by
      have := hT.hom i v b c hc; simp only [InlRoleUniqGrindData.finsuppIdentity_16]; omega)
    fun b hb => by simpa [InlRoleUniqGrindData.finsuppIdentity_16] using h b hb) a c hc
  simp only [InlRoleUniqGrindData.finsuppIdentity_16] at this
  omega
theorem LocSubmoduleCondition_2.coeffMemSupported_2 (hT : LocSubmoduleCondition_2 w rk T) {P : MvPolynomial σ k} {l : ℕ}
    (h : P ∈ supported k {v | rk v < l}) (i : α) (a : ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} := by
  classical
  exact InlRoleUniqGrindData.coeffMemSupported_3 (T i) _ {v | rk v < l} (fun v hvImpl => by simp [hvImpl])
    (WeightedHomogeneousComponentEqZeroTheory.supportedIffPolynomialCondition _) (fun v hvImpl a => supported_mono
      (fun u (hu : rk u ≤ rk v) => show rk u < l from hu.trans_lt hvImpl) (hT.supp i v a)) h a
namespace InlRoleUniqGrindData
theorem coeffBound (hT : LocSubmoduleCondition_2 w rk T) {P F : MvPolynomial σ k} {t : ℕ} (hP : P ≠ 0)
    (hF : Irreducible F) (hFPImpl : F ∣ P)
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨m, R, hR, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  obtain ⟨i, hi⟩ := hT.ker F hF
  have hF1Impl : ¬ F ∣ (T i F).coeff 1 := fun hd => by
    obtain ⟨c, hc⟩ := support_nonempty.2 hi
    have h1 := hT.finsuppLeN ((polynomialConditionIffWeighted _ F).2 le_rfl) i 1
    have := (polynomialConditionIffWeighted _ _).1 (PolynomialCondition.actionInProof (w := w) (N := weightedTotalDegree w F - 1)
      (fun d hd' => by have := h1 d hd'; omega) hi hd)
    have := h1 c hc
    omega
  refine ⟨i, m, ht F m hF (dvd_mul_right _ _), fun hd => ?_⟩
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hF.ne_zero).2
    (_root_.irreducible_iff_prime.1 hF)
  set π := Ideal.Quotient.mk (Ideal.span {F})
  have hπ : ∀ x, π x = 0 ↔ F ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have h0 : ((T i F).map π).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, hT.zero, hπ]
  obtain ⟨A, hA⟩ := Polynomial.X_dvd_iff.2 h0
  have hA0Impl : A.coeff 0 = π ((T i F).coeff 1) := by
    rw [← Polynomial.coeff_map π, hA, Polynomial.coeff_X_mul]
  have h2 : ((T i (F ^ m * R)).map π).coeff m = A.coeff 0 ^ m * π R := by
    rw [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow, hA,
      show (Polynomial.X * A) ^ m = Polynomial.X ^ m * A ^ m by ring, mul_assoc,
      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.mul_coeff_zero,
      Polynomial.coeff_map, hT.zero, Polynomial.coeff_zero_eq_eval_zero (A ^ m),
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.coeff_map, (hπ _).2 hd, hA0Impl] at h2
  exact mul_ne_zero (pow_ne_zero _ (mt (hπ _).1 hF1Impl)) (mt (hπ _).1 hR) h2.symm
end InlRoleUniqGrindData

theorem evalEqZero_13 [Infinite k] (hT : LocSubmoduleCondition_2 w rk T) {P : MvPolynomial σ k} {N t l : ℕ} (hP : P ≠ 0)
    (hN : PolynomialCondition w N P) (hl : P ∈ supported k {v | rk v < l})
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ Q : MvPolynomial σ k, IsRelPrime P Q ∧ PolynomialCondition w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, TopComapBoundConstData T τ → ∀ s, SupportFinsuppCondition w s (τ P) → SupportFinsuppCondition w (s - t) (τ Q) := by
  classical
  let ValuationCondition : MvPolynomial σ k → Prop := fun Q => PolynomialCondition w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
    ∀ τ, TopComapBoundConstData T τ → ∀ s, SupportFinsuppCondition w s (τ P) → SupportFinsuppCondition w (s - t) (τ Q)
  have hValuationConditionIdentity_7 : ∀ (c : k) Q Q', ValuationCondition Q → ValuationCondition Q' → ValuationCondition (Q + c • Q') := fun c Q Q' h h' =>
    ⟨h.1.add (h'.1.smul c), add_mem h.2.1 (SMulMemClass.smul_mem c h'.2.1), fun τ hτ s hs => by
      rw [map_add, map_smul]
      exact (h.2.2 τ hτ s hs).add ((h'.2.2 τ hτ s hs).smul c)⟩
  have explicitBounds_11 : ∀ i, ∀ a ≤ t, ValuationCondition ((T i P).coeff a) := fun i a ha =>
    ⟨fun c hc => by
      have := hT.finsuppLeN hN i a c hc
      omega, hT.coeffMemSupported_2 hl i a, fun τ hτ s hs => by
      rw [hτ i P a]
      exact (hT.coeffInProof_29 hs i a).mono (by omega)⟩
  have cancel : ∀ (F D : MvPolynomial σ k) (c : k), c ≠ 0 → F ∣ c • D → F ∣ D :=
    fun F D c hc h => by
      rw [← inv_smul_smul₀ hc D, smul_eq_C_mul]
      exact dvd_mul_of_dvd_right h _
  have key : ∀ S : Finset (MvPolynomial σ k), (∀ F ∈ S, Irreducible F ∧ F ∣ P) →
      ∃ Q, ValuationCondition Q ∧ ∀ F ∈ S, ¬ F ∣ Q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨0, ⟨PolynomialCondition.aevalIff N, zero_mem _, fun τ _ s _ => by
        rw [map_zero]; exact SupportFinsuppCondition.aevalIff _⟩, by simp⟩
    | insert G S hG ih =>
      intro hS
      obtain ⟨Q₀, inrInProof_38, hMemInsertOfMem⟩ := ih fun F hF => hS F (Finset.mem_insert_of_mem hF)
      obtain ⟨i, a, ha, hD⟩ := InlRoleUniqGrindData.coeffBound hT hP (hS G (by simp)).1 (hS G (by simp)).2 ht
      set D := (T i P).coeff a
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert G S).image fun F =>
        if h : ∃ c : k, F ∣ Q₀ + c • D then h.choose else 0)
      refine ⟨Q₀ + c • D, hValuationConditionIdentity_7 c _ _ inrInProof_38 (explicitBounds_11 i a ha), fun F hF finiteDimensionalInProof_43 => ?_⟩
      have hex : ∃ c' : k, F ∣ Q₀ + c' • D := ⟨c, finiteDimensionalInProof_43⟩
      have h2 := dvd_sub finiteDimensionalInProof_43 hex.choose_spec
      rw [add_sub_add_left_eq_sub, ← sub_smul] at h2
      have hcomapEq := cancel _ _ _ (sub_ne_zero.2 fun h =>
        hc (Finset.mem_image.2 ⟨F, hF, by rw [dif_pos hex, h]⟩)) h2
      obtain rfl | hF := Finset.mem_insert.1 hF
      · exact hD hcomapEq
      · refine hMemInsertOfMem F hF ((dvd_add_left ?_).1 finiteDimensionalInProof_43)
        rw [smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hcomapEq _
  obtain ⟨Q, hQ, hAddLeS⟩ := key (UniqueFactorizationMonoid.factors P).toFinset fun F hF =>
    ⟨UniqueFactorizationMonoid.irreducible_of_factor F (Multiset.mem_toFinset.1 hF),
      UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.1 hF)⟩
  refine ⟨Q, ?_, hQ.1, hQ.2.1, hQ.2.2⟩
  refine WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1) fun z hz hzPImpl hzQ => ?_
  obtain ⟨q, hq, hZcLeLog_2⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz hzPImpl
  exact hAddLeS q (Multiset.mem_toFinset.2 hq) (hZcLeLog_2.symm.dvd.trans hzQ)
end WittVectorDegrees
