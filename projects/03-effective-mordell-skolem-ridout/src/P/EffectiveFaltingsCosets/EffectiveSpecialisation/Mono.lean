module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.DerivIdealSheafIteratePowLe

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
namespace EqnsTotalDegreeOneTheory

open Arithmetic.V.EffectiveForm Arithmetic.MonomialOneOneEqXAsSumSupportTheory
open scoped Nat

section Weighted
variable {σ k : Type*} [Field k]

def polynomialMvPolynomial_14 (w : ℕ) : Polynomial (MvPolynomial σ k) →+* MvPolynomial (Option σ) k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename some).toRingHom (MvPolynomial.X none ^ w)

theorem supportIdentity_39 (w : ℕ) (P : Polynomial (MvPolynomial σ k)) :
    polynomialMvPolynomial_14 w P = ∑ i ∈ P.support,
        MvPolynomial.rename some (P.coeff i) * MvPolynomial.X none ^ (w * i) := by
  simp [polynomialMvPolynomial_14, Polynomial.eval₂_eq_sum, Polynomial.sum_def, pow_mul]

theorem coeffIdentity_259 {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ) (m : σ →₀
    ℕ) :
    (polynomialMvPolynomial_14 w P).coeff (m.mapDomain some + Finsupp.single none (w * j)) = (P.coeff j).coeff m :=
        by
  classical
  have hnone : ∀ u : σ →₀ ℕ, u.mapDomain some none = 0 := fun u =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [supportIdentity_39, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_add_self, ↓reduceIte]
    rw [add_tsub_cancel_right,
      MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]
  · intro i _ hij
    split_ifs with hle
    · apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h1 := congrArg (fun d : Option σ →₀ ℕ => d none) hu
      have h2 := hle none
      simp [hnone] at h1 h2
      exact absurd (Nat.eq_of_mul_eq_mul_left hw (by omega)) hij
    · rfl
  · intro hj
    rw [Polynomial.notMem_support_iff.1 hj]
    simp

theorem coeffLeTotalDegree_4 {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ)
    (hj : P.coeff j ≠ 0) : (P.coeff j).totalDegree + w * j ≤ (polynomialMvPolynomial_14 w P).totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (P.coeff j).support
    (MvPolynomial.support_nonempty.2 hj) (fun s => s.sum fun _ e => e)
  have hmem : m.mapDomain some + Finsupp.single none (w * j) ∈ (polynomialMvPolynomial_14 w P).support := by
    rw [MvPolynomial.mem_support_iff, coeffIdentity_259 hw]
    exact MvPolynomial.mem_support_iff.1 hm
  have := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  rw [MvPolynomial.totalDegree, hmax]
  exact this

theorem valueNeZero_505 {w : ℕ} (hw : 0 < w) {P : Polynomial (MvPolynomial σ k)} {j : ℕ} (hj :
    P.coeff j = 1) :
    polynomialMvPolynomial_14 w P ≠ 0 := by
  intro h
  have := coeffIdentity_259 hw P j 0
  rw [h, hj] at this
  simp at this

theorem totalDegreeLeC_2 {w c : ℕ} (P : Polynomial (MvPolynomial σ k))
    (h : ∀ i ≤ P.natDegree,
        (P.coeff i).totalDegree + w * i ≤ c) : (polynomialMvPolynomial_14 w P).totalDegree ≤ c := by
  rw [supportIdentity_39]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (MvPolynomial.totalDegree_rename_le _ _)
    ?_).trans (h i (Polynomial.le_natDegree_of_mem_supp i hi)))
  rw [MvPolynomial.totalDegree_X_pow]

theorem coeffLeNatDegree_2 {w : ℕ} (hw : 0 < w) {A B P : Polynomial (MvPolynomial σ k)} (hA :
    A.Monic)
    (hB : B.Monic) (hAB : A * B = P)
    (hP : ∀ i ≤ P.natDegree, (P.coeff i).totalDegree + w * i ≤ w * P.natDegree) (j : ℕ) :
    (A.coeff j).totalDegree ≤ w * A.natDegree := by
  have hA0Impl := valueNeZero_505 (w := w) hw hA.coeff_natDegree
  have hB0 := valueNeZero_505 (w := w) hw hB.coeff_natDegree
  have extraInProof := coeffLeTotalDegree_4 hw A _ (by rw [hA.coeff_natDegree]; exact one_ne_zero)
  have hbasisInl := coeffLeTotalDegree_4 hw B _ (by rw [hB.coeff_natDegree]; exact one_ne_zero)
  rw [hA.coeff_natDegree, MvPolynomial.totalDegree_one] at extraInProof
  rw [hB.coeff_natDegree, MvPolynomial.totalDegree_one] at hbasisInl
  have hAsIdealIff := totalDegreeLeC_2 (w := w) P hP
  rw [← hAB, map_mul, MvPolynomial.totalDegree_mul_of_isDomain hA0Impl hB0, hA.natDegree_mul hB] at hAsIdealIff
  have hYMembership : (polynomialMvPolynomial_14 w A).totalDegree ≤ w * A.natDegree := by nlinarith
  by_cases hj : A.coeff j = 0
  · rw [hj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) ((coeffLeTotalDegree_4 hw A j hj).trans hYMembership)

end Weighted

section MonomialOrderBasisCondition
variable {R : Type*} [CommRing R] [IsDomain R]

theorem submoduleIdentity_91 {P : Polynomial R} (hP : P.Monic) (h : ¬Irreducible P) :
    ∃ A B : Polynomial R, A.Monic ∧ B.Monic ∧ A * B = P ∧
      ((0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) := by
  rw [hP.irreducible_iff_natDegree] at h
  push Not at h
  by_cases h1 : P = 1
  · exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by rw [h1, mul_one], Or.inr (by simp)⟩
  · obtain ⟨A, B, hA, hB, hAB, hA0Impl, hB0⟩ := h h1
    exact ⟨A, B, hA, hB, hAB, Or.inl ⟨Nat.pos_of_ne_zero hA0Impl, Nat.pos_of_ne_zero hB0⟩⟩

theorem notIrreducible_2 {P A B : Polynomial R} (hA : A.Monic) (hB : B.Monic) (hAB : A *
    B = P)
    (h : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) : ¬Irreducible P := by
  have hP : P.Monic := hAB ▸ hA.mul hB
  rw [hP.irreducible_iff_natDegree]
  rintro ⟨h1, h2⟩
  rcases h with ⟨ha, hb⟩ | h
  · rcases h2 A B hA hB hAB with h | h <;> omega
  · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hP (by rw [← hAB, hA.natDegree_mul hB, h]))

end MonomialOrderBasisCondition

section FilterCondition
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ}

def mono (e : σ → Fin (D + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (e s : ℕ)

omit [DecidableEq σ] in
theorem injectiveMono_4 : Function.Injective (mono : (σ → Fin (D + 1)) → σ →₀ ℕ) := fun e e' h =>
  funext fun s => Fin.ext (by simpa [mono] using congrArg (fun d : σ →₀ ℕ => d s) h)

theorem mvPolynomialEqP_13 {T : Type*} [CommRing T] (P : MvPolynomial σ T) (hP : P.totalDegree ≤ D) :
    ∑ e : σ → Fin (D + 1), MvPolynomial.monomial (mono e) (P.coeff (mono e)) = P := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∀ s, m s ≤ D
  · have hme : mono (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1))) = m := by
      ext s; simp [mono]
    rw [Finset.sum_eq_single (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1)))]
    · rw [hme]; simp
    · intro e _ he
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (injectiveMono_4 (h.trans hme.symm)) he
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    obtain ⟨s, hs⟩ := hm
    have h0 : P.coeff m = 0 := by
      by_contra h
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
      have h2 : m s ≤ m.sum fun _ e => e := by
        by_cases hsmImpl : s ∈ m.support
        · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hsmImpl
        · rw [Finsupp.notMem_support_iff.1 hsmImpl]; exact Nat.zero_le _
      omega
    rw [h0]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with h <;> simp [h, h0]

def specIdentity {T : Type*} [CommRing T] (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → T) :
    Polynomial (MvPolynomial σ T) :=
  Polynomial.X ^ d + ∑ j : Fin d,
    Polynomial.C (∑ e : σ → Fin (D + 1),
        MvPolynomial.monomial (mono e) (c j e)) * Polynomial.X ^ (j : ℕ)

theorem specIdentityEqPolynomial {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (d : ℕ)
    (c : Fin d → (σ → Fin (D + 1)) → T) :
    (specIdentity d c).map (MvPolynomial.map f) = specIdentity d fun j e => f (c j e) := by
  simp [specIdentity, Polynomial.map_sum, MvPolynomial.map_monomial]

theorem specIdentityEqD {T : Type*} [CommRing T] [Nontrivial T] (d : ℕ) (c : Fin d → (σ → Fin (D +
    1)) → T) :
    (specIdentity d c).Monic ∧ (specIdentity d c).natDegree = d := by
  have hlt := Polynomial.degree_sum_fin_lt fun j : Fin d => ∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (c j e)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [specIdentity, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem xEqGenericPoint {T : Type*} [CommRing T] {A : Polynomial (MvPolynomial σ T)} (hA : A.Monic)
    (hD : ∀ j, (A.coeff j).totalDegree ≤ D) :
    A = specIdentity (D := D) A.natDegree fun j e => (A.coeff j).coeff (mono e) := by
  conv_lhs => rw [hA.as_sum]
  rw [specIdentity, Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (∑ e : σ → Fin (D + 1),
    MvPolynomial.monomial (mono e) ((A.coeff j).coeff (mono e))) * Polynomial.X ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mvPolynomialEqP_13 _ (hD j)]

end FilterCondition

abbrev spec (σ : Type*) {k : Type*} [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+*
    MvPolynomial σ k :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C ω) (MvPolynomial.X : σ →
      MvPolynomial σ k)).toRingHom

section System
variable (σ : Type) [Fintype σ] [DecidableEq σ] (D a b : ℕ)

abbrev EqnsCarrier : Type := Option ((Fin a × (σ → Fin (D + 1))) ⊕ (Fin b × (σ → Fin (D + 1))))

def polynomialMvPolynomial_74 : Polynomial (MvPolynomial σ (MvPolynomial (EqnsCarrier σ D a b) ℤ)) :=
  specIdentity a fun j e => MvPolynomial.X (some (Sum.inl (j, e)))

def polynomialMvPolynomial_98 : Polynomial (MvPolynomial σ (MvPolynomial (EqnsCarrier σ D a b) ℤ)) :=
  specIdentity b fun j e => MvPolynomial.X (some (Sum.inr (j, e)))

variable {σ D a b}

abbrev mvPolynomialInProof_937 : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ (MvPolynomial (EqnsCarrier σ D a b) ℤ) :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C (MvPolynomial.X none))
      MvPolynomial.X).toRingHom

def polynomialMvPolynomial_2 (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Polynomial (MvPolynomial σ (MvPolynomial
    (EqnsCarrier σ D a b) ℤ)) :=
  W.map mvPolynomialInProof_937 - polynomialMvPolynomial_74 σ D a b * polynomialMvPolynomial_98 σ D a b

def supportSigma_2 (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Finset (Σ _ : ℕ, σ →₀ ℕ) :=
  let Δ := polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W
  Δ.support.sigma fun i => (Δ.coeff i).support

def eqns (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    Option (supportSigma_2 (D := D) (a := a) (b := b) W) → MvPolynomial (EqnsCarrier σ D a b) ℤ
  | none => Polynomial.aeval (MvPolynomial.X none) Φ
  | some x => ((polynomialMvPolynomial_2 W).coeff x.1.1).coeff x.1.2

theorem mvPolynomialIffPolynomial {L : Type*} [CommRing L] (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial
    (Option σ) ℤ))
    (y : EqnsCarrier σ D a b → L) :
    (∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0) ↔ Polynomial.aeval (y none) Φ = 0 ∧
      W.map (spec σ (y none)) = specIdentity a (fun j e => y (some (Sum.inl (j, e)))) *
        specIdentity b (fun j e => y (some (Sum.inr (j, e)))) := by
  classical
  set P := specIdentity (D := D) a (fun j e => y (some (Sum.inl (j, e)))) *
    specIdentity (D := D) b (fun j e => y (some (Sum.inr (j, e))))
  have hmapImpl : (polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W).map (MvPolynomial.map (MvPolynomial.aeval
      y).toRingHom) =
      W.map (spec σ (y none)) - P := by
    have e : (MvPolynomial.map (MvPolynomial.aeval y).toRingHom).comp mvPolynomialInProof_937 = spec σ (y none) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun o => by cases o <;> simp)
    rw [polynomialMvPolynomial_2, Polynomial.map_sub, Polynomial.map_mul, polynomialMvPolynomial_74, polynomialMvPolynomial_98, specIdentityEqPolynomial, specIdentityEqPolynomial,
      Polynomial.map_map, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, P]
  have hcoefImpl : ∀ i m,
      MvPolynomial.aeval y (((polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W).coeff i).coeff m) =
      ((W.map (spec σ (y none)) - P).coeff i).coeff m := by
    intro i m
    rw [← hmapImpl, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hΦ : MvPolynomial.aeval y (eqns (D := D) (a := a) (b := b) Φ W none) = Polynomial.aeval (y
      none) Φ := by
    change MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X none) Φ) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  constructor
  · intro h
    refine ⟨hΦ ▸ h none, ?_⟩
    rw [← sub_eq_zero]
    ext i m
    suffices MvPolynomial.aeval y (((polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W).coeff i).coeff m) = 0 by
      rw [hcoefImpl] at this; simpa using this
    by_cases hx : (⟨i, m⟩ : Σ _ : ℕ, σ →₀ ℕ) ∈ supportSigma_2 (D := D) (a := a) (b := b) W
    · exact h (some ⟨_, hx⟩)
    · have h0 : ((polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W).coeff i).coeff m = 0 := by
        by_contra hNeInProof
        apply hx
        rw [supportSigma_2, Finset.mem_sigma]
        exact ⟨Polynomial.mem_support_iff.2 fun h => hNeInProof (by rw [h]; simp),
            MvPolynomial.mem_support_iff.2 hNeInProof⟩
      rw [h0, map_zero]
  · rintro ⟨h1, h2⟩ (_ | ⟨⟨i, m⟩, _⟩)
    · rw [hΦ, h1]
    · change MvPolynomial.aeval y (((polynomialMvPolynomial_2 W).coeff i).coeff m) = 0
      rw [hcoefImpl, h2, sub_self]
      simp

end System

section PairFilterLogUpdateCommData
variable {σ : Type} {U : Type*}

theorem natAbsLeSupport (u : U) (P : MvPolynomial (Option σ) ℤ) :
    l1InProof_2 (l1InProof_2 Int.natAbs) (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      ∑ d ∈ P.support, (P.coeff d).natAbs := by
  have h1 := natAbsInProof_11.valuationStrictBound (σ := U)
  refine (h1.valuationStrictBound (σ := σ)).mvPolynomialLeSupport _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (mvPolynomialBound_11 h1.zero _).trans (mvPolynomialLeOne_13 rfl (by simp) u)
    | some s => exact mvPolynomialLeOne_13 h1.zero h1.one_le s
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact (mvPolynomialBound_11 h1.zero _).trans (mvPolynomialBound_11 rfl c)

theorem supportSupLeTotalDegree (u : U) (P : MvPolynomial (Option σ) ℤ) :
    supportSup_7 MvPolynomial.totalDegree (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      P.totalDegree := by
  have d1 := mvPolynomialTotalDegree_4 (R := ℤ) (σ := U)
  refine (d1.valuationStrictBound (σ := σ)).mvPolynomialLeSupport _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (supportSupBound_3 d1.zero _).trans ((MvPolynomial.totalDegree_X u).le)
    | some s => exact (supportSupNonpos d1.zero d1.one s).trans (Nat.zero_le _)
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact Nat.le_zero.1 ((supportSupBound_3 d1.zero _).trans (MvPolynomial.totalDegree_C c).le)

theorem supportCoeffLeNatDegree_2 {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    NatDegreeBoundedDegreeCondition g W) :
    supportCoeff_7 (l1InProof_2 (l1InProof_2 Int.natAbs)) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤
      (W.natDegree + 1) * 2 ^ g := by
  have h2 := (natAbsInProof_11.valuationStrictBound (σ := U)).valuationStrictBound (σ := σ)
  rw [supportCoeffEqCoeff_8 h2.zero ((Polynomial.support_map_subset _ _).trans
    Polynomial.supp_subset_range_natDegree_succ)]
  calc _ ≤ ∑ i ∈ Finset.range (W.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => by
        rw [Polynomial.coeff_map]; exact (natAbsLeSupport u _).trans (hW.2 i).2
    _ = (W.natDegree + 1) * 2 ^ g := by simp

theorem supportSupLeG {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    NatDegreeBoundedDegreeCondition g W) :
    supportSup_9 (supportSup_7 MvPolynomial.totalDegree) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤ g := by
  have d2 := (mvPolynomialTotalDegree_4 (R := ℤ) (σ := U)).valuationStrictBound (σ := σ)
  refine (supportSupIffCoeff_2 d2.zero).2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact (supportSupLeTotalDegree u _).trans (hW.2 i).1

variable [Fintype σ] [DecidableEq σ] {D : ℕ}

theorem supportCoeffNatAbs_2 (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    supportCoeff_7 (l1InProof_2 (l1InProof_2 Int.natAbs)) (specIdentity (D := D) d fun j e => (MvPolynomial.X (c j e) :
        MvPolynomial U ℤ)) ≤
      1 + d * (D + 1) ^ Fintype.card σ := by
  have h1 := natAbsInProof_11.valuationStrictBound (σ := U)
  have h2 := h1.valuationStrictBound (σ := σ)
  have h3 := h2.starRingEndEqPadicAlgCl
  have hUnderIdentity : ∀ n, supportCoeff_7 (l1InProof_2 (l1InProof_2 Int.natAbs))
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 1 := fun n =>
    (h3.derivIdealSheafIterate_pow_le _ n).trans (pow_le_one₀ (Nat.zero_le _) (supportCoeffLeOne_6 h2.zero h2.one_le))
  have hcoefImpl : ∀ j, l1InProof_2 (l1InProof_2 Int.natAbs) (∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ (D + 1) ^
          Fintype.card σ := by
    intro j
    refine (h2.infinitePlaceLeLogHeight _ _).trans ?_
    calc _ ≤ ∑ _e : σ → Fin (D + 1), 1 := Finset.sum_le_sum fun e _ =>
          (mvPolynomialBound_22 h1.zero _ _).trans (mvPolynomialLeOne_13 rfl (by simp) _)
      _ = (D + 1) ^ Fintype.card σ := by simp
  rw [specIdentity]
  refine (h3.add_le _ _).trans (Nat.add_le_add (hUnderIdentity d) ((h3.infinitePlaceLeLogHeight _ _).trans ?_))
  calc _ ≤ ∑ _j : Fin d, (D + 1) ^ Fintype.card σ := Finset.sum_le_sum fun j _ =>
        (h3.mul_le _ _).trans ((Nat.mul_le_mul ((supportCoeffBound_29 h2.zero _).trans (hcoefImpl j)) (hUnderIdentity
            _)).trans
          (by rw [mul_one]))
    _ = d * (D + 1) ^ Fintype.card σ := by simp

theorem supportSupMvPolynomial_2 (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    supportSup_9 (supportSup_7 MvPolynomial.totalDegree)
      (specIdentity (D := D) d fun j e => (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ 1 := by
  have d1 := mvPolynomialTotalDegree_4 (R := ℤ) (σ := U)
  have d2 := d1.valuationStrictBound (σ := σ)
  have d3 := d2.starRingEndEqPadicAlgCl
  have hUnderIdentity : ∀ n, supportSup_9 (supportSup_7 MvPolynomial.totalDegree)
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 0 := fun n =>
    (d3.derivIdealSheafIterate_pow_le _ n).trans (by rw [Nat.le_zero.1 (supportSupNonpos_2 d2.zero d2.one), mul_zero])
  rw [specIdentity]
  refine (d3.add_le _ _).trans (max_le ((hUnderIdentity d).trans (Nat.zero_le _)) (d3.infinitePlaceLeLogHeight _ _ fun j _ =>
      ?_))
  refine (d3.mul_le _ _).trans ?_
  rw [Nat.le_zero.1 (hUnderIdentity _), Nat.add_zero]
  exact (supportSupBound_2 d2.zero _).trans (d2.infinitePlaceLeLogHeight _ _ fun e _ =>
    (supportSupBound d1.zero _ _).trans (MvPolynomial.totalDegree_X _).le)

end PairFilterLogUpdateCommData

section eqnsInProof_4
variable {σ : Type} [Fintype σ] [DecidableEq σ] {D a b : ℕ}

theorem supportCoeffNatAbs {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : NatDegreeBoundedDegreeCondition g W) :
    supportCoeff_7 (l1InProof_2 (l1InProof_2 Int.natAbs)) (polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W) ≤ (W.natDegree +
        1) * 2 ^ g +
      (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h3 := ((natAbsInProof_11.valuationStrictBound (σ := EqnsCarrier σ D a b)).valuationStrictBound (σ := σ)).starRingEndEqPadicAlgCl
  rw [polynomialMvPolynomial_2]
  exact (h3.coordLeWithZero _ _).trans (Nat.add_le_add (supportCoeffLeNatDegree_2 _ W hW)
    ((h3.mul_le _ _).trans (Nat.mul_le_mul (supportCoeffNatAbs_2 _ _) (supportCoeffNatAbs_2 _ _))))

theorem supportSupMvPolynomial {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : NatDegreeBoundedDegreeCondition g W) :
    supportSup_9 (supportSup_7 MvPolynomial.totalDegree) (polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W) ≤ g + 2 := by
  have d3 := ((mvPolynomialTotalDegree_4 (R := ℤ) (σ := EqnsCarrier σ D a b)).valuationStrictBound (σ := σ)).starRingEndEqPadicAlgCl
  rw [polynomialMvPolynomial_2]
  refine (d3.coordLeWithZero _ _).trans (max_le ((supportSupLeG _ W hW).trans (Nat.le_add_right _ _)) ?_)
  exact (d3.mul_le _ _).trans ((Nat.add_le_add (supportSupMvPolynomial_2 _ _) (supportSupMvPolynomial_2 _ _)).trans (by
      omega))

theorem supportSigma (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    (supportSigma_2 (D := D) (a := a) (b := b) W).card ≤
      supportCoeff_7 (l1InProof_2 (l1InProof_2 Int.natAbs)) (polynomialMvPolynomial_2 (D := D) (a := a) (b := b) W) := by
  have hpos : ∀ x : MvPolynomial (EqnsCarrier σ D a b) ℤ,
      x ≠ 0 → 1 ≤ l1InProof_2 Int.natAbs x := fun x hx =>
    (Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hx)).trans_le
      (supportBound_14 (fun c hc => Int.natAbs_pos.2 hc) x)
  rw [supportSigma_2, Finset.card_sigma, supportCoeff_7]
  exact Finset.sum_le_sum fun i _ => supportBound_14 hpos _

theorem eqnsInProof_2 {g : ℕ} (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    NatDegreeBoundedDegreeCondition g W)
    (hNatDegreeLeG : Φ.natDegree ≤ g) (coeffInProof_58 : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) (x) :
    (eqns (D := D) (a := a) (b := b) Φ W x).totalDegree ≤ g + 2 ∧
      l1InProof_2 Int.natAbs (eqns (D := D) (a := a) (b := b) Φ W x) ≤ (g + 1) * 2 ^ g +
        (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h1 := natAbsInProof_11.valuationStrictBound (σ := EqnsCarrier σ D a b)
  have d1 := mvPolynomialTotalDegree_4 (R := ℤ) (σ := EqnsCarrier σ D a b)
  have e : ∀ c : ℤ,
      algebraMap ℤ (MvPolynomial (EqnsCarrier σ D a b) ℤ) c = MvPolynomial.C c := fun c => by
    rw [eq_intCast]; simp
  have hc : ∀ c : ℤ,
      l1InProof_2 Int.natAbs (algebraMap ℤ (MvPolynomial (EqnsCarrier σ D a b) ℤ) c) ≤ c.natAbs := fun c =>
      by
    rw [e]; exact mvPolynomialBound_11 rfl c
  rcases x with _ | ⟨⟨i, m⟩, _⟩
  · refine ⟨(d1.polynomialLeRange _ (MvPolynomial.totalDegree_X _).le (fun c => by
      rw [eq_intCast, show ((c : MvPolynomial (EqnsCarrier σ D a b) ℤ)) = MvPolynomial.C c by simp,
        MvPolynomial.totalDegree_C]) Φ).trans (by omega), ?_⟩
    refine (h1.polynomialLeRange _ (mvPolynomialLeOne_13 rfl (by simp) _) hc Φ).trans (le_trans ?_
        (Nat.le_add_right _ _))
    calc _ ≤ ∑ _i ∈ Finset.range (Φ.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => coeffInProof_58 i
      _ = (Φ.natDegree + 1) * 2 ^ g := by simp
      _ ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  · have d2 := d1.valuationStrictBound (σ := σ)
    have hn := hW.1
    refine ⟨le_trans ((supportSupIffCoeff d1.zero).1 ((supportSupIffCoeff_2 d2.zero).1 (supportSupMvPolynomial W hW) i)
        m) le_rfl, ?_⟩
    refine (coeffBound_15 h1.zero _ m).trans ((coeffLeSupportCoeff_2 h1.valuationStrictBound.zero _ i).trans ((supportCoeffNatAbs W
        hW).trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end eqnsInProof_4

end EqnsTotalDegreeOneTheory
end Arithmetic.EffectiveAlgebra
