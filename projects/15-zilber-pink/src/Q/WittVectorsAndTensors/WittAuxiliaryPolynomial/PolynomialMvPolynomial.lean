module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
namespace MvPolynomialCertIsHomogeneousData
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def mvPolynomialInProof_12 (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def polynomialMvPolynomial (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (mvPolynomialInProof_12 y).toRingEquiv.toRingHom

theorem mvPolynomialRename_4 (y : σ) (P : MvPolynomial σ k) :
    polynomialMvPolynomial y P = (mvPolynomialInProof_12 y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl
theorem mvPolynomialEqPolynomial_6 (y : σ) : polynomialMvPolynomial y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [mvPolynomialRename_4, mvPolynomialInProof_12, optionEquivLeft_X_none]
theorem mvPolynomialEqPolynomial_4 {y u : σ} (h : u ≠ y) : polynomialMvPolynomial y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [mvPolynomialRename_4, mvPolynomialInProof_12, h, optionEquivLeft_X_some]
theorem mvPolynomialEqPolynomial_5 (y : σ) (a : k) : polynomialMvPolynomial y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [mvPolynomialRename_4, mvPolynomialInProof_12, optionEquivLeft_C]
theorem coeffIdentity_68 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((polynomialMvPolynomial y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [mvPolynomialRename_4, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases hvImpl : v = y
      · rw [hvImpl, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, hvImpl⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem finsuppIdentity_95 {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((polynomialMvPolynomial y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, coeffIdentity_68] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem finsuppIdentity_39 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem polynomialConditionCoeff {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialCondition w N P) (i : ℕ) :
    PolynomialCondition w (N - i * w y) ((polynomialMvPolynomial y P).coeff i) := by
  intro b hb
  have := h _ (finsuppIdentity_95 hb).2
  rw [finsuppIdentity_39] at this
  omega
theorem coeffInProof_11 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : SupportFinsuppCondition w s P) (i : ℕ) :
    SupportFinsuppCondition w (s - i * w y) ((polynomialMvPolynomial y P).coeff i) := by
  intro b hb
  have := h _ (finsuppIdentity_95 hb).2
  rw [finsuppIdentity_39] at this
  omega
theorem natDegreeLeN_6 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialCondition w N P) :
    (polynomialMvPolynomial y P).natDegree * w y ≤ N := by
  by_cases h0 : polynomialMvPolynomial y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (finsuppIdentity_95 (i := (polynomialMvPolynomial y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [finsuppIdentity_39] at this
  omega
theorem coeffMemSupported {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (polynomialMvPolynomial y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v hvImpl
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 hvImpl
  obtain ⟨hby, hbs⟩ := finsuppIdentity_95 hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have hvl : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem polynomialIdentity_37 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : polynomialMvPolynomial y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra hNeInProof
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 hNeInProof, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [coeffIdentity_68, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem natDegreeEqMvPolynomial (y : σ) (P : MvPolynomial σ k) :
    (polynomialMvPolynomial y P).natDegree = (mvPolynomialInProof_12 y P).natDegree := by
  rw [mvPolynomialRename_4]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end MvPolynomialCertIsHomogeneousData
end WittVectorDegrees
