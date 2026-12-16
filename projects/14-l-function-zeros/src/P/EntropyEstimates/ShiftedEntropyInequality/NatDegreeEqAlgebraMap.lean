module
public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {k : Type} [Field k]

namespace IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory

private def onePoint_17 (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem onePointEqCoeff_2 (d j : ℕ) (F G : k[X]) : onePoint_17 d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem onePointEqTaylor (d j : ℕ) (a : k) (F G : k[X]) :
    onePoint_17 d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [onePoint_17, smul_eq_C_mul]

private theorem algebraMapEqMatrixDependent (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, onePoint_17 d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => onePoint_17 d p.1.1 p.2 ∘ₗ
      ((degreeLT k (d + 1)).subtype.prodMap (degreeLT k (d + 1)).subtype)
  have hW : Module.finrank k (degreeLT k (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv k (d + 1)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank k ((Σ v : N, Fin (e v)) → k) <
      Module.finrank k (degreeLT k (d + 1) × degreeLT k (d + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Module.finrank_prod, hW]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort N e, hsum]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Φ.ker_ne_bot_of_finrank_lt hdim)
  have hdegImpl : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, hdegImpl _, hdegImpl _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v hvImpl j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, hvImpl⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem zModBound_2 {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (finiteDimensionalInProof_43 : F.natDegree ≤ d) (hL : h.natDegree + maxNatDegree f g ≤ d)
    (hc : ∀ j < e, onePoint_17 d v j (F, G) = 0) (hvImpl : elimVAdd v f g ≠ 0) :
    e - vAdd v (d - maxNatDegree f g) h ≤ vAdd v (maxNatDegree f g) (elimVAdd v f g) := by
  induction v with
  | infty =>
    simp only [elimVAdd, vAdd, OnePoint.elim_infty] at hvImpl ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh hvImpl
    have hNatDegreeIdentity_3 : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh hvImpl]
    have hFLNePolynomial : f.natDegree ≤ maxNatDegree f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [onePointEqCoeff_2, Nat.sub_sub_self finiteDimensionalInProof_43] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [elimVAdd, vAdd, OnePoint.elim_some] at hvImpl ⊢
    have hprodImpl : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have hNeInProof : h * (g - C a * f) ≠ 0 := mul_ne_zero hh hvImpl
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, hprodImpl]; exact hNeInProof
      · have := hc j hj
        rwa [onePointEqTaylor] at this
    rw [hprodImpl, rootMultiplicity_mul hNeInProof] at hle
    omega

private theorem rootMultiplicityLeNatDegree (S : Finset k) (h : k[X]) :
    ∑ a ∈ S, rootMultiplicity a h ≤ h.natDegree := by
  classical
  calc ∑ a ∈ S, rootMultiplicity a h = ∑ a ∈ S, h.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ S ∪ h.roots.toFinset, h.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ h.roots.toFinset, h.roots.count a := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
        exact Multiset.count_eq_zero.2 fun hm => ha (Multiset.mem_toFinset.2 hm)
    _ = Multiset.card h.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

private theorem vAddLeD (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, vAdd v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, vAdd v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [vAdd]
    | coe a => simp [vAdd]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using rootMultiplicityLeNatDegree (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ hvImpl
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ hvImpl
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem matrixIdentityIdentity_3 {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (hvImpl : elimVAdd v f g ≠ 0)
    (hpos : 0 < vAdd v (maxNatDegree f g) (elimVAdd v f g)) : onePoint_4 f g v = v := by
  induction v with
  | infty =>
    simp only [elimVAdd, vAdd, onePoint_4, OnePoint.elim_infty] at hvImpl hpos ⊢
    have hc : f.coeff (maxNatDegree f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [matrixIdentity_3, if_pos hc]
  | coe a =>
    simp only [elimVAdd, vAdd, onePoint_4, OnePoint.elim_some] at hvImpl hpos ⊢
    have oneLeExpExp : (g - C a * f).IsRoot a := (rootMultiplicity_pos hvImpl).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := oneLeExpExp.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have hfaImpl : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [matrixIdentity_3, if_neg hfaImpl, hga, mul_div_cancel_right₀ _ hfaImpl]

private theorem elimVAddNeZero {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ maxNatDegree f g) (v : OnePoint k) :
    elimVAdd v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [elimVAdd, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [maxNatDegree, hg] at hL
  | coe a =>
    simp only [elimVAdd, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold maxNatDegree at hL
    omega

private theorem lIdentity_5 {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (hvImpl : elimVAdd v f g = 0) (hw : elimVAdd w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [elimVAdd, OnePoint.elim_infty, OnePoint.elim_some] at hvImpl hw
      rw [hvImpl, mul_zero, sub_zero] at hw
      exact absurd ⟨hvImpl, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [elimVAdd, OnePoint.elim_infty, OnePoint.elim_some] at hvImpl hw
      rw [hw, mul_zero, sub_zero] at hvImpl
      exact absurd ⟨hw, hvImpl⟩ hnz
    | coe b =>
      simp only [elimVAdd, OnePoint.elim_some] at hvImpl hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - hvImpl
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at hvImpl
      exact hnz ⟨hf, hvImpl⟩

private theorem vAddEqZero_7 {f g : k[X]} (hL : maxNatDegree f g = 0) (v : OnePoint k) :
    vAdd v 0 (elimVAdd v f g) = 0 := by
  induction v with
  | infty => simp [vAdd, elimVAdd]
  | coe a =>
    simp only [vAdd, elimVAdd, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold maxNatDegree at hL; omega
    have hg : g.natDegree = 0 := by unfold maxNatDegree at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory

theorem natDegreeEqAlgebraMap (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (pairInProof_27 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ maxNatDegree f g ∧ maxNatDegree f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - maxNatDegree f g ∧ ∀ v ∈ N, elimVAdd v f g ≠ 0 ∧
        (c v < e v → onePoint_4 f g v = v ∧ e v - c v ≤ vAdd v (maxNatDegree f g) (elimVAdd v f g)) := by
  classical
  obtain ⟨F, G, hFG, finiteDimensionalInProof_43, differentiableAtInProof_33, hc⟩ := IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.algebraMapEqMatrixDependent N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have hdegImpl : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP hNatDegreeLeN hp
    rw [hP, natDegree_mul hh hp] at hNatDegreeLeN
    exact hNatDegreeLeN
  have hNatDegreeEqPolynomial : h.natDegree ≤ d := by
    by_cases rEqZero : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, rEqZero, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := hdegImpl hG differentiableAtInProof_33 hg0
      omega
    · have := hdegImpl hF finiteDimensionalInProof_43 rEqZero
      omega
  have coeffInProof_54 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP hNatDegreeLeN
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact hdegImpl hP hNatDegreeLeN hp
  have algebraMapInProof_150 : h.natDegree + maxNatDegree f g ≤ d := by
    have := coeffInProof_54 hF finiteDimensionalInProof_43
    have := coeffInProof_54 hG differentiableAtInProof_33
    unfold maxNatDegree
    omega
  have elimNode : ∀ v ∈ N, elimVAdd v f g ≠ 0 →
      e v - vAdd v (d - maxNatDegree f g) h ≤ vAdd v (maxNatDegree f g) (elimVAdd v f g) :=
    fun v hvImpl hNeInProof => IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.zModBound_2 hh hF hG finiteDimensionalInProof_43 algebraMapInProof_150 (hc v hvImpl) hNeInProof
  have hIteratedPreimageMembership : ∑ v ∈ N, vAdd v (d - maxNatDegree f g) h ≤ d - maxNatDegree f g :=
    IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.vAddLeD N (by omega)
  have hL1Impl : 1 ≤ maxNatDegree f g := by
    by_contra hL0Impl
    have hL0Impl : maxNatDegree f g = 0 := by omega
    have hZImpl : (N.filter fun v => elimVAdd v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v hvImpl w hw =>
        IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.lIdentity_5 hfg (Finset.mem_filter.1 hvImpl).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => elimVAdd v f g = 0)
    obtain ⟨v, hvImpl, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬elimVAdd v f g = 0).card by omega)
    rw [Finset.mem_filter] at hvImpl hw
    have logHeightLeFinrank := elimNode v hvImpl.1 hvImpl.2
    have hIsIntegralIdentity_3 := elimNode w hw.1 hw.2
    rw [hL0Impl, IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.vAddEqZero_7 hL0Impl] at logHeightLeFinrank hIsIntegralIdentity_3
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset hvImpl.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => vAdd u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [hL0Impl] at hIteratedPreimageMembership
    have := pairInProof_27 v hvImpl.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, hL1Impl, by omega, fun v => vAdd v (d - maxNatDegree f g) h, hIteratedPreimageMembership, fun v hvImpl => ?_⟩
  have hNeInProof := IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.elimVAddNeZero hfg hL1Impl v
  refine ⟨hNeInProof, fun hlt => ?_⟩
  have hlt' : vAdd v (d - maxNatDegree f g) h < e v := hlt
  have hle := elimNode v hvImpl hNeInProof
  exact ⟨IsCoprimeDivGcdDivGcdOfGcdNeZeroTheory.matrixIdentityIdentity_3 hfg hNeInProof (by omega), hle⟩

end ArtinLSeries.SubalgebraAbsoluteValueCondition
