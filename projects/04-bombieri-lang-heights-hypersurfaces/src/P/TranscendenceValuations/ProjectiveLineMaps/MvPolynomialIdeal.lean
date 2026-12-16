import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem bivariateEqCoeff (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem coeffIff_6 {G : L[X][X]} {p : ℕ} : mvPolynomialLeOne G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold mvPolynomialLeOne
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [bivariateEqCoeff] using this
  · intro h N hN
    ext j
    simpa [bivariateEqCoeff] using h j N hN

theorem bivariateIdentity_2 (G : L[X][X]) : mvPolynomialLeOne (Bivariate.swap G) = natDegreeInProof_2 G := by
  simp [mvPolynomialLeOne, natDegreeInProof_2, Bivariate.swap_swap_apply]

theorem bivariateIdentity (G : L[X][X]) : natDegreeInProof_2 (Bivariate.swap G) = mvPolynomialLeOne G := by
  rfl

theorem bivariateIffBox {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, bivariateIdentity_2, bivariateIdentity]
  exact And.comm

theorem bivariateEqEvalEval (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem bivariateIffSwap {G : L[X][X]} {z : L × L} :
    z ∈ polynomialEvalEval (Bivariate.swap G) ↔ z.swap ∈ polynomialEvalEval G := by
  simp only [polynomialEvalEval, Set.mem_ofPred_eq, bivariateEqEvalEval, Prod.fst_swap, Prod.snd_swap]

theorem bivariateIff {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem bivariateIffSubmodule {m : ℕ} {submoduleInProof : L[X][X]} : IrreducibleSubmoduleCondition m (Bivariate.swap submoduleInProof) ↔ IrreducibleSubmoduleCondition m submoduleInProof := by
  unfold IrreducibleSubmoduleCondition
  rw [bivariateIdentity_2, bivariateIdentity, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem IrreducibleSubmoduleCondition.lamNeZero {m : ℕ} {submoduleInProof : L[X][X]} (h : IrreducibleSubmoduleCondition m submoduleInProof) : submoduleInProof ≠ 0 := h.1.ne_zero

theorem mulLeAdd_76 (G H : L[X][X]) : mvPolynomialLeOne (G * H) ≤ mvPolynomialLeOne G + mvPolynomialLeOne H := by
  unfold mvPolynomialLeOne
  rw [map_mul]
  exact natDegree_mul_le

theorem mulLeAdd_50 (G H : L[X][X]) : natDegreeInProof_2 (G * H) ≤ natDegreeInProof_2 G + natDegreeInProof_2 H := by
  exact natDegree_mul_le

theorem mulEqAdd_36 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : mvPolynomialLeOne (G * H) = mvPolynomialLeOne G + mvPolynomialLeOne H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold mvPolynomialLeOne
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem mulEqAdd_16 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : natDegreeInProof_2 (G * H) = natDegreeInProof_2 G + natDegreeInProof_2 H := by
  exact natDegree_mul hG hH

theorem mulMemBox {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(mulLeAdd_76 G H).trans (add_le_add hG.1 hH.1), (mulLeAdd_50 G H).trans (add_le_add hG.2 hH.2)⟩

theorem boxInclusion {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def submoduleInProof_341 (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [mvPolynomialLeOne], by simp [natDegreeInProof_2]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem submoduleIffBox {p q : ℕ} {G : L[X][X]} : G ∈ submoduleInProof_341 p q ↔ G ∈ box p q := Iff.rfl

theorem submoduleEqBox (p q : ℕ) :
    ((submoduleInProof_341 p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def coeffInProof_39 (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem coeffEqZero_81 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : coeffInProof_39 G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((coeffIff_6.mp hG.1 j).trans_lt h)
  · unfold coeffInProof_39
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem boxMembership_3 {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [natDegreeInProof_2]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem boxMembership_10 {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem natDegreeLeP {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem gEqH_6 {G H : L[X][X]} (h : ∀ i j, coeffInProof_39 G i j = coeffInProof_39 H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def monomialInProof_17 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ ijImpl ∈ s, monomial ijImpl.2 (monomial ijImpl.1 (f ijImpl))

theorem coeffIdentity_287 (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    coeffInProof_39 (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨b1Impl, b2Impl⟩ := b
  unfold coeffInProof_39
  by_cases h2 : b2Impl = j <;> by_cases h1 : b1Impl = i <;> simp [coeff_monomial, h1, h2]

theorem coeffIdentity_266 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    coeffInProof_39 (monomialInProof_17 s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : coeffInProof_39 (monomialInProof_17 s f) i j = ∑ b ∈ s, coeffInProof_39 (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold coeffInProof_39 monomialInProof_17
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [coeffIdentity_287]
  simp

theorem monomialMemBox {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨coeffIff_6.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem monomialMemBox_2 {p q : ℕ} (f : ℕ × ℕ → L) :
    monomialInProof_17 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : monomialInProof_17 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ submoduleInProof_341 (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact monomialMemBox (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem gEqMonomial {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = monomialInProof_17 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun ijImpl => coeffInProof_39 G ijImpl.1 ijImpl.2) := by
  apply gEqH_6
  intro i j
  rw [coeffIdentity_266]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply coeffEqZero_81 hG
    omega

noncomputable def submoduleInProof_671 (p q : ℕ) : submoduleInProof_341 (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun ijImpl => coeffInProof_39 (G : L[X][X]) ijImpl.1 ijImpl.2
  map_add' := by
    intro G H
    funext ijImpl
    simp [coeffInProof_39]
  map_smul' := by
    intro c G
    funext ijImpl
    simp [coeffInProof_39]

theorem bijectiveSubmodule (p q : ℕ) : Function.Bijective (submoduleInProof_671 (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply gEqH_6
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [coeffEqZero_81 G.2                h', coeffEqZero_81 H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun ijImpl =>
      if h : ijImpl.1 < p + 1 ∧ ijImpl.2 < q + 1 then f (⟨ijImpl.1, h.1⟩, ⟨ijImpl.2, h.2⟩) else 0
    refine ⟨⟨monomialInProof_17 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, monomialMemBox_2 F⟩, ?_⟩
    funext ijImpl
    have := coeffIdentity_266 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F ijImpl.1 ijImpl.2
    simp only [submoduleInProof_671, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (ijImpl.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp ijImpl.1.2
    have h2 : (ijImpl.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp ijImpl.2.2
    simp [F, h1, h2]

noncomputable def mvPolynomialIdeal_3 (p q : ℕ) : submoduleInProof_341 (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (submoduleInProof_671 p q) (bijectiveSubmodule p q)

instance instFiniteDimensionalSubmodule (p q : ℕ) :
    FiniteDimensional L (submoduleInProof_341 (L := L) p q) :=
  LinearEquiv.finiteDimensional (mvPolynomialIdeal_3 p q).symm

end C

theorem addSubgroupToAffine (p q : ℕ) : Module.finrank L (C.submoduleInProof_341 (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.mvPolynomialIdeal_3 p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem submoduleIdentity_113 {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun ijImpl : ι × ι' => C (g ijImpl.1) * (g' ijImpl.2).map C) =
      submoduleInProof_341 p q := by
  let B : L[X] →ₗ[L] L[X] →ₗ[L] L[X][X] := LinearMap.mk₂ L (fun u v => C u * v.map C)
    (by intros; simp [add_mul])
    (by intro c u v; rw [← Polynomial.smul_C, smul_mul_assoc])
    (by intros; rw [Polynomial.map_add, mul_add])
    (by
      intro c u v
      rw [← mul_smul_comm]
      congr 1
      ext n : 1
      simp [coeff_map, coeff_smul, Polynomial.smul_C])
  have hS : Submodule.span L (Set.range fun ijImpl : ι × ι' => C (g ijImpl.1) * (g' ijImpl.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v hvImpl
    have := mulMemBox (boxMembership_3 (natDegreeLeP hu))
      (boxMembership_10 (natDegreeLeP hvImpl))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [gEqMonomial hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (coeffInProof_39 G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem evalRingHomEqEvalEval (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem gEqZero_3 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs spanUniv_3 : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ spanUniv_3.card)
    (h : ∀ x ∈ xs, ∀ y ∈ spanUniv_3, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ spanUniv_3
    · intro y hy
      rw [evalRingHomEqEvalEval]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (coeffIff_6.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem submoduleNeZero {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (x : L) :
    submoduleInProof.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ submoduleInProof := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (submoduleInProof.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases submoduleInProof_682.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := submoduleInProof_682.2.2.2.1
    have : natDegreeInProof_2 submoduleInProof = 0 := by
      unfold natDegreeInProof_2
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem univLeCard {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (x : L) (spanUniv_3 : Finset L)
    (h : ∀ y ∈ spanUniv_3, (x, y) ∈ polynomialEvalEval submoduleInProof) : spanUniv_3.card ≤ natDegreeInProof_2 submoduleInProof := by
  have hP := submoduleNeZero submoduleInProof_682 x
  have hsub : spanUniv_3.val ⊆ (submoduleInProof.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, evalRingHomEqEvalEval]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem cardLeSubmodule_3 {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ polynomialEvalEval submoduleInProof) : xs.card ≤ mvPolynomialLeOne submoduleInProof := by
  have := univLeCard (bivariateIffSubmodule.mpr submoduleInProof_682) y xs (fun x hx => by
    rw [bivariateIffSwap]
    exact h x hx)
  rwa [bivariateIdentity] at this

theorem idealIdentity_16 {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (x : L) :
    {y : L | (x, y) ∈ polynomialEvalEval submoduleInProof}.Finite := by
  classical
  apply ((submoduleInProof.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (submoduleNeZero submoduleInProof_682 x), IsRoot.def, evalRingHomEqEvalEval]
  exact hy

theorem gEqSubmodule {submoduleInProof G : L[X][X]} (submoduleInProof_682 : submoduleInProof ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : submoduleInProof ∣ G) : ∃ R ∈ box (p - mvPolynomialLeOne submoduleInProof) (q - natDegreeInProof_2 submoduleInProof), G = submoduleInProof * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [mvPolynomialLeOne], by simp [natDegreeInProof_2]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [mulEqAdd_36 submoduleInProof_682 hR] at this
      show mvPolynomialLeOne R ≤ p - mvPolynomialLeOne submoduleInProof
      omega
    · have := hG.2
      rw [mulEqAdd_16 submoduleInProof_682 hR] at this
      show natDegreeInProof_2 R ≤ q - natDegreeInProof_2 submoduleInProof
      omega

end C

end ProjectiveLineDynamics
