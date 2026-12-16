import Mathlib

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.MvPowerSeriesMonomialCondition
open MvPolynomial Matrix Finset
variable {ι σ A : Type} [Fintype ι] [DecidableEq ι] [CommRing A]
section
variable (δ : A →+ A) (h1 : δ 1 = 0) (h : ∀ a b, δ (a * b) = a * δ b + b * δ a)
include h1 h
omit [Fintype ι] in
theorem prodEqErase_3 (s : Finset ι) (f : ι → A) : δ (∏ i ∈ s, f i) = ∑ i ∈ s, δ (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [prod_insert ha, h, ih, sum_insert ha, erase_insert ha, Finset.mul_sum, add_comm, mul_comm]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm, prod_insert fun m => ha (mem_of_mem_erase m), mul_left_comm]
theorem detEqAlgebraMap (M : Matrix ι ι A) : δ M.det = ∑ j, (M.updateRow j fun l => δ (M j l)).det := by
  have e : ∀ N : Matrix ι ι A, N.det = ∑ s : Equiv.Perm ι, (Equiv.Perm.sign s : ℤ) • ∏ i, N i (s i) := fun N => by
    rw [← det_transpose, det_apply]; rfl
  simp only [e, map_sum, map_zsmul, prodEqErase_3 δ h1 h, Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => congrArg _ ?_
  rw [← mul_prod_erase _ _ (mem_univ j), updateRow_self]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [updateRow_ne (ne_of_mem_erase hi)])
end
def detNeAlgebraMap (α : ι → σ →₀ ℕ) : ι × σ →₀ ℕ := ∑ l, (α l).mapDomain fun i => (l, i)
theorem curryIdentity_2 (α : ι → σ →₀ ℕ) (l : ι) : (detNeAlgebraMap α).curry l = α l := by
  ext i
  rw [Finsupp.curry_apply, detNeAlgebraMap, Finsupp.finsetSum_apply, Finset.sum_eq_single l]
  · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective l) _ i
  · exact fun l' _ h => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, e⟩ => h (congrArg Prod.fst e)
  · simp
theorem curryIdentity_3 (γ : ι × σ →₀ ℕ) : detNeAlgebraMap (fun l => γ.curry l) = γ := by
  ext ⟨l, i⟩
  exact DFunLike.congr_fun (curryIdentity_2 (fun l => γ.curry l) l) i
theorem renameEqCoeff (f : ι → MvPolynomial σ A) (γ : ι × σ →₀ ℕ) : (∏ l, rename (fun i => (l, i)) (f l)).coeff γ = ∏ l, (f l).coeff (γ.curry l) := by
  classical
  have e : ∏ l, rename (fun i => (l, i)) (f l) = ∑ α ∈ Fintype.piFinset fun l => (f l).support, monomial (detNeAlgebraMap α) (∏ l, (f l).coeff (α l)) := by
    simp only [detNeAlgebraMap, monomial_sum_prod, ← rename_monomial]
    rw [← Finset.prod_univ_sum (fun l => (f l).support) fun l a => rename (fun i => (l, i)) (monomial a ((f l).coeff a))]
    exact Finset.prod_congr rfl fun l _ => by rw [← map_sum, ← as_sum]
  rw [e, coeff_sum, Finset.sum_eq_single fun l => γ.curry l]
  · rw [curryIdentity_3, coeff_monomial, if_pos rfl]
  · intro α _ h
    rw [coeff_monomial, if_neg]
    rintro rfl
    exact h (funext fun l => (curryIdentity_2 α l).symm)
  · intro h
    rw [curryIdentity_3, coeff_monomial, if_pos rfl]
    by_contra z
    exact h (Fintype.mem_piFinset.2 fun l => mem_support_iff.2 fun e => z (Finset.prod_eq_zero (mem_univ l) e))
variable (G : ι → MvPolynomial σ A)
def vandermondeGtDet : MvPolynomial (ι × σ) A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det
def comapIffValuation_2 (γ : ι × σ →₀ ℕ) : Matrix ι ι A := Matrix.of fun j l => (G j).coeff (γ.curry l)
theorem contDiffAtEqFderiv (γ : ι × σ →₀ ℕ) : (vandermondeGtDet G).coeff γ = (comapIffValuation_2 G γ).det := by
  rw [vandermondeGtDet, det_apply, det_apply, coeff_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Units.smul_def, Units.smul_def]
  exact (map_zsmul (coeffAddMonoidHom (R := A) γ) _ _).trans (congrArg _ (renameEqCoeff (fun l => G (s l)) γ))
theorem asIdealEqP [Fintype σ] {d : ℕ} (h : ∀ j, (G j).IsHomogeneous d) {γ : ι × σ →₀ ℕ} (z : (comapIffValuation_2 G γ).det ≠ 0) (l : ι) : ∑ i, γ (l, i) = d := by
  by_contra e
  exact z (det_eq_zero_of_column_eq_zero l fun j => (h j).coeff_eq_zero fun q => e ((Finsupp.degree_eq_sum _).symm.trans q))
theorem evalEqCoeff_2 (π : Equiv.Perm ι) : rename (Prod.map π id) (vandermondeGtDet G) = Equiv.Perm.sign π • vandermondeGtDet G := by
  rw [Units.smul_def, zsmul_eq_mul, vandermondeGtDet, ← det_permute', AlgHom.map_det]
  exact congrArg det (Matrix.ext fun j l => rename_rename _ _ _)
theorem natDegreeNeEval (M : Matrix ι ι A) : vandermondeGtDet (fun j => ∑ i, M j i • G i) = C M.det * vandermondeGtDet G := by
  ext γ
  rw [coeff_C_mul, contDiffAtEqFderiv, contDiffAtEqFderiv, ← det_mul]
  exact congrArg det (Matrix.ext fun j l => by simp [comapIffValuation_2, mul_apply, coeff_sum])
theorem aevalEquivEqMinpoly {B : Type} [CommRing B] (f : A →+* B) : map f (vandermondeGtDet G) = vandermondeGtDet fun j => map f (G j) := by
  rw [vandermondeGtDet, RingHom.map_det]
  exact congrArg det (Matrix.ext fun j l => map_rename _ _ _)
theorem ac [Fintype σ] (Y : Matrix σ σ A) : ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) (vandermondeGtDet G)) =
    ∑ r, vandermondeGtDet (Function.update G r (∑ i, ∑ j, C (Y i j) * (X j * pderiv i (G r)))) := by
  refine (detEqAlgebraMap (AddMonoidHom.mk' (fun F : MvPolynomial (ι × σ) A => ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F))
    fun a b => by simp only [map_add, mul_add, sum_add_distrib]) (by simp) (fun a b => ?_) _).trans (sum_congr rfl fun r _ => congrArg det (Matrix.ext fun j l => ?_))
  · simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, Finset.mul_sum, mul_left_comm a, mul_left_comm b]
  · by_cases e : j = r
    · subst e
      rw [updateRow_self, of_apply, of_apply, Function.update_self, AddMonoidHom.mk'_apply, Finset.sum_eq_single l]
      · simp only [map_sum, map_mul, rename_C, rename_X]
        exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => congrArg _ (congrArg _ (pderiv_rename (Prod.mk_right_injective l) i _))
      · refine fun l' _ n => sum_eq_zero fun i _ => sum_eq_zero fun i' _ => ?_
        rw [pderiv_eq_zero_of_notMem_vars fun m => ?_, mul_zero, mul_zero]
        obtain ⟨_, -, q⟩ := mem_vars_rename _ _ m
        exact n (congrArg Prod.fst q).symm
      · simp
    · rw [updateRow_ne e, of_apply, of_apply, Function.update_of_ne e]
section
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem co (F : MvPolynomial σ A) (γ : σ →₀ ℕ) : (∑ α ∈ F.support, monomial α (D (F.coeff α))).coeff γ = D (F.coeff γ) := by
  classical
  simp only [coeff_sum, coeff_monomial, sum_ite_eq']
  split_ifs with m
  · rfl
  · rw [notMem_support_iff.1 m, map_zero]
theorem supportEqUpdate : ∑ α ∈ (vandermondeGtDet G).support, monomial α (D ((vandermondeGtDet G).coeff α)) = ∑ r, vandermondeGtDet (Function.update G r (∑ α ∈ (G r).support, monomial α (D ((G r).coeff α)))) := by
  ext γ
  rw [co, coeff_sum, contDiffAtEqFderiv]
  refine (detEqAlgebraMap (AddMonoidHom.mk' D (map_add D)) D.map_one_eq_zero D.leibniz _).trans (sum_congr rfl fun r _ => ?_)
  rw [contDiffAtEqFderiv]
  refine congrArg det (Matrix.ext fun j l => ?_)
  by_cases e : j = r
  · subst e
    rw [updateRow_self, comapIffValuation_2, comapIffValuation_2, of_apply, of_apply, Function.update_self, co, AddMonoidHom.mk'_apply]
  · rw [updateRow_ne e, comapIffValuation_2, comapIffValuation_2, of_apply, of_apply, Function.update_of_ne e]
end
variable {s : ℕ} (H : Fin (s + 1) → MvPolynomial σ A)
theorem evalEqSuccAbove (β : Fin s × σ →₀ ℕ) : (eval₂ (C.comp C) (fun q : Fin (s + 1) × σ => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) (vandermondeGtDet H) :
    MvPolynomial (Fin s × σ) (MvPolynomial σ A)).coeff β = ∑ j : Fin (s + 1), ((-1) ^ (j : ℕ) * (comapIffValuation_2 (fun i => H (j.succAbove i)) β).det) • H j := by
  obtain ⟨Φ, e⟩ : ∃ Φ : MvPolynomial (Fin (s + 1) × σ) A →+* MvPolynomial (Fin s × σ) (MvPolynomial σ A),
    Φ = eval₂Hom (C.comp C) fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1 := ⟨_, rfl⟩
  have h0 : ∀ f, Φ (rename (fun i => (0, i)) f) = C f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [e]
    | add p q a b => simp only [map_add, a, b]
    | mul_X p i a => rw [map_mul, map_mul, a, map_mul]; simp [e]
  have h1 : ∀ (l : Fin s) f, Φ (rename (fun i => (l.succ, i)) f) = map C (rename (fun i => (l, i)) f) := fun l f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [e]
    | add p q a b => simp only [map_add, a, b]
    | mul_X p i a => rw [map_mul, map_mul, a, map_mul, map_mul]; simp [e]
  rw [← coe_eval₂Hom, ← e, vandermondeGtDet, Φ.map_det, det_succ_column_zero, coeff_sum]
  refine sum_congr rfl fun j _ => ?_
  have a : Φ.mapMatrix (Matrix.of fun j l => rename (fun i => (l, i)) (H j)) j 0 = C (H j) := h0 _
  have b : ((Φ.mapMatrix (Matrix.of fun j l => rename (fun i => (l, i)) (H j))).submatrix j.succAbove Fin.succ).det = map C (vandermondeGtDet fun i => H (j.succAbove i)) := by
    rw [vandermondeGtDet, RingHom.map_det]
    exact congrArg det (Matrix.ext fun _ _ => h1 _ _)
  rw [a, b, show (-1 : MvPolynomial (Fin s × σ) (MvPolynomial σ A)) ^ (j : ℕ) * C (H j) = C ((-1) ^ (j : ℕ) * H j) by simp, coeff_C_mul, coeff_map, contDiffAtEqFderiv, smul_eq_C_mul]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring
theorem countableLeIntermediateField (γ : Fin (s + 1) × σ →₀ ℕ) (r : Fin (s + 1)) : (comapIffValuation_2 H γ).det • H r = ∑ l : Fin (s + 1), (comapIffValuation_2 H γ r l * (-1) ^ (l : ℕ)) •
    ∑ j : Fin (s + 1), ((-1) ^ (j : ℕ) * (comapIffValuation_2 (fun i => H (j.succAbove i)) (detNeAlgebraMap fun i => γ.curry (l.succAbove i))).det) • H j := by
  have c : ∀ j l : Fin (s + 1), comapIffValuation_2 (fun i => H (j.succAbove i)) (detNeAlgebraMap fun i => γ.curry (l.succAbove i)) = (comapIffValuation_2 H γ).submatrix j.succAbove l.succAbove :=
    fun j l => Matrix.ext fun _ _ => by simp only [comapIffValuation_2, of_apply, curryIdentity_2, submatrix_apply]
  have a : ∀ j : Fin (s + 1), ∑ l : Fin (s + 1), comapIffValuation_2 H γ r l * (-1) ^ (l : ℕ) * ((-1) ^ (j : ℕ) * ((comapIffValuation_2 H γ).submatrix j.succAbove l.succAbove).det) =
      if r = j then (comapIffValuation_2 H γ).det else 0 := fun j => by
    have := congrFun (congrFun (mul_adjugate (comapIffValuation_2 H γ)) r) j
    rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [← this]
    exact sum_congr rfl fun l _ => by rw [adjugate_fin_succ_eq_det_submatrix]; ring
  simp only [c, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul, a, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
end ProjectiveVarieties.MvPowerSeriesMonomialCondition
