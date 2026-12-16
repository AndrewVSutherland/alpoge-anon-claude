import P.ShafarevichVarieties.AlternantForms.Tangent2

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.B2Impl
open MvPolynomial
variable {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin N) (Fin N) A) (F : LieSubmoduleSubmoduleCondition_2 s N A)
theorem ackMembership : aevalInProof 1 F = F := by
  have : (fun q => ∑ j, C ((1 : Matrix (Fin N) (Fin N) A) q.2 j) * X (q.1, j) : elimInr s N → LieSubmoduleSubmoduleCondition_2 s N A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [aevalInProof, this, aeval_X_left_apply]
theorem mul : aevalInProof h (aevalInProof g F) = aevalInProof (g * h) F := by
  rw [aevalInProof, aevalInProof, aevalInProof, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem comapIffValuation_2 (a : A) : aevalInProof g (C a * F) = C a * aevalInProof g F := by rw [aevalInProof, aevalInProof, map_mul, algHom_C, algebraMap_eq]
theorem sumIff_7 {α : elimInr s N →₀ ℕ} : α ∈ elimInr_3 s N d ↔ ∀ l, ∑ i, α (l, i) = d := by
  rw [elimInr_3, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  refine and_iff_right_of_imp fun e => ⟨?_, Finset.subset_univ _⟩
  rw [Fintype.sum_prod_type]
  simp [e]
def wt (l : Fin (s + 1)) (q : elimInr s N) : ℕ := if q.1 = l then 1 else 0
theorem finsuppEqSum (l : Fin (s + 1)) (α : elimInr s N →₀ ℕ) : Finsupp.weight (wt l) α = ∑ i, α (l, i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype α (fun i c => c • wt l i) fun _ => zero_smul _ _, Fintype.sum_prod_type, Finset.sum_comm]
  simp [wt]
variable {F} in
theorem isWeightedHomogeneousIff_2 : SupportElimInrCondition d F ↔ ∀ l, F.IsWeightedHomogeneous (wt l) d :=
  ⟨fun H l α n => (finsuppEqSum l α).trans (sumIff_7.1 (H (mem_support_iff.2 n)) l), fun H α n => sumIff_7.2 fun l => (finsuppEqSum l α).symm.trans (H l (mem_support_iff.1 n))⟩
variable {F} in
theorem supportLeUniv (H : SupportElimInrCondition d F) : F.IsHomogeneous ((s + 1) * d) := fun α n => by
  have := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (H (mem_support_iff.2 n))).1).1
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one α).symm.trans ((Finsupp.degree_eq_sum α).trans this)
theorem hom (H : SupportElimInrCondition d F) : SupportElimInrCondition d (aevalInProof g F) := isWeightedHomogeneousIff_2.2 fun l => by
  rw [aevalInProof, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun α n => ?_
  rw [← isWeightedHomogeneousIff_2.1 H l (mem_support_iff.1 n), Finsupp.weight_apply]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun q _ => IsWeightedHomogeneous.pow
    (IsWeightedHomogeneous.sum _ _ (wt l q) fun j _ => IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X A (wt l) (q.1, j)) _) _) _
theorem linearIndependentGtSubmodule (a : A) (H : F.IsHomogeneous d) : aevalInProof (a • g) F = C (a ^ d) * aevalInProof g F := by
  have e : ∀ q : elimInr s N, ∑ j, C ((a • g) q.2 j) * X (q.1, j) = C a * ∑ j, C (g q.2 j) * (X (q.1, j) : LieSubmoduleSubmoduleCondition_2 s N A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [aevalInProof, aevalInProof, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem evalEqCons (H : F.IsHomogeneous d) : instMulActionInProof 1 F = C (d : A) * F := by
  have := H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type, nsmul_eq_mul] at this
  rw [map_natCast, ← this, instMulActionInProof]
  simp [Matrix.one_apply, apply_ite C]
theorem prodGt (x : elimInr_3 s N d → A) (α : elimInr_3 s N d) : (elimInrMonomial x).coeff α.1 = x α := by
  rw [elimInrMonomial, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right fun e => o (Subtype.ext e)]) (by simp), coeff_monomial, ite_eq_left rfl]
theorem memSupportIffCoeffSum (x : elimInr_3 s N d → A) : SupportElimInrCondition d (elimInrMonomial x) := fun α n => by_contra fun o => mem_support_iff.1 n (by
  rw [elimInrMonomial, coeff_sum]
  exact Finset.sum_eq_zero fun β _ => by rw [coeff_monomial, ite_eq_right fun e : β.1 = α => o (e ▸ β.2)])
theorem isHomogeneousIdentity (H : SupportElimInrCondition d F) : elimInrMonomial (fun α : elimInr_3 s N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun α => by
  by_cases o : α ∈ elimInr_3 s N d
  · exact prodGt _ ⟨α, o⟩
  · have p : α ∉ (elimInrMonomial fun α : elimInr_3 s N d => F.coeff α.1).support := Finset.notMem_mono (memSupportIffCoeffSum fun α : elimInr_3 s N d => F.coeff α.1) o
    have q : α ∉ F.support := Finset.notMem_mono H o
    rw [notMem_support_iff.1 p, notMem_support_iff.1 q]
theorem differentialEqAevalAeval {δ δ₀ : LieSubmoduleSubmoduleCondition_2 s N A → LieSubmoduleSubmoduleCondition_2 s N A} (y : elimInr s N → LieSubmoduleSubmoduleCondition_2 s N A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have e : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : LieSubmoduleSubmoduleCondition_2 s N A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, e, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem evalLeUniv (l : Fin (s + 1)) (j : Fin N) : pderiv (l, j) (aevalInProof g F) = ∑ i, C (g i j) * aevalInProof g (pderiv (l, i) F) := by
  refine (differentialEqAevalAeval F (δ := pderiv (l, j)) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l' _ o => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg (· * aevalInProof g (pderiv (l, i) F)) (show pderiv (l, j) (∑ b, C (g i b) * X (l, b) : LieSubmoduleSubmoduleCondition_2 s N A) = C (g i j) from ?_)
    rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.snd e), mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
  · rw [map_sum, Finset.sum_eq_zero fun b _ => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.fst e), mul_zero], zero_mul]
theorem aevalEquivEqMinpoly (f : A →+* B) : map f (aevalInProof g F) = aevalInProof (g.map f) (map f F) := by
  rw [aevalInProof, aevalInProof, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem pderivIdentity_3 (f : A →+* B) : map f (instMulActionInProof Y F) = instMulActionInProof (Y.map f) (map f F) := by
  simp only [instMulActionInProof, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem pderivIdentity (f : A →+* B) (I : Fin N × Fin N → elimInr s N →₀ ℕ) : matrixInProof_85 I (map f F) = (matrixInProof_85 I F).map f := Matrix.ext fun q r => by
  simp only [matrixInProof_85, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_sum, map_mul, map_X, pderiv_map]
theorem evalIdentity_164 (f : A →+* B) (φ : MvPolynomial (elimInr s N →₀ ℕ) ℤ) : mvPolynomialElimInr_2 (map f F) φ = f (mvPolynomialElimInr_2 F φ) := by
  rw [mvPolynomialElimInr_2, mvPolynomialElimInr_2, map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem co (I : Fin N × Fin N → elimInr s N →₀ ℕ) (q : Fin N × Fin N) : (instMulActionInProof Y F).coeff (I q) = ∑ r, matrixInProof_85 I F q r * Y r.1 r.2 := by
  simp only [instMulActionInProof, matrixInProof_85, Matrix.of_apply, Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _), Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
theorem intermediateFieldGt (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : elimInr s N →₀ ℕ) : (aevalInProof g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := aevalEquivEqMinpoly (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show aevalInProof g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : instMulActionInProof Y (aevalInProof g F) = ∑ l, ∑ i, ∑ b, C ((g * Y) i b) * (X (l, b) * aevalInProof g (pderiv (l, i) F)) := Finset.sum_congr rfl fun l _ => by
  simp only [evalLeUniv, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X (l, b) * aevalInProof g (pderiv (l, i) F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
theorem caImpl : aevalInProof g (instMulActionInProof Y F) = ∑ l, ∑ i, ∑ b, C ((Y * g) i b) * (X (l, b) * aevalInProof g (pderiv (l, i) F)) := by
  simp only [aevalInProof, instMulActionInProof, map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem supportEqUpdate (α : elimInr s N →₀ ℕ) : (supportMonomial_4 D F).coeff α = D (F.coeff α) := by
  rw [supportMonomial_4, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, ite_eq_left rfl]
theorem coeffIdentity (p q : LieSubmoduleSubmoduleCondition_2 s N A) (α : elimInr s N →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem aevalEqPolynomial {Δ : LieSubmoduleSubmoduleCondition_2 s N A → LieSubmoduleSubmoduleCondition_2 s N A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (aevalInProof g F) = aevalInProof g (Δ F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * aevalInProof g (pderiv (l, i) F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [coeffIdentity, H, H, H, coeffIdentity, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [coeffIdentity, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have finsuppAntidiagIffDegree : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (finsuppAntidiagIffDegree _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := finsuppAntidiagIffDegree 0
  refine (differentialEqAevalAeval F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [show Δ (∑ j, C (g i j) * X (l, j)) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
theorem all : AevalCondition_4 := fun _ _ _ _ F =>
  ⟨ackMembership F, fun g h => mul g h F, fun a g => comapIffValuation_2 g F a, fun _ H => ⟨fun g => hom g F H, fun a g => linearIndependentGtSubmodule g F a (supportLeUniv H), evalEqCons F (supportLeUniv H), isHomogeneousIdentity F H⟩, fun _ x => ⟨memSupportIffCoeffSum x, prodGt x⟩,
    fun _ _ f => ⟨fun g => aevalEquivEqMinpoly g F f, fun Y => pderivIdentity_3 Y F f, pderivIdentity F f, evalIdentity_164 F f, fun _ H => (support_map_subset f F).trans H⟩, fun Y => co Y F,
    fun g Y => by rw [ac, caImpl, Units.inv_mul_cancel_right], fun S g => intermediateFieldGt g F S, fun _ _ _ D => ⟨supportEqUpdate F D, fun _ H α n => H (mem_support_iff.2 fun e => mem_support_iff.1 n (by rw [supportEqUpdate, e, map_zero])),
      fun g => aevalEqPolynomial g F D fun p => supportEqUpdate p D, fun g => by rw [aevalEqPolynomial g.val F D fun p => supportEqUpdate p D, ac, Units.mul_inv_cancel_left]; rfl⟩⟩
end ProjectiveVarieties.B2Impl
