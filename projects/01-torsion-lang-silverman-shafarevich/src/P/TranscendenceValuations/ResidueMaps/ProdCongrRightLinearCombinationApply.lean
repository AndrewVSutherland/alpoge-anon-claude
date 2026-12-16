import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.algebraMapInProof_160
open Equiv Set Filter

section ring
variable {A A' S I Λ ρ ν : Type} [CommRing A] [CommRing A'] [CommRing S] [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ]
  [Fintype ρ] [DecidableEq ρ] [Fintype ν]

def auxTerm (B : ρ → ν → A) (J : ρ → ν) : A := (Matrix.of fun x y => B x (J y)).det
def permSign (B : ρ → ν → A) (J : Λ × ρ → ν) : A := ∏ l, auxTerm B fun y => J (l, y)
def mvPolynomialPolynomial_3 (π : Λ → Perm ρ) : ℤ := ∏ l, (Perm.sign (π l) : ℤ)
def evalEqCoeff_2 (a : (Λ × ρ → ν) → A) : (Λ × ρ → ν) → A := ∑ π : Λ → Perm ρ, mvPolynomialPolynomial_3 π • fun J => a (J ∘ prodCongrRight π)
def inrGtEqMatrix (f : I → ν → A) (J : I → ν) : A := ∏ i, f i (J i)
def ad (u : (ρ → ν) → A) (J₀ : ρ → ν) (i : ρ) (j : ν) : A := u (Function.update J₀ i j)
def rel (u : (ρ → ν) → A) (s : (Λ × ρ → ν) → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) : A :=
  s J * ∏ _l : Λ, ∏ _x : ρ, u J₀ - s (J₀ ∘ Prod.snd) * permSign (ad u J₀) J
def uniformBounds_27 (u : (ρ → ν) → A) (e : ν → A) (J₀ : ρ → ν) (j : ν) : A := e j * u J₀ - ∑ i, e (J₀ i) * ad u J₀ i j

theorem permProdCongrRight_2 (a : (Λ × ρ → ν) → A) (J : Λ × ρ → ν) : evalEqCoeff_2 a J = ∑ π : Λ → Perm ρ, (mvPolynomialPolynomial_3 π : A) * a (J ∘ prodCongrRight π) := by
  rw [evalEqCoeff_2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun π _ => zsmul_eq_mul _ _

variable (f : A →+* A')
theorem mapDetCompApplyGt (B : ρ → ν → A) (J : ρ → ν) : f (auxTerm B J) = auxTerm (fun x j => f (B x j)) J := f.map_det _
theorem compApplyMapSumEq (a : (Λ × ρ → ν) → A) : f ∘ evalEqCoeff_2 a = evalEqCoeff_2 (f ∘ a) := funext fun J => by
  simp only [Function.comp_apply, permProdCongrRight_2, map_sum, map_mul, map_intCast]
theorem isRelPrimeAlgebraMap (u : (ρ → ν) → A) (s : (Λ × ρ → ν) → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    f (rel u s J₀ J) = rel (f ∘ u) (f ∘ s) J₀ J := by
  simp only [rel, permSign, map_sub, map_mul, map_prod, mapDetCompApplyGt]
  rfl
theorem mapSubMapMulEq_2 (u : (ρ → ν) → A) (e : ν → A) (J₀ : ρ → ν) (j : ν) : f (uniformBounds_27 u e J₀ j) = uniformBounds_27 (f ∘ u) (f ∘ e) J₀ j := by
  simp only [uniformBounds_27, map_sub, map_mul, map_sum]
  rfl

theorem detPerm (Y : Λ → Matrix ρ ρ A) : ∏ l, (Y l).det = ∑ π : Λ → Perm ρ, (mvPolynomialPolynomial_3 π : A) * ∏ p : Λ × ρ, Y p.1 (π p.1 p.2) p.2 := by
  simp only [Matrix.det_apply']
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, mvPolynomialPolynomial_3, Int.cast_prod]

theorem prodIdentity_155 (g : Λ × ρ → ν → A) (J : Λ × ρ → ν) : evalEqCoeff_2 (inrGtEqMatrix g) J = ∏ l, auxTerm (fun x => g (l, x)) fun y => J (l, y) := by
  rw [permProdCongrRight_2]
  refine (detPerm fun l => (Matrix.of fun x y => g (l, x) (J (l, y))).transpose).symm.trans ?_
  simp only [Matrix.det_transpose]
  rfl

theorem sumEqDet_4 (γ : Matrix ρ ρ A) (B : ρ → ν → A) (J : ρ → ν) : auxTerm (fun x => ∑ z, γ x z • B z) J = γ.det * auxTerm B J := by
  rw [auxTerm, auxTerm, ← Matrix.det_mul]
  congr 1
  ext x y
  simp [Matrix.mul_apply]

theorem detEqUpdate (B : ρ → ν → A) (J₀ : ρ → ν) (x : ρ) (j : ν) : ∑ i, B x (J₀ i) * ad (auxTerm B) J₀ i j = auxTerm B J₀ * B x j := by
  have e : ∀ i, ad (auxTerm B) J₀ i j = Matrix.cramer (Matrix.of fun x y => B x (J₀ y)) (fun x => B x j) i := fun i => by
    rw [Matrix.cramer_apply, ad, auxTerm]
    congr 1
    ext x y
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  simp only [e]
  exact congrFun (Matrix.mulVec_cramer (Matrix.of fun x y => B x (J₀ y)) fun x => B x j) x

theorem matrixMembership_25 (μ : A) (B : ρ → ν → A) (J₀ J : ρ → ν) :
    auxTerm B J₀ * auxTerm (ad (fun J => μ * auxTerm B J) J₀) J = auxTerm B J * ∏ _x : ρ, μ * auxTerm B J₀ := by
  rw [Finset.prod_const, Finset.card_univ, mul_comm (auxTerm B J)]
  refine (Matrix.det_mul _ _).symm.trans ((congrArg Matrix.det ?_).trans (Matrix.det_smul _ _))
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc, ← detEqUpdate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, ad]
  ring

theorem relEqZero_3 (μ c : A) (B : ρ → ν → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    rel (fun J => μ * auxTerm B J) (fun J => c * permSign B J) J₀ J = 0 := by
  rw [rel, mul_assoc, mul_assoc, ← mul_sub, permSign, permSign, permSign, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine mul_eq_zero_of_right _ (sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => (matrixMembership_25 μ B J₀ _).symm))

theorem mulEqZero_43 (μ : A) (B : ρ → ν → A) {e : ν → A} (h : e ∈ Submodule.span A (range B)) (J₀ : ρ → ν) (j : ν) :
    uniformBounds_27 (fun J => μ * auxTerm B J) e J₀ j = 0 := by
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x, rfl⟩ := m
    have e := detEqUpdate B J₀ x j
    simp only [uniformBounds_27, ad, mul_left_comm _ μ, ← Finset.mul_sum] at e ⊢
    rw [e]
    ring
  | zero => simp [uniformBounds_27]
  | add a b _ _ p q =>
    simp only [uniformBounds_27, Pi.add_apply, add_mul, Finset.sum_add_distrib] at p q ⊢
    linear_combination p + q
  | smul c a _ p =>
    simp only [uniformBounds_27, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at p ⊢
    linear_combination c * p

section hom
open MvPolynomial
variable {σ G : Type} [AddCommMonoid G] {w : σ → G} {d d' : G} {u : (ρ → ν) → MvPolynomial σ A}

theorem relIsWeightedHomogeneous {s : (Λ × ρ → ν) → MvPolynomial σ A} (hu : ∀ J, (u J).IsWeightedHomogeneous w d)
    (hs : ∀ J, (s J).IsWeightedHomogeneous w d') (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    (rel u s J₀ J).IsWeightedHomogeneous w (d' + ∑ _l : Λ, ∑ _x : ρ, d) := by
  refine ((hs _).mul (.prod _ _ _ fun _ _ => .prod _ _ _ fun _ _ => hu _)).sub ((hs _).mul (.prod _ _ _ fun l _ => ?_))
  rw [auxTerm, Matrix.det_apply']
  refine .sum _ _ _ fun π _ => ?_
  rw [← map_intCast (C : A →+* MvPolynomial σ A)]
  exact .C_mul (.prod _ _ _ fun _ _ => hu _) _

theorem isWeightedHomogeneous_28 (hu : ∀ J, (u J).IsWeightedHomogeneous w d) (e : ν → A) (J₀ : ρ → ν) (j : ν) :
    (uniformBounds_27 u (C ∘ e) J₀ j).IsWeightedHomogeneous w d :=
  ((hu _).C_mul _).sub (.sum _ _ _ fun _ _ => (hu _).C_mul _)
end hom

variable (A) in
def toFunMapAdd_32 : ((Λ × ρ → ν) → A) →ₗ[A] (Λ × ρ → ν) → A where
  toFun := evalEqCoeff_2
  map_add' a b := funext fun J => by simp only [permProdCongrRight_2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := funext fun J => by
    simp only [permProdCongrRight_2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm c]

variable [Algebra A S]
variable (A) in
def ev (X : I → ν → S) : ((I → ν) → A) →ₗ[A] S := Fintype.linearCombination A (inrGtEqMatrix X)

theorem depIdentity_2 (X : I → ν → S) (a : (I → ν) → A) : ev A X a = ∑ J, a J • inrGtEqMatrix X J := Fintype.linearCombination_apply _ _ _

theorem sumIdentity_593 (X : I → ν → S) (g : I → ν → A) : ev A X (inrGtEqMatrix g) = ∏ i, ∑ j, g i j • X i j := by
  rw [depIdentity_2, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [inrGtEqMatrix, Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

theorem depIdentitySumEquivGt (X : I → ν → S) (a : (I → ν) → A) (e : I ≃ I) : ev A X (fun J => a (J ∘ e)) = ev A (X ∘ e) a := by
  rw [depIdentity_2, depIdentity_2]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ν)) _ _ fun J => ?_
  exact congrArg (a (J ∘ e) • ·) (e.prod_comp fun i => X i (J i)).symm

theorem permProdCongrRight (X : Λ × ρ → ν → S) (a : (Λ × ρ → ν) → A) :
    ev A X (evalEqCoeff_2 a) = ∑ π : Λ → Perm ρ, mvPolynomialPolynomial_3 π • ev A (X ∘ prodCongrRight π) a := by
  simp only [evalEqCoeff_2, map_sum, map_zsmul, depIdentitySumEquivGt]

theorem permSignEqMatrix (X : Λ × ρ → ν → S) (B : ρ → ν → A) :
    ev A X (permSign B) = ∏ l, (Matrix.of fun a b => ∑ j, B b j • X (l, a) j).det := by
  have e : permSign B = evalEqCoeff_2 (inrGtEqMatrix fun p : Λ × ρ => B p.2) := funext fun J => (prodIdentity_155 (fun p : Λ × ρ => B p.2) J).symm
  rw [e, permProdCongrRight, detPerm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [sumIdentity_593, zsmul_eq_mul]
  rfl

theorem homogeneousSubmoduleEqPow {S' : Type} [CommRing S'] [Algebra A S'] (α : S →ₐ[A] S') (X : I → ν → S) (a : (I → ν) → A) :
    α (ev A X a) = ev A (fun i j => α (X i j)) a := by
  simp only [depIdentity_2, map_sum, map_smul, inrGtEqMatrix, map_prod]

theorem sumEqG {R : Type} [CommRing R] [Algebra A R] (ψ : ν → R) (ι : I → R →ₐ[A] S) {g : S}
    (h : g ∈ ∏ i, (Submodule.span A (range ψ)).map (ι i).toLinearMap) : ∃ a, g = ev A (fun i j => ι i (ψ j)) a := by
  simp only [Submodule.map_span, Submodule.prod_span] at h
  have l := Submodule.span_mono (R := A) (t := range (inrGtEqMatrix fun i j => ι i (ψ j))) (fun x m => by
    obtain ⟨v, hvImpl, rfl⟩ := (Set.mem_fintype_prod _ x).1 m
    choose y hy e using hvImpl
    choose J hJImpl using hy
    exact ⟨J, Finset.prod_congr rfl fun i _ => (congrArg (ι i) (hJImpl i)).trans (e i)⟩) h
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 l
  exact ⟨a, e.symm.trans (depIdentity_2 _ a).symm⟩
end ring

variable {κ S Λ ρ ν : Type} [Field κ] [Fintype Λ] [DecidableEq Λ] [Fintype ρ] [DecidableEq ρ] [Fintype ν]

theorem injectiveLinearCombination [AddCommGroup S] [Module κ S] {P : ν → S} (li : LinearIndependent κ P) :
    Function.Injective (Fintype.linearCombination κ P) := (injective_iff_map_eq_zero _).2 fun a h =>
  funext (Fintype.linearIndependent_iff.1 li a ((Fintype.linearCombination_apply κ P a).symm.trans h))

theorem sumIdentity_753 {V : Type} [AddCommGroup S] [Module κ S] [AddCommGroup V] [Module κ V] (f : V →ₗ[κ] S) (A : V →ₗ[κ] V)
    (inj : Function.Injective f) {M : Submodule κ S} (fg : M.FG) : ∃ (n : ℕ) (w : Fin n → V), LinearIndependent κ (f ∘ w) ∧
      (∀ i, ∃ a, f a ∈ M ∧ A a = w i) ∧ ∀ a, f a ∈ M → ∃ T : Fin n → κ, ∑ i, T i • w i = A a := by
  have := Module.Finite.iff_fg.2 fg
  have f1 : (M.comap f).FG := Submodule.fg_of_fg_map_injective _ inj
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ M)))
  have : Module.Finite κ (Submodule.span κ ((M.comap f).map A : Set V)) := by
    rw [Submodule.span_eq]
    exact Module.Finite.iff_fg.2 (f1.map _)
  obtain ⟨w, hw, sp, l⟩ := Submodule.exists_fun_fin_finrank_span_eq κ ((M.comap f).map A : Set V)
  exact ⟨_, w, l.map' _ (LinearMap.ker_eq_bot.2 inj), hw, fun a m =>
    (Submodule.mem_span_range_iff_exists_fun κ).1 (sp.ge (Submodule.subset_span ⟨a, m, rfl⟩))⟩

theorem valueNeZero_267 {B : ρ → ν → κ} (h : LinearIndependent κ B) : ∃ J, auxTerm B J ≠ 0 := by
  obtain ⟨f, hf, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq κ (range (Matrix.of B).col)
  have e : Fintype.card ρ = Module.finrank κ (Submodule.span κ (range (Matrix.of B).col)) := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact (LinearIndependent.rank_matrix (M := Matrix.of B) h).symm
  choose J hJImpl using hf
  let q := Fintype.equivFinOfCardEq e
  refine ⟨J ∘ q, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 ?_)).ne_zero⟩
  rw [← funext hJImpl] at li
  exact li.comp q q.injective

theorem sMemEval [AddCommGroup S] [Module κ S] {P : (Λ × ρ → ν) → S} (li : LinearIndependent κ P) {B : ρ → ν → κ}
    (linearIndependentInProof_56 : LinearIndependent κ B) {G M : Set S} (h1 : ∑ J, inrGtEqMatrix (fun p : Λ × ρ => B p.2) J • P J ∈ G)
    (h2 : ∀ x ∈ G, ∃ g : Λ × ρ → ν → κ, (∀ i, g i ∈ Submodule.span κ (range B)) ∧ x = ∑ J, inrGtEqMatrix g J • P J)
    (h : Submodule.span κ G ≤ Submodule.span κ {a | a ∈ Submodule.span κ G ∧ a ∈ M}) :
    ∃ (a : (Λ × ρ → ν) → κ) (c : κ), ∑ J, a J • P J ∈ M ∧ evalEqCoeff_2 a ≠ 0 ∧ evalEqCoeff_2 a = fun J => c * permSign B J := by
  have inj := injectiveLinearCombination li
  have l1 : Submodule.span κ G ≤ ((Submodule.span κ {permSign B}).comap (toFunMapAdd_32 κ)).map (Fintype.linearCombination κ P) :=
    Submodule.span_le.2 fun x m => by
      obtain ⟨g, hg, rfl⟩ := h2 x m
      choose γ hγ using fun i => (Submodule.mem_span_range_iff_exists_fun κ).1 (hg i)
      refine ⟨inrGtEqMatrix g, Submodule.mem_span_singleton.2 ⟨∏ l, (Matrix.of fun x => γ (l, x)).det, funext fun J => ?_⟩,
        Fintype.linearCombination_apply _ _ _⟩
      refine Eq.trans ?_ (prodIdentity_155 g J).symm
      rw [Pi.smul_apply, smul_eq_mul, permSign, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← sumEqDet_4]
      exact congrArg (auxTerm · _) (funext fun x => hγ (l, x))
  by_contra n
  have l2Impl : Submodule.span κ {a | a ∈ Submodule.span κ G ∧ a ∈ M} ≤ (LinearMap.ker (toFunMapAdd_32 κ)).map (Fintype.linearCombination κ P) :=
    Submodule.span_le.2 fun x m => by
      obtain ⟨a, ha, rfl⟩ := l1 m.1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨a, by_contra fun z => n ⟨a, c, (Fintype.linearCombination_apply κ P a).subst m.2, z, hc.symm⟩, rfl⟩
  obtain ⟨a, ha, e⟩ := l2Impl (h (Submodule.subset_span h1))
  obtain rfl := inj (e.trans (Fintype.linearCombination_apply _ _ _).symm)
  obtain ⟨J, hJImpl⟩ := valueNeZero_267 linearIndependentInProof_56
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hJImpl) ((prodIdentity_155 _ (J ∘ Prod.snd)).symm.trans (congrFun ha _))

variable {Q Ω R L : Type} [Field Q] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]

def polynomialIdentity {O : ValuationSubring Ω} (r : O →+* κ) (ψ : ν → R) (F : Set R) : Set (ν → κ) :=
  {x | ∃ a : ν → O, ∑ j, (a j : Ω) • ψ j ∈ F ∧ x = r ∘ a}

theorem subtypeDistinct [AddCommGroup S] [Module κ S] {O : ValuationSubring Ω} (r : O →+* κ) (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) {F : Set R}
    (hF : ∀ g ∈ F, ∃ a : ν → O, ∑ j, (a j : Ω) • ψ j = g) {B : ρ → ν → κ} (hB : ∀ x, B x ∈ polynomialIdentity r ψ F)
    (sp : polynomialIdentity r ψ F ⊆ Submodule.span κ (range B)) (linearIndependentInProof_56 : LinearIndependent κ B) (q : L → S)
    (li : LinearIndependent κ (q ∘ inrGtEqMatrix fun i j => ι i (ψ j)))
    (lc : ∀ a : (Λ × ρ → ν) → O, q (ev Ω (fun i j => ι i (ψ j)) (O.subtype ∘ a)) = ∑ J, r (a J) • q (inrGtEqMatrix (fun i j => ι i (ψ j)) J))
    (co : ∀ a, q (ev Ω (fun i j => ι i (ψ j)) a) ≠ 0 → ∀ J, a J ∈ O) {M : Set L}
    (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ T : Submodule κ S, T = Submodule.span κ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F) ∧ a = q (∏ i, ι i (g i))} →
      T ≤ Submodule.span κ {a | a ∈ T ∧ a ∈ q '' M}) :
    ∃ (a : (Λ × ρ → ν) → Ω) (a' : (Λ × ρ → ν) → O) (c : κ), ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧
      q (ev Ω (fun i j => ι i (ψ j)) (evalEqCoeff_2 a)) ≠ 0 ∧ evalEqCoeff_2 a = O.subtype ∘ a' ∧ r ∘ a' = fun J => c * permSign B J := by
  have key : ∀ a : Λ × ρ → ν → O, q (∏ i, ι i (∑ j, (a i j : Ω) • ψ j)) =
      ∑ J, inrGtEqMatrix (fun i => r ∘ a i) J • (q ∘ inrGtEqMatrix fun i j => ι i (ψ j)) J := by
    intro a
    have e : O.subtype ∘ inrGtEqMatrix a = inrGtEqMatrix fun i j => (a i j : Ω) := funext fun J => map_prod O.subtype _ _
    have e' := lc (inrGtEqMatrix a)
    rw [e, sumIdentity_593] at e'
    simp only [map_sum, map_smul]
    exact e'.trans (Finset.sum_congr rfl fun J _ => congrArg (· • _) (map_prod r _ _))
  obtain ⟨a₀, c, ⟨g, intermediateFieldInProof_7, eg⟩, n0, polynomialEqMvPolynomial⟩ := sMemEval li linearIndependentInProof_56 (by
    choose b hb evalIdentity using hB
    exact ⟨fun i => ∑ j, (b i.2 j : Ω) • ψ j, fun i => hb _, by rw [key, funext evalIdentity]⟩) (by
    rintro _ ⟨g, hg, rfl⟩
    choose a singleIdentity using fun i => hF _ (hg i)
    exact ⟨fun i => r ∘ a i, fun i => sp ⟨a i, (singleIdentity i).symm ▸ hg i, rfl⟩, by rw [← key]; simp only [singleIdentity]⟩) (h _ rfl)
  obtain ⟨a, rfl⟩ := hM g intermediateFieldInProof_7
  have z := Fintype.linearIndependent_iff.1 li
  have m := co a fun e => n0 (by rw [show a₀ = 0 from funext (z a₀ (eg.symm.trans e))]; exact map_zero (toFunMapAdd_32 κ))
  let a₁ : (Λ × ρ → ν) → O := fun J => ⟨a J, m J⟩
  have e1 : r ∘ a₁ = a₀ := injectiveLinearCombination li ((Fintype.linearCombination_apply _ _ _).trans
    (((lc a₁).symm.trans eg).trans (Fintype.linearCombination_apply _ _ _).symm))
  have e2 : evalEqCoeff_2 a = O.subtype ∘ evalEqCoeff_2 a₁ := (compApplyMapSumEq O.subtype a₁).symm
  have e3Impl : r ∘ evalEqCoeff_2 a₁ = evalEqCoeff_2 a₀ := by rw [compApplyMapSumEq, e1]
  refine ⟨a, evalEqCoeff_2 a₁, c, intermediateFieldInProof_7, fun e => n0 ?_, e2, e3Impl.trans polynomialEqMvPolynomial⟩
  rw [e2, lc] at e
  rw [← e3Impl]
  exact funext (z _ e)

theorem sumIdentity_432 [Algebra Q Ω] [Algebra Q L] [IsScalarTower Q Ω L] {X : Λ × ρ → ν → L} (li : LinearIndependent Ω (inrGtEqMatrix X))
    {M : Submodule Q L} (fg : M.FG) : ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω), LinearIndependent Q (fun i => ev Ω X (w i)) ∧
      (∀ i, ∃ a, ev Ω X a ∈ M ∧ evalEqCoeff_2 a = w i) ∧ ∀ a, ev Ω X a ∈ M → ∃ T : Fin n → Q, ∑ i, T i • w i = evalEqCoeff_2 a :=
  sumIdentity_753 ((ev Ω X).restrictScalars Q) ((toFunMapAdd_32 Ω).restrictScalars Q) (injectiveLinearCombination li) fg

theorem filterEqOne (m : ℕ) (h : 1 < m) : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ principal {p | p.Prime} ∧ ∀ᶠ p in U, p % m = 1 := by
  have : (atTop ⊓ principal {p : ℕ | p.Prime ∧ p % m = 1}).NeBot := frequently_iff_neBot.1 (frequently_atTop.2 fun n => by
    obtain ⟨p, a, b, c⟩ := Nat.exists_prime_gt_modEq_one n (k := m) (by omega)
    exact ⟨p, b.le, a, (show p % m = 1 % m from c).trans (Nat.mod_eq_of_lt h)⟩)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ principal {p : ℕ | p.Prime ∧ p % m = 1})
  exact ⟨U, hU.trans (inf_le_inf_left _ (principal_mono.2 fun _ a => a.1)),
    hU (mem_inf_of_right (mem_principal.2 fun _ a => a.2))⟩

theorem submoduleInclusion_3 (U : Ultrafilter ℕ) (κ : ℕ → Type) [∀ p, Field (κ p)] (s : ∀ p, Set (ν → κ p)) :
    ∃ (r : ℕ) (B : ∀ p, Fin r → ν → κ p), ∀ᶠ p in U, (∀ x, B p x ∈ s p) ∧ s p ⊆ Submodule.span (κ p) (range (B p)) ∧
      LinearIndependent (κ p) (B p) := by
  obtain ⟨r, hr⟩ := (Ultrafilter.eventually_exists_iff (f := U) (P := fun (r : Fin (Fintype.card ν + 1)) p =>
    ∃ B : Fin r → ν → κ p, (∀ x, B x ∈ s p) ∧ s p ⊆ Submodule.span (κ p) (range B) ∧ LinearIndependent (κ p) B)).1
    (Eventually.of_forall fun p => by
      obtain ⟨f, a, b, c⟩ := Submodule.exists_fun_fin_finrank_span_eq (κ p) (s p)
      exact ⟨⟨_, Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card _))⟩, f, a,
        fun x m => b.ge (Submodule.subset_span m), c⟩)
  exact ⟨r, fun p => Classical.epsilon _, hr.mono fun p h => Classical.epsilon_spec h⟩

open MvPolynomial in
theorem pass [Algebra Q Ω] {U : Filter ℕ} {κ : ℕ → Type} [∀ p, Field (κ p)] {O : ℕ → ValuationSubring Ω} (r : ∀ p, O p →+* κ p)
    (hr : ∀ p a, r p a = 0 → (O p).valuation a < 1) (B : ∀ p, ρ → ν → κ p) {n : ℕ → ℕ} (w : ∀ N, Fin (n N) → (Fin N × ρ → ν) → Ω)
    (T : ℕ → (Σ a, Fin (n a)) → Q) (T' : (Σ a, Fin (n a)) → Q)
    (H : ∀ (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (O p).valuation (P.eval (algebraMap Q Ω ∘ T p)) < 1) → P.eval (algebraMap Q Ω ∘ T') = 0)
    (h : ∀ N, ∀ᶠ p in U, ∃ (a : (Fin N × ρ → ν) → O p) (c : κ p), ∑ i, T p ⟨N, i⟩ • w N i = (O p).subtype ∘ a ∧
      r p ∘ a = fun J => c * permSign (B p) J) (J₀ : ρ → ν) :
    (∀ N J, rel (fun J => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) (∑ i, T' ⟨N, i⟩ • w N i) J₀ J = 0) ∧
      ∀ e : ν → Ω, (∀ᶠ p in U, ∃ e' : ν → O p, e = (O p).subtype ∘ e' ∧ r p ∘ e' ∈ Submodule.span (κ p) (range (B p))) →
        ∀ j, uniformBounds_27 (fun J => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) e J₀ j = 0 := by
  let x : ∀ N, (Fin N × ρ → ν) → MvPolynomial (Σ a, Fin (n a)) Ω := fun N J => ∑ i, C (w N i J) * X ⟨N, i⟩
  have hx : ∀ N J, (x N J).IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) (Finsupp.single N 1) := fun N J =>
    .sum _ _ _ fun i _ => (isWeightedHomogeneous_X _ _ (⟨N, i⟩ : Σ a, Fin (n a))).C_mul _
  have ex : ∀ (t : (Σ a, Fin (n a)) → Q) N, eval (algebraMap Q Ω ∘ t) ∘ x N = ∑ i, t ⟨N, i⟩ • w N i := fun t N =>
    funext fun J => by
      simp only [x, Function.comp_apply, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  have expBound_6 : ∀ t : (Σ a, Fin (n a)) → Q, (eval (algebraMap Q Ω ∘ t) ∘ fun J : ρ → ν => x 1 (J ∘ Prod.snd)) =
      fun J => (∑ i, t ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd) := fun t => funext fun J => congrFun (ex t 1) _
  have h1 : ∀ᶠ p in U, ∃ (a : (ρ → ν) → O p) (c : κ p), (fun J : ρ → ν => (∑ i, T p ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) =
      (O p).subtype ∘ a ∧ r p ∘ a = fun J => c * auxTerm (B p) J := (h 1).mono fun p ⟨a, c, e, e'⟩ =>
    ⟨fun J => a (J ∘ Prod.snd), c, funext fun J => congrFun e _, funext fun J =>
      (congrFun e' _).trans (congrArg (c * ·) (Fin.prod_univ_one _))⟩
  refine ⟨fun N J => ?_, fun e he j => ?_⟩
  · rw [← expBound_6, ← ex, ← isRelPrimeAlgebraMap]
    refine H _ _ (relIsWeightedHomogeneous (fun _ => hx 1 _) (hx N) J₀ J) ((h1.and (h N)).mono ?_)
    rintro p ⟨⟨a, c, e1, e2⟩, a', c', e3Impl, e4⟩
    rw [isRelPrimeAlgebraMap, expBound_6, ex, e1, e3Impl, ← isRelPrimeAlgebraMap]
    exact hr p _ (by rw [isRelPrimeAlgebraMap, e2, e4, relEqZero_3])
  · have eeImpl : ∀ t : (Σ a, Fin (n a)) → Ω, eval t ∘ (C ∘ e) = e := fun t => funext fun j => eval_C _
    rw [← expBound_6, ← eeImpl (algebraMap Q Ω ∘ T'), ← mapSubMapMulEq_2]
    refine H _ _ (isWeightedHomogeneous_28 (fun _ => hx 1 _) e J₀ j) ((h1.and he).mono ?_)
    rintro p ⟨⟨a, c, e1, e2⟩, e', e3Impl, e4⟩
    rw [mapSubMapMulEq_2, expBound_6, eeImpl, e1, e3Impl, ← mapSubMapMulEq_2]
    exact hr p _ (by rw [mapSubMapMulEq_2, e2, mulEqZero_43 _ _ e4])

theorem diagonalEqZero {u : (ρ → ν) → Ω} {s : (Λ × ρ → ν) → Ω} {J₀ : ρ → ν} (u0 : u J₀ ≠ 0) (s0 : s ≠ 0) (h : ∀ J, rel u s J₀ J = 0) :
    ∃ g ≠ (0 : Ω), s = g • permSign (ad u J₀) := by
  have p0 : ∏ _l : Λ, ∏ _x : ρ, u J₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => u0
  have e : s = (s (J₀ ∘ Prod.snd) / ∏ _l : Λ, ∏ _x : ρ, u J₀) • permSign (ad u J₀) := funext fun J => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p0]
    exact sub_eq_zero.1 (h J)
  exact ⟨_, fun z => s0 (by rw [e, z, zero_smul]), e⟩

theorem pEqZero {ψ : ν → R} (li : LinearIndependent Ω ψ) {A : ρ → ν → Ω} {J : ρ → ν} (h : auxTerm A J ≠ 0) :
    LinearIndependent Ω fun b => ∑ j, A b j • ψ j := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have z := Fintype.linearIndependent_iff.1 li (fun j => ∑ b, c b * A b j) (by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simpa only [Finset.smul_sum] using hc)
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h (funext fun y => z (J y)))

theorem sumMemSubmodule_5 (ψ : ν → R) {u : (ρ → ν) → Ω} {J₀ : ρ → ν} (u0 : u J₀ ≠ 0) {e : ν → Ω} (h : ∀ j, uniformBounds_27 u e J₀ j = 0) :
    ∑ j, e j • ψ j ∈ Submodule.span Ω (range fun b => ∑ j, ad u J₀ b j • ψ j) := by
  refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun i => e (J₀ i) / u J₀, ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_eq_iff u0]
  exact (sub_eq_zero.1 (h j)).symm

theorem insertDistinct_2 {r : ℕ} {ψ : Fin r → R} (li : LinearIndependent Ω ψ) {E : Submodule Ω R} (e0 : E ≠ ⊥)
    (le : E ≤ Submodule.span Ω (range ψ)) (top : IntermediateField.adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤) :
    0 < r ∧ IntermediateField.adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤ := by
  have tendstoGtAtTop : 0 < r := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [range_eq_empty, Submodule.span_empty] at le
    exact e0 (le_bot_iff.1 le))
  have key : ∀ g ∈ Submodule.span Ω (range ψ), g / ψ ⟨0, tendstoGtAtTop⟩ ∈ IntermediateField.adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} := by
    intro g hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hg
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [smul_div_assoc]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} ⟨i, _, rfl⟩)
  refine ⟨tendstoGtAtTop, top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))⟩
  rintro _ ⟨g, hg, g', hg', rfl⟩
  rw [← div_div_div_cancel_right₀ (li.ne_zero ⟨0, tendstoGtAtTop⟩) g g']
  exact div_mem (key g (le hg)) (key g' (le hg'))

end UniformBounds.algebraMapInProof_160
