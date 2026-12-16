module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
public import P.AbcPolynomialMethod.ArtinHasseExponentials.SaturationNatDegreeSmulLe

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev subalgebraMvPolynomial (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem mvPolynomialMembership_33 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ subalgebraMvPolynomial K y :=
  (supported_eq_range_rename _).ge ((AlgHom.mem_range _).2 ⟨X ⟨u, h⟩, rename_X _ _⟩)

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (subalgebraMvPolynomial K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolynomialMembership_33 h⟩

variable (K) in
def ε (y : σ) : Polynomial (subalgebraMvPolynomial K y) →ₐ[subalgebraMvPolynomial K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem polynomialIdentity_63 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem polynomialIdentity_86 {u : σ} (h : u ≠ y) :
    θ K y (X u) = Polynomial.C ⟨X u, mvPolynomialMembership_33 h⟩ := by simp [θ, h]

theorem polynomialIdentity_34 (a : subalgebraMvPolynomial K y) : θ K y a = Polynomial.C a := by
  let ι : MvPolynomial {u // u ≠ y} K →ₐ[K] subalgebraMvPolynomial K y := (rename Subtype.val).codRestrict _
    fun b => (supported_eq_range_rename _).ge (AlgHom.mem_range_self _ b)
  have key : (θ K y).comp (rename Subtype.val) = Polynomial.CAlgHom.comp ι := algHom_ext fun u => by
    rw [AlgHom.comp_apply, rename_X, polynomialIdentity_86 u.2]
    exact congrArg Polynomial.C (Subtype.ext (rename_X _ _).symm)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 ((supported_eq_range_rename _).le a.2)
  obtain rfl : ι b = a := Subtype.ext hb
  exact DFunLike.congr_fun key b

omit [DecidableEq σ] in
theorem polynomialIdentity_31 : ε K y Polynomial.X = X y := by simp [ε]

omit [DecidableEq σ] in
theorem polynomialEqA (a : subalgebraMvPolynomial K y) : ε K y (Polynomial.C a) = a := by simp [ε]

theorem qIdentity_3 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  refine DFunLike.congr_fun (f := ((ε K y).restrictScalars K).comp (θ K y)) (g := AlgHom.id K _)
    (algHom_ext fun u => ?_) Q
  by_cases h : u = y
  · subst h; exact (congrArg (ε K u) polynomialIdentity_63).trans polynomialIdentity_31
  · exact (congrArg (ε K y) (polynomialIdentity_86 h)).trans (polynomialEqA _)

theorem fIdentity_8 (f : Polynomial (subalgebraMvPolynomial K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on with
  | C a => rw [polynomialEqA, polynomialIdentity_34]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, polynomialIdentity_31, polynomialIdentity_63]

theorem pderivEqPolynomial_4 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.derivative_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P u hP =>
    by_cases h : u = y
    · subst h; simp [hP, Polynomial.derivative_mul, polynomialIdentity_63]; ring
    · simp [hP, Polynomial.derivative_mul, polynomialIdentity_86 h, pderiv_X_of_ne h, mul_comm]

theorem monomialMembership_2 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ subalgebraMvPolynomial K y := by
  refine mem_supported.2 fun u hu => ?_
  obtain ⟨d, hd, hu⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem monomialEqPolynomial_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomialMembership_2 a c⟩ := by
  refine (congrArg (θ K y) ?_).trans (fIdentity_8 _)
  rw [ε, Polynomial.aeval_monomial, X_pow_eq_monomial]
  show monomial a c = monomial (a.erase y) c * monomial (Finsupp.single y (a y)) 1
  rw [monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem finsuppEqMul (v : elimInr dep) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomialMemDep_3 {a : ProjectiveVarietiesCondition dep} {γ : ℝ} (h : asIdealEqP p ω a = γ) (c : K) :
    monomial a c ∈ submoduleDep_2 p dep K ω γ := by
  classical
  exact depIffSupport_2.2 fun b hb => by
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb); exact h

omit [DecidableEq ι] in
theorem prodMemSubmoduleDep_5 {κ : Type} (s : Finset κ) {f : κ → idealMvPowerSeries K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDep_2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ submoduleDep_2 p dep K ω (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact monomialMemDep_3 (a := 0) (map_zero _) 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact mulMemDep_3 (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [DecidableEq ι] in
theorem detMemSubmoduleDep {n : ℕ} {M : Matrix (Fin n) (Fin n) (idealMvPowerSeries K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ submoduleDep_2 p dep K ω (r i - c k)) : M.det ∈ submoduleDep_2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := prodMemSubmoduleDep_5 Finset.univ fun i _ => h (s i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp s r, ← Finset.sum_sub_distrib] at hs
  rw [Units.smul_def]; exact zsmul_mem hs _

theorem coeffMemSubmoduleDep_3 {y : elimInr dep} {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (γ - k * (ω y.1.1 * natDegreeBound p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomialEqPolynomial_2, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomialMemDep_3 ?_ _
    rw [eq_sub_iff_add_eq, ← hk, ← finsuppEqMul, ← mLeAdd, Finsupp.erase_add_single]
    exact depIffSupport_2.1 h a ha
  · exact zero_mem _
end degree

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
