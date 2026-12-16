module
public import P.ThetaIntegralModels.UniformCechExactness.BaseChange
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.UniformCechExactness.DecomposeLinearEquivMemGradeByIffTheory

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem injectiveInProof_56 : Function.Injective (toFunMapZero ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [toFunMapZero] using congrFun h i

theorem valueNonneg_242 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvPolynomialInProof_123 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem fIdentity_18 [Finite ι] (f : addMonoidAlgebra_2 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvPolynomialInProof_123 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ injectiveInProof_56 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [toFunMapZero, hf a ha i]

theorem addMemCoeff {b a : ι → ℤ} {f : addMonoidAlgebra_2 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem mvPolynomialEqAddMonoidAlgebra (d : ι →₀ ℕ) (r : B) :
    mvPolynomialInProof_123 ι B (monomial d r) = AddMonoidAlgebra.single (toFunMapZero ι d) r := by
  simp only [mvPolynomialInProof_123, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def submoduleInProof_462 (J : Finset ι) : Submodule B (addMonoidAlgebra_2 ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem submoduleIff_47 {J : Finset ι} {f : addMonoidAlgebra_2 ι B} :
    f ∈ submoduleInProof_462 J ↔ RenamingDisjointCondition J f := by
  simp [submoduleInProof_462, AddMonoidAlgebra.mem_supported, Set.subset_def, RenamingDisjointCondition]

theorem aIdentity_60 (J : Finset ι) (p : MvPolynomial ι B) :
    RenamingDisjointCondition J (mvPolynomialInProof_123 ι B p) :=
  fun _ ha i _ => valueNonneg_242 ha i

theorem addMonoidAlgebraSingle_5 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    RenamingDisjointCondition J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem addMonoidAlgebraSingle_6 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : addMonoidAlgebra_2 ι B} (hf : RenamingDisjointCondition J f) : RenamingDisjointCondition J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (addMemCoeff ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def arithmeticAbelianHeights_159 (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem valueNonneg_195 {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-arithmeticAbelianHeights_159 J N) i :=
  fun i hi => by simp [arithmeticAbelianHeights_159, hi]

omit [DecidableEq ι] in
theorem coeffLeN_3 [Finite ι] (f : addMonoidAlgebra_2 ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem fEqAddMonoidAlgebra [Finite ι] {J : Finset ι} {f : addMonoidAlgebra_2 ι B}
    (hf : RenamingDisjointCondition J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-arithmeticAbelianHeights_159 J N) 1 * mvPolynomialInProof_123 ι B p := by
  have houseNonneg : ∀ a ∈ (AddMonoidAlgebra.single (arithmeticAbelianHeights_159 J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := addMemCoeff ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, arithmeticAbelianHeights_159, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [arithmeticAbelianHeights_159, hi] using this
  obtain ⟨p, hp⟩ := fIdentity_18 _ houseNonneg
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem mvPolynomialEqAddMonoidAlgebra_2 [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → addMonoidAlgebra_2 ι B)
    (hvImpl : ∀ l, RenamingDisjointCondition J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-arithmeticAbelianHeights_159 J N) (1 : B) • (mvPolynomialInProof_123 ι B ∘ p) := by
  choose N hN using fun l => coeffLeN_3 (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => fEqAddMonoidAlgebra (hvImpl l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def toFunMapZero_3 : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev submoduleInProof_621 (m : ℤ) : Submodule B (addMonoidAlgebra_2 ι B) :=
  AddMonoidAlgebra.gradeBy B (toFunMapZero_3 (ι := ι)) m

theorem submoduleIff_54 {m : ℤ} {f : addMonoidAlgebra_2 ι B} :
    CoeffSupportCondition_2 m f ↔ f ∈ submoduleInProof_621 m := by
  simp [CoeffSupportCondition_2, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, toFunMapZero_3]

def submoduleSubtype (m : ℤ) : addMonoidAlgebra_2 ι B →ₗ[B] addMonoidAlgebra_2 ι B :=
  (submoduleInProof_621 m).subtype ∘ₗ DirectSum.component B ℤ (fun i => submoduleInProof_621 (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (submoduleInProof_621 (ι := ι) (B := B))).toLinearMap

theorem submoduleSubtypeEqDirectSum (m : ℤ) (f : addMonoidAlgebra_2 ι B) :
    submoduleSubtype m f =
      (DirectSum.decompose (submoduleInProof_621 (ι := ι) (B := B)) f m : addMonoidAlgebra_2 ι B) :=
  rfl

theorem submoduleSubtypeMemSubmodule (m : ℤ) (f : addMonoidAlgebra_2 ι B) : submoduleSubtype m f ∈ submoduleInProof_621 m := by
  rw [submoduleSubtypeEqDirectSum]
  exact SetLike.coe_mem _

theorem submoduleSubtypeEqF {m : ℤ} {f : addMonoidAlgebra_2 ι B} (h : f ∈ submoduleInProof_621 m) :
    submoduleSubtype m f = f := by
  rw [submoduleSubtypeEqDirectSum, DirectSum.decompose_of_mem_same _ h]

theorem submoduleSubtypeIdentity {n m : ℤ} {a : addMonoidAlgebra_2 ι B} (f : addMonoidAlgebra_2 ι B)
    (ha : a ∈ submoduleInProof_621 n) : submoduleSubtype (n + m) (a * f) = a * submoduleSubtype m f := by
  rw [submoduleSubtypeEqDirectSum, submoduleSubtypeEqDirectSum,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem submoduleSubtype_2 {J : Finset ι} (m : ℤ) {f : addMonoidAlgebra_2 ι B} (hf : RenamingDisjointCondition J f) :
    RenamingDisjointCondition J (submoduleSubtype m f) := by
  have key : submoduleInProof_462 J ≤ (submoduleInProof_462 J).comap (submoduleSubtype (B := B) m) := by
    conv_lhs => rw [submoduleInProof_462, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ submoduleInProof_621 (toFunMapZero_3 a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : toFunMapZero_3 a = m
    · subst h
      rw [submoduleSubtypeEqF hs]
      exact submoduleIff_47.2 (addMonoidAlgebraSingle_5 ha 1)
    · rw [submoduleSubtypeEqDirectSum, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact submoduleIff_47.1 (key (submoduleIff_47.2 hf))

theorem mvPolynomialMemSubmodule_7 {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : mvPolynomialInProof_123 ι B p ∈ submoduleInProof_621 n := by
  classical
  rw [← submoduleIff_54]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [toFunMapZero]

end Grading

end Arithmetic.AbelianHeights.UniformCechExactness.DecomposeLinearEquivMemGradeByIffTheory
