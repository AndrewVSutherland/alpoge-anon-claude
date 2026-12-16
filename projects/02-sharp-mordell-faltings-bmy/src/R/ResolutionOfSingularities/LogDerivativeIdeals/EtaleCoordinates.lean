import Mathlib

namespace FunctorialResolution
namespace EtaleCoordinates_3

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]

section Coord

variable [Algebra (MvPolynomial ι k) S]

noncomputable def coordImpl (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

theorem coord_def (i : ι) :
    coordImpl k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl

end Coord

section Main

variable [Algebra (MvPolynomial ι k) S] [Algebra k S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

include ι

private theorem exists_basisKaehler :
    ∃ b : Module.Basis ι S (KaehlerDifferential k S),
      ∀ i : ι, b i = KaehlerDifferential.D k S (coordImpl k ι S i) := by
  have h : IsBaseChange S (KaehlerDifferential.map k k (MvPolynomial ι k) S) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial ι k) S
  refine ⟨(Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).map h.equiv, fun i => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, IsBaseChange.equiv_tmul, one_smul,
    KaehlerDifferential.map_D]
  rfl

noncomputable def basisKaehlerImpl : Module.Basis ι S (KaehlerDifferential k S) :=
  (exists_basisKaehler k ι S).choose

@[simp] theorem basisKaehler_applyImpl (i : ι) :
    basisKaehlerImpl k ι S i = KaehlerDifferential.D k S (coordImpl k ι S i) :=
  (exists_basisKaehler k ι S).choose_spec i

theorem freeKaehlerDifferential : Module.Free S (KaehlerDifferential k S) :=
  Module.Free.of_basis (basisKaehlerImpl k ι S)

theorem kaehlerDifferential_3 [Finite ι] : Module.Finite S (KaehlerDifferential k S) :=
  Module.Finite.of_basis (basisKaehlerImpl k ι S)

theorem finitePresentationKaehler [Finite ι] :
    Module.FinitePresentation S (KaehlerDifferential k S) := by
  have : Module.Free S (KaehlerDifferential k S) := freeKaehlerDifferential k ι S
  have : Module.Finite S (KaehlerDifferential k S) := kaehlerDifferential_3 k ι S
  apply Module.finitePresentation_of_projective

private noncomputable def partialDerivFun (i : ι) (s : S) : S :=
  (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S s) i

private theorem partialFun_map_add (i : ι) :
    ∀ x y : S, partialDerivFun k ι S i (x + y) = partialDerivFun k ι S i x + partialDerivFun k ι S i y := by
  intro x y
  show (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S (x + y)) i
      = (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S x) i
        + (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S y) i
  rw [map_add, map_add, Finsupp.add_apply]

private theorem partialFun_map_smul (i : ι) :
    ∀ (c : k) (x : S),
      partialDerivFun k ι S i (c • x) = (RingHom.id k) c • partialDerivFun k ι S i x := by
  intro c x
  have h1 : c • x = algebraMap k S c * x := Algebra.smul_def c x
  have h2 : KaehlerDifferential.D k S (c • x)
      = algebraMap k S c • KaehlerDifferential.D k S x := by
    rw [h1, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  show (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S (c • x)) i
      = c • (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S x) i
  rw [h2, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]

private noncomputable def partialDerivLinear (i : ι) : S →ₗ[k] S where
  toFun := partialDerivFun k ι S i
  map_add' := partialFun_map_add k ι S i
  map_smul' := partialFun_map_smul k ι S i

private theorem partialLinear_leibniz (i : ι) :
    ∀ a b : S, partialDerivLinear k ι S i (a * b)
      = a • partialDerivLinear k ι S i b + b • partialDerivLinear k ι S i a := by
  intro a b
  have h : KaehlerDifferential.D k S (a * b)
      = a • KaehlerDifferential.D k S b + b • KaehlerDifferential.D k S a :=
    (KaehlerDifferential.D k S).leibniz a b
  have h2 : (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S (a * b)) i
      = a * (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S b) i
        + b * (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S a) i := by
    rw [h, map_add, Finsupp.add_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact h2

noncomputable def partialDeriv (i : ι) : Derivation k S S :=
  Derivation.mk' (partialDerivLinear k ι S i) (partialLinear_leibniz k ι S i)

theorem partialDeriv_apply (i : ι) (s : S) :
    partialDeriv k ι S i s = (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S s) i := rfl

@[simp] theorem partialDeriv_coord [DecidableEq ι] (i j : ι) :
    partialDeriv k ι S i (coordImpl k ι S j) = if i = j then (1 : S) else 0 := by
  rw [partialDeriv_apply, ← basisKaehler_applyImpl k ι S j, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem partialDeriv_coord_self (i : ι) :
    partialDeriv k ι S i (coordImpl k ι S i) = 1 := by
  rw [partialDeriv_apply, ← basisKaehler_applyImpl k ι S i, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem partialDeriv_coord_of_ne (i j : ι) (h : i ≠ j) :
    partialDeriv k ι S i (coordImpl k ι S j) = 0 := by
  classical
  rw [partialDeriv_coord k ι S i j, if_neg h]

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_smul_derivation_apply (c : ι → S) (f : ι → Derivation k S S)
    (s : S) (t : Finset ι) :
    (∑ i ∈ t, c i • f i) s = ∑ i ∈ t, c i * f i s := by
  induction t using Finset.cons_induction_on
  · simp
  · rename_i a u hu ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

theorem span_range_partialDeriv [Finite ι] :
    Submodule.span S (Set.range (partialDeriv k ι S)) = (⊤ : Submodule S (Derivation k S S)) := by
  obtain ⟨hι⟩ := nonempty_fintype ι
  refine Submodule.eq_top_iff'.mpr fun D => ?_
  have key : D = ∑ i : ι, D (coordImpl k ι S i) • partialDeriv k ι S i := by
    ext s
    have h1 : ∑ i : ι, partialDeriv k ι S i s • KaehlerDifferential.D k S (coordImpl k ι S i)
        = KaehlerDifferential.D k S s := by
      rw [← Module.Basis.sum_repr (basisKaehlerImpl k ι S) (KaehlerDifferential.D k S s)]
      exact Finset.sum_congr rfl fun i _ => by rw [basisKaehler_applyImpl, partialDeriv_apply]
    have h2 : D.liftKaehlerDifferential
        (∑ i : ι, partialDeriv k ι S i s • KaehlerDifferential.D k S (coordImpl k ι S i))
        = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by rw [h1]
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h2
    rw [sum_smul_derivation_apply, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [key]
  exact sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem eq_sum_smul_partialDeriv [Fintype ι] (D : Derivation k S S) :
    D = ∑ i : ι, D (coordImpl k ι S i) • partialDeriv k ι S i := by
  ext s
  have hsum : (∑ i : ι, D (coordImpl k ι S i) • partialDeriv k ι S i) s
      = ∑ i : ι, D (coordImpl k ι S i) * partialDeriv k ι S i s :=
    sum_smul_derivation_apply k ι S (fun i => D (coordImpl k ι S i))
      (partialDeriv k ι S) s Finset.univ
  rw [hsum]
  have h1 : D s = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
  have h2 : KaehlerDifferential.D k S s
      = ∑ i : ι, (basisKaehlerImpl k ι S).repr (KaehlerDifferential.D k S s) i
          • basisKaehlerImpl k ι S i :=
    ((basisKaehlerImpl k ι S).sum_repr (KaehlerDifferential.D k S s)).symm
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, basisKaehler_applyImpl, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    ← partialDeriv_apply]
  exact mul_comm _ _

private theorem exists_basisDerivation [Fintype ι] [DecidableEq ι] :
    ∃ b : Module.Basis ι S (Derivation k S S), ∀ i : ι, b i = partialDeriv k ι S i := by
  have hli : LinearIndependent S (partialDeriv k ι S) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h0 : (∑ i ∈ s, g i • partialDeriv k ι S i) (coordImpl k ι S j) = 0 := by
      rw [hg]
      simp
    rw [sum_smul_derivation_apply k ι S g (partialDeriv k ι S)
      (coordImpl k ι S j) s] at h0
    have key : ∑ i ∈ s, g i * partialDeriv k ι S i (coordImpl k ι S j)
        = g j * partialDeriv k ι S j (coordImpl k ι S j) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro i _ hij
        rw [partialDeriv_coord_of_ne k ι S i j hij, mul_zero]
      · intro hj'
        exact absurd hj hj'
    rw [key, partialDeriv_coord_self, mul_one] at h0
    exact h0
  have hspImpl : ⊤ ≤ Submodule.span S (Set.range (partialDeriv k ι S)) :=
    (span_range_partialDeriv k ι S).ge
  exact ⟨Module.Basis.mk hli hspImpl, fun i => Module.Basis.mk_apply hli hspImpl i⟩

noncomputable def basisDerivation [Fintype ι] [DecidableEq ι] :
    Module.Basis ι S (Derivation k S S) :=
  (exists_basisDerivation k ι S).choose

@[simp] theorem basisDerivation_apply [Fintype ι] [DecidableEq ι] (i : ι) :
    basisDerivation k ι S i = partialDeriv k ι S i :=
  (exists_basisDerivation k ι S).choose_spec i

theorem basisDerivationEqCoord [Fintype ι] [DecidableEq ι] (D : Derivation k S S) (i : ι) :
    (basisDerivation k ι S).repr D i = D (coordImpl k ι S i) := by
  have hD : D = ∑ j : ι, D (coordImpl k ι S j) • basisDerivation k ι S j := by
    simp only [basisDerivation_apply]
    exact eq_sum_smul_partialDeriv k ι S D
  conv_lhs => rw [hD]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Main

end EtaleCoordinates_3
end FunctorialResolution
