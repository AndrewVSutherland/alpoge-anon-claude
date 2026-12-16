import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace degreeMean

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem iffSubmoduleMemIInf {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem emptyEqU : G U p ∅ = U := by
  ext φ; simp [iffSubmoduleMemIInf]

theorem univEqBot (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [iffSubmoduleMemIInf, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem linearMapIdentity_40 [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, iffSubmoduleMemIInf, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem finrankIdentity_76 (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
    finrank Ω (W.map f) + finrank Ω (W ⊓ LinearMap.ker f : Submodule Ω Y) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem telescope {ι M : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup M] (f : Set ι → M) :
    ∑ i, (f {j | i < j} - f {j | i ≤ j}) = f ∅ - f Set.univ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι hn
  let g : ℕ → M := fun k => f {j | k ≤ ((e.symm j : Fin n) : ℕ)}
  have h1 : ∀ i,
      {j | i < j} = {j | ((e.symm i : Fin n) : ℕ) + 1 ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, Nat.add_one_le_iff, ← Fin.lt_iff_val_lt_val, e.symm.lt_iff_lt]
  have h2 : ∀ i,
      {j | i ≤ j} = {j | ((e.symm i : Fin n) : ℕ) ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, ← Fin.le_iff_val_le_val, e.symm.le_iff_le]
  have h3 : {j : ι | n ≤ ((e.symm j : Fin n) : ℕ)} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (e.symm j).isLt
  have h4 : {j : ι | 0 ≤ ((e.symm j : Fin n) : ℕ)} = Set.univ := by
    ext j; simp
  calc ∑ i, (f {j | i < j} - f {j | i ≤ j})
      = ∑ i, (g (((e.symm i : Fin n) : ℕ) + 1) - g ((e.symm i : Fin n) : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1, h2]
    _ = ∑ k : Fin n, (g ((k : ℕ) + 1) - g k) :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
    _ = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
    _ = g n - g 0 := Finset.sum_range_sub g n
    _ = f ∅ - f Set.univ := by simp only [g, h3, h4]

theorem submoduleEqZero_2 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : SmulPlaceReadConditionSInfData (eNNRealLeBall (L := L) (t := t))) (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) :
    integralIdentity_2 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [integralIdentity, Finset.univ_eq_empty, valueEqZero_15]
  show eNNRealLeBall (fun b => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.aevalIff

theorem fderivIdentity_3 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : SubmoduleSpanCondition_2 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end degreeMean

theorem degreeMean : BaseSubCondition_3 := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).vInProof
  let F : ι → Submodule Ω Y := fun i => degreeMean.G U p {j | i < j}
  have hF : ∀ i, SubmoduleSpanCondition_2 ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have finiteDimensionalInProof_43 : ∀ i, FiniteDimensional Ω (F i) := fun i => degreeMean.fderivIdentity_3 (hF i)
  have hUdImpl : FiniteDimensional Ω U := degreeMean.fderivIdentity_3 hU
  refine ⟨fun i b => adjoinRootMaximalIdeal (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.parEqShift ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (degreeMean.G U p {j | i < j}) : ℤ) -
          finrank Ω (degreeMean.G U p {j | i ≤ j}) := by
      intro i
      have := degreeMean.finrankIdentity_76 (F i) (p i)
      rw [degreeMean.linearMapIdentity_40] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (degreeMean.G U p {j | i < j}) : ℤ) -
        finrank Ω (degreeMean.G U p {j | i ≤ j})) =
        (finrank Ω (degreeMean.G U p ∅) : ℤ) - finrank Ω (degreeMean.G U p Set.univ) :=
      degreeMean.telescope (fun S => (finrank Ω (degreeMean.G U p S) : ℤ))
    rw [degreeMean.emptyEqU, degreeMean.univEqBot hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) (p i) (F i)) ((F i).map (p i)) =
        integralIdentity_2 ν (degreeMean.G U p {j | i < j}) - integralIdentity_2 ν (degreeMean.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.parEqShift ν (p i) (F i) (hF i)).2, degreeMean.linearMapIdentity_40]
    have hs := degreeMean.telescope (fun S => integralIdentity_2 ν (degreeMean.G U p S))
    simp only [← key, degreeMean.emptyEqU, degreeMean.univEqBot hinj, degreeMean.submoduleEqZero_2 hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ hvImpl
    have mvPolynomialInProof_1026 : φ ∈ F i := degreeMean.iffSubmoduleMemIInf.mpr ⟨hφ, hvImpl⟩
    exact ⟨Submodule.mem_map_of_mem mvPolynomialInProof_1026, fun b => valuationBound_37 (p i) mvPolynomialInProof_1026⟩
  · intro b a ha
    obtain ⟨v, hvImpl, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).realInProof_16 (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, hv0Impl⟩ := degreeMean.iffSubmoduleMemIInf.mp hvImpl
    exact ⟨v, hvU, hv0Impl, hva, heq⟩

end Arithmetic.Parshin.LatticeChernInequality
