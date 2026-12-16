import P.FunctionFieldValuations.IntegralClosures.ResidueField3

noncomputable section
namespace Arithmetic.FunctionFieldValuations
namespace ResidueFieldIsLocalRingTheory
open AlgebraicFunctionFields.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem sumIdentity_706 {M : Type} [AddCommMonoid M] [Fintype ↥(isReducedCompleteOrthogonal W f)] (g : OrderEmbOfFinCondition L W → M) :
    ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, g V = ∑ V : ↥(isReducedCompleteOrthogonal W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem finrankIdentity_78 {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def residueFieldInProof_8 (c : SubringResidueFieldUnitData W f) : coreInProof_2 c →ₗ[ResidueField W] ((V : ↥(isReducedCompleteOrthogonal W f)) → V.1.AlgebraicClosureMvPolynomialCarrier) :=
  LinearMap.pi fun V => (pImpl (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier]

theorem nLeFinrank (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f)
    [Fintype ↥(isReducedCompleteOrthogonal W f)] {n : ℕ} (y : Fin n → ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier) (hy : ∀ i, c.ValuationSubringAlgebraMapCondition_4 (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : isReducedCompleteOrthogonal W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((submoduleResidueField f N).comap (residueFieldInProof_2 c N hN)) := by
  let z : Fin n → coreInProof_2 c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (submoduleResidueField f N).comap (residueFieldInProof_2 c N hN) := fun i b b' e => by
    rw [residueFieldEqPolynomialIdentity, residueFieldEqPolynomialIdentity]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (residueFieldInProof_8 c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((submoduleResidueField f N).comap (residueFieldInProof_2 c N hN))) :=
    LinearIndependent.of_comp ((submoduleResidueField f N).comap (residueFieldInProof_2 c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem finrankLeDegree (hJImpl : ExpSymSubmoduleValuationSubringData) (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f)
    [Fintype ↥(isReducedCompleteOrthogonal W f)] (hd : ∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((submoduleResidueField f N).comap (residueFieldInProof_2 c N hN)) : ℤ) + ∑ V : ↥(isReducedCompleteOrthogonal W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(isReducedCompleteOrthogonal W f), (c.E V.1).degree + (N.image fun b => b.detLog f).card := by
  have hr : LinearMap.range (residueFieldInProof_2 c N hN) ⊔ submoduleResidueField f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine vMemLinearMap_2 hJImpl c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := countImpl (residueFieldInProof_2 c N hN) (submoduleResidueField f N) hr
  have h2 := finrankLeImage f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (coreInProof_2 c) = ∑ V : ↥(isReducedCompleteOrthogonal W f), canonicalHeights_2 (c.E V.1) :=
    finrankIdentity_78 (fun V : ↥(isReducedCompleteOrthogonal W f) => ↥(pImpl (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(isReducedCompleteOrthogonal W f), canonicalHeights_2 (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(isReducedCompleteOrthogonal W f), (V.1.g - 1) =
      ∑ V : ↥(isReducedCompleteOrthogonal W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = genusImpl (ResidueField W) V.1.AlgebraicClosureMvPolynomialCarrier := rfl
    have := (hJImpl (ResidueField W) V.1.AlgebraicClosureMvPolynomialCarrier).1 (c.E V.1) (by omega)
    omega
  omega

end ResidueFieldIsLocalRingTheory
open ResidueFieldIsLocalRingTheory AlgebraicFunctionFields.V Module IsLocalRing IntermediateField
open scoped Classical

theorem modelCondition_7 (h : SectionsContractData) : ModelCondition_4 := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : OrderEmbOfFinCondition L W => (hV V).1
  have : Fintype ↥(isReducedCompleteOrthogonal W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, sumInProof, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ isReducedCompleteOrthogonal W f, Transcendental (ResidueField W) (V.polynomialIdentity f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ isReducedCompleteOrthogonal W f, (p.E V).degree = finrank (ResidueField W)⟮V.polynomialIdentity f⟯ V.AlgebraicClosureMvPolynomialCarrier := fun V hm => by
    rw [pE V hm, degreeEqFinrank (tr V hm)]
  have p1 : ∀ V ∈ isReducedCompleteOrthogonal W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := finiteDimensionalInProof (tr V hm)
    exact_mod_cast finrank_pos
  have psImpl : ∑ V : ↥(isReducedCompleteOrthogonal W f), (p.E V.1).degree = p.D.degree := by
    rw [sumInProof, degreeEqFinrank hf, ← hF, sumIdentity_706, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(isReducedCompleteOrthogonal W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, derivationInProof_6, contDiffAtInProof⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [contDiffAtInProof, map_add, map_zsmul, smul_eq_mul]
  have ddImpl : d.D.degree = c.D.degree + n * p.D.degree := by rw [derivationInProof_6, map_add, map_zsmul, smul_eq_mul]
  have h1 := finrankLeDegree h.matrixNeZero d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, condInr, mvPolynomialSubring⟩ := h.lattice K L W hW f hf (pImpl d.D) inferInstance
  have he : ∀ i, OfEquivEquivCondition W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := nLeFinrank d N hN (fun i V => V.polynomialIdentity (e i))
    (fun i => ((hS d).2 (e i) ((mvPolynomialSubring _).1 (he i)).1 ((mvPolynomialSubring _).1 (he i)).2).2) condInr
  have h3 := degreeLeGenus d.D
  have h4 : ∑ V : ↥(isReducedCompleteOrthogonal W f), (d.E V.1).degree =
      ∑ V : ↥(isReducedCompleteOrthogonal W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← psImpl, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (canonicalHeights_2 d.D : ℤ) ≤ finrank (ResidueField W) ((submoduleResidueField f N).comap (residueFieldInProof_2 d N hN)) := by exact_mod_cast h2
  rw [sumIdentity_706, sumIdentity_706]
  linarith

end Arithmetic.FunctionFieldValuations
