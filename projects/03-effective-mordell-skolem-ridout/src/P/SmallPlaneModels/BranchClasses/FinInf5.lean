module
public import P.SmallPlaneModels.BranchClasses.AddEqBase
public import P.SmallPlaneModels.BranchClasses.IsHomogeneousIffClosure

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.finInf_5 {s : BasisBranchData} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : BaseClassesPairLcInvData s ψ φ A} {c : PivotSecondPowerLcInvData s ψ φ} (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData) :
    PrimeSubfieldCarrierCondition (t.cardLeN c) (t.finInf c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : BranchCarrier s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ submoduleInProof_17 p ((t.pair f).cardLeN t.base (c.first f) c.power) (k * p), ∀ (x : IsPointWittVectorCondition p A)
        (C : CoreCommRingAlgebraCoreData t.base x), C.subfieldInProof_25 i j m = r x := fun f => (h.pair f).isHomogeneousIffClosure c.power_pos
  choose primeWittVector_2 coreInProof using hP
  obtain ⟨traceEqMul_2, hkT⟩ := h.addEqBase hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.irredInProof (max (4 * (8 * s.σ.g - 8) + 2) (max traceEqMul_2 (Finset.univ.sup primeWittVector_2 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.irredInProof < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : traceEqMul_2 < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup primeWittVector_2 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.irredInProof (max (4 * (8 * s.σ.g - 8) + 2) (max traceEqMul_2 (Finset.univ.sup primeWittVector_2 + 1))) with hK
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    addIdentity_322 (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : ValuationSubringNeZeroUnitGermData s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : IsPointWittVectorCondition p A, CoreCommRingAlgebraCoreData t.base x := fun x => Classical.choice (h.base.coreSubfield hpd x)
  obtain ⟨a, ha⟩ := (C x₀).subfieldNeZero_5 h.base c.twoLePivot w (m := m) h1 h2
  refine ⟨fun x => (C x).subfieldInProof_25 c.twoLePivot ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := coreInProof f p c.twoLePivot ⟨w, a⟩ m h2
    refine ⟨depthInProof_2 p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.cardLeN c (.inl f) := Set.mem_insert _ _
      have hmem := mulMemAdd (powMemMul (depthMemSubmodule (p := p) hU) p) hr
      refine monotoneInProof_3 subset_rfl ?_ hmem
      have hf : primeWittVector_2 f ≤ Finset.univ.sup primeWittVector_2 := Finset.le_sup (Finset.mem_univ f)
      have hk : primeWittVector_2 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + primeWittVector_2 f * p = (primeWittVector_2 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.finInf c (.inl f) = t.base.hSizeLeN from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.hSizeLeN t.base.U, h.base.hMulEqOne, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := hkT p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : traceEqMul_2 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, monotoneInProof_3 subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end Arithmetic.CurveReduction
