import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace meanFinite

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem sIdentity_19 {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem pNeNatDegree {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : FieldPointAbsoluteValueStrictData L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 ≤ m * ψ b + logLeNatAbs (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, 0 ≤ ψ b + logLeNatAbs (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, subEqCard_2] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + logLeNatAbs (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end meanFinite

theorem meanFinite : ArithmeticConditionCondition_20 := by
  intro k L Ω _ _ _ t h ψ hψ spanUniv_33
  classical
  have hM := k.meanInProof h
  obtain ⟨⟨N, hN⟩, hfaImpl⟩ := hψ
  obtain ⟨hInjBound, π, hSurjectiveEqIdeal, hSumAlgEquivIdentity, hValuationIdentityIdentity_5, hOnFinsetSum, -⟩ := hM.maximalIdealEqLog N
  obtain ⟨s, hs⟩ := hM.finite N _ hfaImpl
  set S := s.image π with hS
  let matrixInProof_86 : PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t := fun P => (hSurjectiveEqIdeal P).choose
  have hBNotMemRoots : ∀ P, π (matrixInProof_86 P) = P := fun P => (hSurjectiveEqIdeal P).choose_spec
  let c : PlaceImpl L N.1 → ℝ := fun P => ψ (matrixInProof_86 P) / (matrixInProof_86 P).mvPolynomialIdentity N
  have finsuppSingle_55 : ∀ b, ψ b = c (π b) * b.mvPolynomialIdentity N := by
    intro b
    have hs' : FieldPointAbsoluteValueStrictData.ReadCondition N (matrixInProof_86 (π b)) b := (hSumAlgEquivIdentity _ _).1 (hBNotMemRoots _)
    have hu : (matrixInProof_86 (π b)).mvPolynomialIdentity N = b.mvPolynomialIdentity N := meanFinite.sIdentity_19 hs'
    have hpos := (hM.valuationIdentity_2 N b).1
    have hLamMembership_2 : ψ (matrixInProof_86 (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, hLamMembership_2]
    field_simp
  have hcSImpl : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (matrixInProof_86 P) with h0 | ⟨b', hb', hValuationIff⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← hBNotMemRoots P]
      exact (hSumAlgEquivIdentity _ _).2 fun a ha => (hValuationIff a ha).symm
  let cf : PlaceImpl L N.1 →₀ ℝ := Finsupp.onFinset S c hcSImpl
  have hFinrankIdentity_15 : eNNRealLeBall ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.mvPolynomialIdentity N := funext fun b => by
      rw [finsuppSingle_55 b]
      rfl
    rw [e, (hOnFinsetSum cf).2, Finsupp.onFinset_sum hcSImpl (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← hFinrankIdentity_15] at h1
    exact absurd spanUniv_33 (not_lt.2 h1)
  have : IrreducibleSubmoduleCondition L N.1 := hInjBound
  obtain ⟨X⟩ := k.derivationIdentity (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((genusImpl L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have hLogBound_61 : (genusImpl L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (genusImpl L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hLogBound_61
    linarith
  let D : EqnLocallyOpensToBaseData L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have hdegImpl : (genusImpl L N.1 : ℤ) < D.asIdealEqP := by
    have e : D.asIdealEqP = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold EqnLocallyOpensToBaseData.asIdealEqP
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((genusImpl L N.1 : ℤ) : ℝ) < (D.asIdealEqP : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have hCardLeR := k.aevalEqAlgebraMap.saturationInProof L N.1 X D
  have hpos : 0 < finrank L (pImpl L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (pImpl L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (pImpl L D) := by linarith
    exact_mod_cast h1
  have hNeInProof : pImpl L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, rEqZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  have hlength := (k.aevalEqAlgebraMap.placeCondition L N.1 D f).1 hf
  have hFaithfulSMulIdentity : (f : Ω) ≠ 0 := by exact_mod_cast rEqZero
  refine meanFinite.pNeNatDegree hm0 h.closed ψ (f : Ω) hFaithfulSMulIdentity fun b => ?_
  rw [hValuationIdentityIdentity_5 b f, finsuppSingle_55 b]
  have hu := (hM.valuationIdentity_2 N b).1
  rcases hlength (π b) with h0 | hle
  · exact absurd h0 rEqZero
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.mvPolynomialIdentity N) + ((π b).valuationIdentity f : ℝ) * b.mvPolynomialIdentity N =
        ((m : ℝ) * c (π b) + (π b).valuationIdentity f) * b.mvPolynomialIdentity N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).valuationIdentity f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (hcSImpl _ h')
      have h4 : (0 : ℝ) ≤ ((π b).valuationIdentity f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end Arithmetic.Parshin.NodalReduction
