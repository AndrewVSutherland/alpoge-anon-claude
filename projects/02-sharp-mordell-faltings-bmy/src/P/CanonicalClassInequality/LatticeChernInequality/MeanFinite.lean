import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace meanFinite_2

theorem sIdentity_19 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : GenElimCondition L t}
    {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') : b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end meanFinite_2

theorem meanFinite_2 : BaseSubCondition := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, extraInProof⟩ := hφ
  obtain ⟨hPolynomialMembership, π, hπ, hMulDistinct_5, hordImpl, spanUniv_33, -⟩ := hM.maximalIdealEqLog N
  have := hPolynomialMembership
  obtain ⟨s, hs⟩ := hM.finite N _ extraInProof
  let placeInProof_31 : PlaceImpl L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.mvPolynomialIdentity N
  have hMapZeroIdentity : ∀ b, placeInProof_31 (π b) * b.mvPolynomialIdentity N = φ b := by
    intro b
    have hValuationIff : FieldPointAbsoluteValueStrictData.ReadCondition N (hπ (π b)).choose b := (hMulDistinct_5 _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.valuationIdentity_2 N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.mvPolynomialIdentity N * b.mvPolynomialIdentity N = φ b
    rw [hN _ _ hValuationIff, meanFinite_2.sIdentity_19 hValuationIff]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, placeInProof_31 P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := hMapZeroIdentity b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.valuationIdentity_2 N b).1.ne'
    rcases hs b with h | ⟨b', hb', hValuationIff⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((hMulDistinct_5 b b').2 hValuationIff).symm⟩
  let ψ : PlaceImpl L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) placeInProof_31 hsupp
  have hψ : ∀ P, ψ P = placeInProof_31 P := fun P => Finsupp.onFinset_apply
  have hCompDerIdentity : φ = fun b => ψ (π b) * b.mvPolynomialIdentity N := by
    funext b
    rw [hψ, hMapZeroIdentity]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [hCompDerIdentity, (spanUniv_33 ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * genusImpl L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have hn0Impl : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * genusImpl L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * genusImpl L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let SubringUnivCondition : PlaceImpl L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have algebraMapInProof_166 : ∀ P, SubringUnivCondition P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : EqnLocallyOpensToBaseData L N.1 := Finsupp.onFinset ψ.support SubringUnivCondition algebraMapInProof_166
  have hE : ∀ P, E P = SubringUnivCondition P := fun P => Finsupp.onFinset_apply
  have hdegImpl : 2 * (genusImpl L N.1 : ℤ) < E.asIdealEqP := by
    have h1 : E.asIdealEqP = ∑ P ∈ ψ.support, SubringUnivCondition P := by
      unfold EqnLocallyOpensToBaseData.asIdealEqP
      exact Finsupp.onFinset_sum algebraMapInProof_166 (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (SubringUnivCondition P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [SubringUnivCondition]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (genusImpl L N.1 : ℝ)) < ((∑ P ∈ ψ.support, SubringUnivCondition P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.ratFunc_10 L N.1 E (by omega)
  have injectivePos_2 : 0 < Module.finrank L (pImpl L E) := by omega
  have := Module.nontrivial_of_finrank_pos injectivePos_2
  obtain ⟨⟨f, hByIdentity_54⟩, rEqZero⟩ := exists_ne (0 : pImpl L E)
  have hValueEqZero_26 : f ≠ 0 := fun h => rEqZero (Subtype.ext h)
  have hgeImpl := (hC.placeCondition L N.1 E f).1 hByIdentity_54
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) hn0Impl
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply hValueEqZero_26
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow hn0Impl.ne']
    exact_mod_cast h0
  · have hl : logLeNatAbs (b.1 ((f : N.1) : Ω)) = (π b).valuationIdentity f * b.mvPolynomialIdentity N := hordImpl b f
    have hp : logLeNatAbs (b.1 (a ^ n)) = n * logLeNatAbs (b.1 a) := by rw [map_pow, subEqCard_2]
    rw [ha, hl] at hp
    rcases hgeImpl (π b) with h | h
    · exact absurd h hValueEqZero_26
    rw [hE] at h
    have hfl : (SubringUnivCondition (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.valuationIdentity_2 N b).1
    have startInProof : φ b = ψ (π b) * b.mvPolynomialIdentity N := by rw [hψ, hMapZeroIdentity]
    have h' : ((-(SubringUnivCondition (π b)) : ℤ) : ℝ) ≤ ((π b).valuationIdentity f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0Impl
    have hk : -(n : ℝ) * φ b ≤ n * logLeNatAbs (b.1 a) := by
      rw [← hp, startInProof]
      nlinarith
    nlinarith

end Arithmetic.Parshin.LatticeChernInequality
