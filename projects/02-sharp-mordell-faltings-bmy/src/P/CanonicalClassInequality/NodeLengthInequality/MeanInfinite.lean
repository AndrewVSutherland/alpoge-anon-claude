import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem meanInfinite : ArithmeticCondition_203 := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have aevalEqZero := k.meanInProof hb
  have := hb.infiniteInProof
  obtain ⟨⟨analyticAtInProof, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨g0Impl, g1⟩, -⟩ := hh n d hd
  have optionEquivLeftEqPolynomial := hI.aevalEqAlgebraMap F _ rfl ι s s0
  obtain ⟨Z₁, z1Impl, h1⟩ := optionEquivLeftEqPolynomial.rootIff_2 _ _ u0
  obtain ⟨Z₂, z2Impl, h2⟩ := optionEquivLeftEqPolynomial.rootIff_2 _ _ analyticAtInProof
  obtain ⟨Z₃, powMemAddSubmonoid, h3⟩ := optionEquivLeftEqPolynomial.rootIff_2 _ _ g0Impl
  obtain ⟨hBoth_2, finCasesExacts, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ hBoth_2, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ hBoth_2, by simp [z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts], fun l hl => ⟨l, hl, trivial⟩⟩
  have primrecGtPair := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, coeffEqSupport Ω (l i) * s i = σ at primrecGtPair
  obtain ⟨hValueNonneg_29, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p3Impl⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := optionEquivLeftEqPolynomial.fibre
  choose ψ hψ measurableInProof_45 differentiableOnInProof_13 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : PlaceImpl Ω F, {n | ∃ i, s i ≠ 0 ∧ y.valuationIdentity (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.valuationIdentity (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have hLowEqImp : ∀ (y : PlaceImpl Ω F) i, y.oneLeFinrank (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : PlaceImpl Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.aevalEqAlgebraMap.ratFunc_4 Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.valuationIdentity (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (evalLePow Ω σ + aMemB Ω s) y := fun y => by
    have : y.oneLeFinrank (low s y) σ := hσ ▸ y.sumMembership k.aevalEqAlgebraMap.addValuationWithTop _ _ _ fun i _ => by
      simpa using y.algebraMapInProof_3 k.aevalEqAlgebraMap.unfoldVAdd (y.algebraMapInProof_4 k.aevalEqAlgebraMap.ratFunc _) (hLowEqImp y i)
    rw [Finsupp.add_apply, valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 hValueNonneg_29, aMemB, EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ fin]
    linarith [(y.valuationIdentityIff hValueNonneg_29).1 this]
  have dg : ((aMemB Ω s).asIdealEqP : ℝ) = (evalLePow Ω σ + aMemB Ω s).sum fun _ c => (c : ℝ) := by
    have : (evalLePow Ω σ + aMemB Ω s).asIdealEqP = (aMemB Ω s).asIdealEqP := by rw [EqnLocallyOpensToBaseData.mLeAdd, k.aevalEqAlgebraMap.arithmeticCondition_2 Ω F σ hValueNonneg_29, zero_add]
    rw [← this, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := evalLePow Ω σ + aMemB Ω s with hA
  have smImpl : ∀ y ∈ A.support, SubmoduleColIdentityCondition ((A y : ℝ) • ψ y) := fun y _ =>
    aevalEqZero.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := aevalEqZero.vInProof.mprInProof aevalEqZero.both A.support _ smImpl
  have le := aevalEqZero.vInProof.mono aevalEqZero.both s1 hz fun b => by
    obtain ⟨μ, q1Impl, q2Impl⟩ := primrecGtPair b
    rw [sumInProof_4, ← hs, ← hA, Finsupp.sum] at q2Impl
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (differentiableOnInProof_13 y b μ q1Impl) (by exact_mod_cast pos y)).trans q2Impl
  rw [s2, Finset.sum_congr rfl fun y _ => aevalEqZero.vInProof.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * eNNRealLeBall (ψ y) = 3 * A.sum (fun y c => c * affineHeightImpl L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * affineHeightImpl L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * affineHeightImpl L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * measurableInProof_45 y
  rw [u1, EqnLocallyOpensToBaseData.minpolyLeNatDegree] at p1
  rw [l1, EqnLocallyOpensToBaseData.minpolyLeNatDegree] at p2
  rw [g1, EqnLocallyOpensToBaseData.minpolyLeNatDegree] at p3Impl
  rw [dg] at p0
  push_cast at p1 p2 p3Impl
  simp only [polynomialInProof_5, algebraMapInProof, continuousGtFderiv, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - p3Impl

end Arithmetic.Parshin.CanonicalClassInequality
