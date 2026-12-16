import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.NegMulEqNegMulFinsumSumCommTheory

open FunctionFieldCurves
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

def derivationInProof_107 (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : CardInjectiveSupportMonomialPrimes)
include L

theorem valueEqZero_111 (P : PlaceImpl k K) {z : K} (hz : P.valuationIdentity z = 1) (j : ℤ) : P.aevalEqZero_4 z j 0 = 0 := by
  have h := L.ratFunc_21 k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem derivationIdentity_101 (X : Frame k K) (P : PlaceImpl k K) {z : K} (hz : P.valuationIdentity z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (f : K) (i : ℤ) :
    P.aevalEqZero_4 z i (derivationInProof_107 X a z f) = d (P.aevalEqZero_4 z i f) := by
  have hDz := X.valueNeZero_19 L.ratFunc L.frameCondition L.derivationCondition P hz
  have hz0Impl : derivationInProof_107 X a z z = 0 := by
    simp only [derivationInProof_107, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, derivationInProof_107 X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [derivationInProof_107, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.ratFunc_11 k K P z (derivationInProof_107 X a z) d hz hlift
  rw [h f i, hz0Impl]
  rw [Finset.sum_eq_zero fun j _ => by rw [valueEqZero_111 L P hz, zero_mul, zero_mul], add_zero]

theorem derivationInProof_124 (X : Frame k K) (P : PlaceImpl k K) {z : K} (hz : P.valuationIdentity z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) {n : ℤ} {f : K}
    (hf : P.oneLeFinrank n f) : P.oneLeFinrank n (derivationInProof_107 X a z f) := by
  by_cases h0 : derivationInProof_107 X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hNeInProof := (L.ratFunc_17 k K P z _ hz h0).2
  rw [derivationIdentity_101 L X P hz d a hl] at hNeInProof
  apply hNeInProof
  rcases hf with hf | hf
  · rw [hf, valueEqZero_111 L P hz, map_zero]
  · have rEqZero : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.ratFunc_17 k K P z f hz rEqZero).1 _ (by omega), map_zero]

theorem finrankBoundIdentity_13 (X : Frame k K) (P : PlaceImpl k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (hx : a X.x = 0) {c : k} (ht : P.oneLeFinrank (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.oneLeFinrank (-(2 * X.K P)) η) :
    X.finrankBound P (η * a P.aevalIff_4 / X.D P.aevalIff_4) = -(d c * X.finrankBound P η) := by
  have hz := P.evalIdentity_6 L.ratFunc_3
  set z := P.aevalIff_4
  set q := a z / X.D z
  have hAlgebraMapIdentity_28 : derivationInProof_107 X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [derivationInProof_107, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := derivationInProof_124 L X P hz d a hl ht
  rw [hAlgebraMapIdentity_28] at hg
  have hprodImpl : P.oneLeFinrank (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.unfoldMapNeg L.unfoldVAdd (P.leTransInProof (by omega) (P.algebraMapInProof_3 L.unfoldVAdd hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.ratFunc_13 k K X P _ _ 0).1, L.ratFunc_16 k K X P _ hprodImpl,
    (L.ratFunc_13 k K X P η η (-d c)).2]
  ring

theorem finrankBoundEqZero_5 (X : Frame k K) (P : PlaceImpl k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (hx : a X.x = 0) (hK : X.K P = -2) (hordImpl : P.oneLeFinrank (-1) X.x)
    {η : K} (hη : P.oneLeFinrank (-(2 * X.K P)) η) : X.finrankBound P (η * a P.aevalIff_4 / X.D P.aevalIff_4) = 0 := by
  have hz := P.evalIdentity_6 L.ratFunc_3
  set z := P.aevalIff_4
  set q := a z / X.D z
  have hAlgebraMapIdentity_28 : derivationInProof_107 X a z X.x = -q := by
    simp only [derivationInProof_107, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := derivationInProof_124 L X P hz d a hl hordImpl
  rw [hAlgebraMapIdentity_28] at hg
  have hq := P.unfoldMapNeg L.unfoldVAdd hg
  rw [neg_neg] at hq
  have hprodImpl : P.oneLeFinrank (-(X.K P)) (η * q) := P.leTransInProof (by omega) (P.algebraMapInProof_3 L.unfoldVAdd hη hq)
  rw [mul_div_assoc]
  exact L.ratFunc_16 k K X P _ hprodImpl

end Arithmetic.Parshin.Val.NegMulEqNegMulFinsumSumCommTheory

namespace Arithmetic.Parshin.Val

open FunctionFieldCurves
open scoped Classical

theorem placePlaceCondition : ValuationConditionBelowCondition := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨htrImpl, -, -, hfin, hy⟩ := hO k K X s b hb
  have hMemOpenIdentity : ∀ P : PlaceImpl k K, P.oneLeFinrank (-(2 * X.K P)) η := by
    intro P
    have h := (L.placeCondition k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    htrImpl (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have hptImpl : ∀ P : PlaceImpl k K, X.finrankBound P (η * a P.aevalIff_4 / X.D P.aevalIff_4) =
      ∑ i, if P.oneLeFinrank 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.finrankBound P η) else 0 := by
    intro P
    by_cases h0 : P.oneLeFinrank 0 X.x
    · have h1 : P.oneLeFinrank 1 (X.x - algebraMap k K (P.val X.x)) := L.ratFunc_2 k K P _ h0
      obtain ⟨-, -, hzeroZMOD, hValuationIdentity_8, hotherImpl⟩ := (hy P).2 _ h1
      have ht : P.oneLeFinrank (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [hzeroZMOD]; omega)
      rw [NegMulEqNegMulFinsumSumCommTheory.finrankBoundIdentity_13 L X P d a hl hx ht (hMemOpenIdentity P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, hi0Impl⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [hi0Impl, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun hgeImpl => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← hi0Impl]
            exact fun h => hj (hb.inj h)
          have h0Impl := hotherImpl (b j) hbj
          rcases hgeImpl with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := hValuationIdentity_8 hc
        have hr : X.finrankBound P η = 0 := L.ratFunc_16 k K X P η (by simpa [hK0] using hMemOpenIdentity P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have valuationWithZero_4 := ((hy P).1 h0)
      have hx0 : P.valuationIdentity X.x = -1 := by simpa using valuationWithZero_4.2 0
      rw [NegMulEqNegMulFinsumSumCommTheory.finrankBoundEqZero_5 L X P d a hl hx valuationWithZero_4.1 (Or.inr hx0.ge) (hMemOpenIdentity P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : PlaceImpl k K =>
      if P.oneLeFinrank 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.finrankBound P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold flipCondition
  rw [finsum_congr hptImpl, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold submoduleInProof_2
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end Arithmetic.Parshin.Val
