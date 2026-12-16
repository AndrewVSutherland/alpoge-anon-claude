import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

namespace Arithmetic.Parshin.Val.MemRangeOfDegreeEqOneDegreeEqOneOfTheory

open FunctionFieldCurves

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem leTransInProof (P : PlaceImpl k K) {m n : ℤ} {a : K} (h : P.oneLeFinrank n a) (hmn : m ≤ n) : P.oneLeFinrank m a := by
  unfold PlaceImpl.oneLeFinrank at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem transcendentalInProof_3 [IrreducibleSubmoduleCondition k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have hdegImpl := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x hdegImpl
  exact hx c hc.symm

variable [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem algebraMapInProof_4 (P : PlaceImpl k K) (c : k) : P.oneLeFinrank 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.ratFunc k K P c hc).ge

theorem notAlgebraMap (P : PlaceImpl k K) {c : k} (hc : c ≠ 0) : ¬P.oneLeFinrank 1 (algebraMap k K c) := by
  unfold PlaceImpl.oneLeFinrank
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.ratFunc k K P c hc] at h
    exact absurd h (by norm_num)

theorem unfoldMapNeg (P : PlaceImpl k K) {n : ℤ} {a : K} (h : P.oneLeFinrank n a) : P.oneLeFinrank n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.unfoldVAdd k K P _ _ ((map_ne_zero _).mpr h1) ha, L.ratFunc k K P _ h1, zero_add]
  exact h

theorem subEqAddNeg (P : PlaceImpl k K) {n : ℤ} {a b : K} (ha : P.oneLeFinrank n a) (hb : P.oneLeFinrank n b) :
    P.oneLeFinrank n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.addValuationWithTop k K P n a _ ha (unfoldMapNeg L P hb)

theorem cIdentity_43 (P : PlaceImpl k K) (x : K) {c c' : k} (h : P.oneLeFinrank 1 (x - algebraMap k K c))
    (h' : P.oneLeFinrank 1 (x - algebraMap k K c')) : c' = c := by
  by_contra hNeInProof
  have hd := subEqAddNeg L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact notAlgebraMap L P (sub_ne_zero.mpr (Ne.symm hNeInProof)) hd

end Arithmetic.Parshin.Val.MemRangeOfDegreeEqOneDegreeEqOneOfTheory

namespace Arithmetic.Parshin.Val

open FunctionFieldCurves MemRangeOfDegreeEqOneDegreeEqOneOfTheory

theorem infinitePlaceInProof_13 : CardConditionSchemeSettingCondition := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (PlaceImpl k K) := L.ratFunc_8 k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.sumMax k K X.x hnc).1
  refine ⟨transcendentalInProof_3 X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.ratFunc_4 k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro valuationWithZero_4
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have hordImpl : ∀ c : k, y.valuationIdentity (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.oneLeFinrank (-1) (X.x - algebraMap k K c) :=
        subEqAddNeg L y (hb.inf y) (leTransInProof y (algebraMapInProof_4 L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply valuationWithZero_4
      have h0 : y.oneLeFinrank 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.addValuationWithTop k K y 0 _ _ h0 (algebraMapInProof_4 L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, hordImpl⟩
    have := hK 1 0 one_ne_zero (by simpa using (hordImpl 0).trans_ne (by norm_num))
    have h0 := hordImpl 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.oneLeFinrank 0 (X.x - algebraMap k K c) := leTransInProof y hc (by norm_num)
    have hx : y.oneLeFinrank 0 X.x := by
      have := L.addValuationWithTop k K y 0 _ _ hc0 (algebraMapInProof_4 L y c)
      rwa [sub_add_cancel] at this
    have hvalImpl : y.val X.x = c := by
      have hex : ∃ c' : k, y.oneLeFinrank 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold PlaceImpl.val
      simp only [hex, ↓reduceDIte]
      exact cIdentity_43 L y X.x hc (Classical.choose_spec hex)
    have hord1 : 1 ≤ y.valuationIdentity (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have hIsIntegralIdentity_5 : X.K y = y.valuationIdentity (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, hvalImpl, hIsIntegralIdentity_5, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (hvalImpl ▸ hb.hasDerivAtEqEta y hx hK0)
    · have h0 : y.oneLeFinrank 0 (X.x - algebraMap k K c') := by
        have := subEqAddNeg L y hx (algebraMapInProof_4 L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (cIdentity_43 L y X.x hc (Or.inr (by omega)))

end Arithmetic.Parshin.Val
