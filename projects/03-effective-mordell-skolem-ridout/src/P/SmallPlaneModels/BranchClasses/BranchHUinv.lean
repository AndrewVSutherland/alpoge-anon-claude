module
public import P.SmallPlaneModels.ChartEquations.RangeCoeffLePow
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

def ProjectiveVarietiesCondition_2.SymplecticGroupElimCondition (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem sizeIdentity_17 (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.starRingEndEqPadicAlgCl.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.sizeLeAdd ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace ProjectiveVarietiesCondition_2.SymplecticGroupElimCondition

variable {ν : ProjectiveVarietiesCondition_2 R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.SymplecticGroupElimCondition ρ Z) (hW : W ⊆ Z) : ν.SymplecticGroupElimCondition ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem submatrixIdentity_5 (h : ν.SymplecticGroupElimCondition ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.logBound_2 (i := i + 4))⟩

theorem toRingHomIdentity {q : S[X]} (h : ν.SymplecticGroupElimCondition ρ (biUnionSupport q)) (hq : (sizeSizeZero S).starRingEndEqPadicAlgCl.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.starRingEndEqPadicAlgCl.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := sizeIdentity_17 ν ρ fun k => h _ (Set.mem_range_self k)
  rw [sizeEqNatDegree] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.succLeCastSucc hq) (by omega))⟩

theorem iciBound {q : S[X][Y]} (h : ν.SymplecticGroupElimCondition ρ (rangeCoeff_4 q)) (hq : (sizeSizeZero S).finsuppEqAdd.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.finsuppEqAdd.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.starRingEndEqPadicAlgCl.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := sizeIdentity_17 ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (sizeSizeZero S).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hq j
    rw [sizeEqNatDegree] at h₁
    exact hG.succLeCastSucc h₁
  obtain ⟨q₀, e, hs⟩ := sizeIdentity_17 ν.starRingEndEqPadicAlgCl (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (sizeSizeZero S).starRingEndEqPadicAlgCl.minpolyBound hG hq
  exact hG.up (hG.add_memInProof (hG.up h₂ (by omega)) le_rfl) (by omega)

end ProjectiveVarietiesCondition_2.SymplecticGroupElimCondition

variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData}
include hG

theorem CoreBranchComputableGtBranchData.SizePolyCentreClassesData.encardEqPow {t : CoreBranchComputableGtBranchData s S} (ht : t.SizePolyCentreClassesData (sizeSizeZero S) (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* S), ν.SymplecticGroupElimCondition ρ Z →
        ∃ t₀ : CoreBranchComputableGtBranchData s R, t₀.toFunAdditive ρ = t ∧ t₀.SizePolyCentreClassesData ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : ValuationSubringNeZeroUnitGermData s.σ.g, Fin (branchInProof s.σ.g k.1) × ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.hSizeLeN, t.q, t.computableGt_4} ∪
      ⋃ η, rangeCoeff_4 (t.polynomialMvPolynomial_7 η) ∪ biUnionSupport (t.denom η) ∪ biUnionSupport (t.hSizeLeN_5 η), ?_, ?_⟩
  · have hA := hG.rangeLeG (hs.model.cardLePow_64 hG) t.core
    have hB := hG.rangeLeG (hG.up (hs.branch.cardLePow_61 hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.genusImpl
    have hp := hs.model.powBoundInProof_39 hG
    have hL : Nat.card (Σ k : ValuationSubringNeZeroUnitGermData s.σ.g, Fin (branchInProof s.σ.g k.1) × ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.cardLePow_37 (hG.up (cardLePow_52 hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := finsuppBound hG hg k
      have hd : k.1 * s.σ.irredInProof ^ 2 ≤ G^[i + 6] b :=
        hG.mulLeMax (hG.up hk (by omega))
          (hG.derivIdealSheafIterate_pow_le (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.subalgebraBound (by norm_num)))
      exact hG.cardBound_20 (hG.cardLePow_4 (hG.up (powBoundInProof_100 hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.cardLePow_21 hd) (by omega))
    have hC := hG.rangeLeG hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.hSizeLeN, t.q, t.computableGt_4} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.insertLePow _ (hG.insertLePow _ (hG.insertLePow _ (hG.encardLePow_4 (i := i) _)))
    have hE : (⋃ η, rangeCoeff_4 (t.polynomialMvPolynomial_7 η) ∪ biUnionSupport (t.denom η) ∪ biUnionSupport (t.hSizeLeN_5 η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.encardLeCard (hG.up (hs.cardLePow_15 hG) (by omega)) fun η => ?_
      refine hG.encardLePow (hG.encardLePow ((sizeSizeZero S).rangeCoeffLePow hG (ht.polynomialMvPolynomial_7 η))
        (hG.encardLePow_2 ((sizeSizeZero S).encardLePow_3 hG (ht.denom η)) (by omega))) ?_
      exact hG.encardLePow_2 ((sizeSizeZero S).encardLePow_3 hG (ht.hSizeLeN_5 η)) (by omega)
    have h₁ := hG.encardLePow hA hB
    have h₂ := hG.encardLePow h₁ (hG.encardLePow_2 hC (by omega))
    have h₃ := hG.encardLePow h₂ (hG.encardLePow_2 hD (by omega))
    exact hG.encardLePow_2 (hG.encardLePow h₃ (hG.encardLePow_2 hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core polynomialPadicAlgCl_2 coreInl using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch redInProof_16 branchInl using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft hleftInl using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, toFunFinsupp⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨hSizeLeN, hUinv, hHUinvInl⟩ := hρ t.hSizeLeN (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨computableGt_4, hInvLtOneOfOneLtIdentity, hComputableGtInl⟩ := hρ t.computableGt_4 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof cofInProof_2 hValuedStrictBound using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).iciBound hG (ht.polynomialMvPolynomial_7 η)
  choose den denInProof_18 hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).toRingHomIdentity hG (ht.denom η)
  choose elimBound elimBound_24 hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).toRingHomIdentity hG (ht.hSizeLeN_5 η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.logBound_2 (i := i + 4)
  refine ⟨⟨core, branch, left, U, hSizeLeN, q, computableGt_4, cof, den, elimBound, t.hNBound_2⟩, ?_, ?_⟩
  · simp only [CoreBranchComputableGtBranchData.toFunAdditive, coreInl, branchInl, hleftInl, toFunFinsupp, hHUinvInl, eq, hComputableGtInl, cofInProof_2, denInProof_18, elimBound_24]
  · exact ⟨fun l => (polynomialPadicAlgCl_2 l).trans h₁, fun l => (redInProof_16 l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, hInvLtOneOfOneLtIdentity.trans h₁, hValuedStrictBound, hden, hwit,
      fun η => hG.up (ht.hNBound_2 η) (by omega)⟩

end Arithmetic.CurveReduction
