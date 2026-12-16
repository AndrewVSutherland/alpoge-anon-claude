import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem evalEqGerm {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem hgInProof : CardCarrierCondition := by
  intro ⟨hC, hA⟩ interInProof_2 hVolumeBound ihInProof_3 iSupConstZero_2 hCompInProof_9 germInProof_18 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.isAlgClosedInProof_2
  obtain ⟨E, l, hL⟩ := iSupConstZero_2 L Ω K t x ht hx B hB F y hy
  have hfin := hCompInProof_9 L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := germInProof_18 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, groupInProof_3⟩ := ihInProof_3 Ω F
  set A := isAlgClosedIsLocalRing K ({1, u} : Finset F) with hA'
  have dA : submoduleInProof_43 L Ω F A := submoduleInProof_139 (oneNeZeroInProof_2 u)
  have ContainsSpecialLinearCharZero : E A = natDegreeBound Ω {1, u} := (hL.cl _ (oneNeZeroInProof_2 u)).1
  obtain ⟨c, ci, hc⟩ := evalEqGerm hfin
  choose Z h1 h2 h3 using hc
  have hvImpl : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.oneLeFinrank 1 (u - coeffEqSupport Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - coeffEqSupport Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - coeffEqSupport Ω (c n') := by
        simp only [coeffEqSupport, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have hNeInProof : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => hNeInProof n n' h (P.cEqZero_2 hC.ratFunc ?_)
    have := P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (Or.inr (h2 n P p1).1.ge) (hvImpl n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (natDegreeBound Ω ({1, u} : Finset F)).asIdealEqP := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (groupInProof_3 u hm).2
  have hdegImpl := hL.deg N hP.1
  have hg : 2 * (genusImpl Ω F : ℤ) ≤ (E N).asIdealEqP := by have := hP.2; rw [hdegImpl] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).asIdealEqP.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨evalEqZero_5, v1, v2, -, gLePow⟩ := hVolumeBound Ω F (E N) ((Finset.range k).biUnion Z)
  have spanToList := hL.size N hP.1
  refine ⟨integralIdentity_2 (wittVector_3 fun P : (Finset.range k).biUnion Z => l N P) ((pImpl Ω (E N)).map evalEqZero_5), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.valuationLeSize hP.1 dA j
  rw [ContainsSpecialLinearCharZero] at e1
  have sumSubDistribSubEqAddNegGt := hP.1.add (dA.valuationLeSize j)
  have hd' : (E (N + (j : ℚ) • A)).asIdealEqP = (E N).asIdealEqP + j * (natDegreeBound Ω ({1, u} : Finset F)).asIdealEqP := by
    rw [e1, EqnLocallyOpensToBaseData.mLeAdd, mulIdentity_852]
  have hP' : ElimInrCondition_2 L t y B (N + (j : ℚ) • A) := ⟨sumSubDistribSubEqAddNegGt, by
    rw [hL.deg _ sumSubDistribSubEqAddNegGt, hd']
    have : 0 ≤ j * (natDegreeBound Ω ({1, u} : Finset F)).asIdealEqP := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, mulLePow⟩ := d2 ν U hI
  have := hC.ratFunc_5 Ω F (E (N + (j : ℚ) • A))
  have toFunFinsupp : U = pImpl Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have valuationIdentity_8 : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.aevalIff_4 ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := mulLePow b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, w1Impl, w2Impl, submoduleExpSym, -⟩ := hVolumeBound Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have submoduleInProof_20 := submoduleExpSym (by rw [hcard, sc, hd']; omega)
  rw [← toFunFinsupp] at w1Impl w2Impl submoduleInProof_20
  obtain ⟨g1, g2⟩ := interInProof_2 L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => spanToList P
  have k1Impl := linearMapBound hA ht ev hI.1 (by rw [submoduleInProof_20]; exact g1) fun b v hvImpl =>
      (mulLeTrace fun P : s.biUnion Z => spanToList P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [w1Impl v hvImpl, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact valuationIdentity_8 n P hn b v hvImpl
  rw [submoduleInProof_20, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => eNNRealLeBall fun b => logLeNatAbs (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at k1Impl
  have k2Impl := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at k2Impl
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - coeffEqSupport Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have algebraMapIdentity_6 : U ⊓ LinearMap.ker ev = pImpl Ω (E N - evalLePow Ω p) := by
    rw [w2Impl, e1, hp, prodEqSum_14 hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ pImpl Ω (E N - evalLePow Ω p) ↔ p⁻¹ * φ ∈ pImpl Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (evalEqZero_5 ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (pImpl Ω (E N)).map evalEqZero_5 := by
    rw [Submodule.map_comp, algebraMapIdentity_6]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have k3 := submoduleEqBotIffLe hA ht (ν' := wittVector_3 fun P : (Finset.range k).biUnion Z => l N P)
    (evalEqZero_5 ∘ₗ LinearMap.mulLeft Ω p⁻¹) (degreeInProof hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (degreeInProof hA ht (interInProof_2 L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => spanToList P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at k3; linarith
  · have m := (hq v).mp (algebraMapIdentity_6 ▸ hv')
    refine (mulLeTrace fun P : (Finset.range k).biUnion Z => spanToList P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.oneLeFinrank 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.oneLeFinrank 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.algebraMapInProof_3 hC.unfoldVAdd q.1 q'.1, by
          rw [P.1.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.valuationIdentityIffExp hC.unfoldVAdd).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := hvImpl n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.addValuationWithTop Ω F P.1 0 _ _ (P.1.leTransInProof zero_le_one q)
            (P.1.algebraMapInProof_4 hC.ratFunc (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := valuationIdentity_8 n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hpP.1
      (aevalIff_24 hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ pImpl Ω (E N) ⊓ LinearMap.ker evalEqZero_5 := ⟨(hq v).mp (algebraMapIdentity_6 ▸ hv'), h0⟩
    rw [v2, hC.arithmeticCondition_5 Ω F _ (by
      rw [gLePow, hcard, Finset.card_range]
      have : (E N).asIdealEqP < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end Arithmetic.Parshin.LatticeChernInequality
