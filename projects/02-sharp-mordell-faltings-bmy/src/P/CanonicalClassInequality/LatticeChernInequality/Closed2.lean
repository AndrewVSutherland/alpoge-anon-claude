import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem readConditionSubMembership (h : ∀ j, rootsInProof (S j)) (α : J →₀ ℕ) : ReadCondition L Ω (subMembership K S₀ S α) (isAlgClosedIsLocalRing K S₀ + isAlgClosedIsLocalRing K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [subMembership, addBound_14, addBound_14, readConditionGtProd h α V hV]

omit [Algebra Ω F] in
theorem sMemSubMembership (h₀ : rootsInProof S₀) (h : ∀ j, rootsInProof (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ prodsImpl S₀ S α) : s ∈ aevalNeIdeal F (subMembership K S₀ S α) V := by
  have n := rootsInProof.inlMemInr Finset.univ fun j _ => (h j).pow (α j)
  have := valuationBound_27 (h₀.mul n) V hs
  rwa [mulIdentity_151 h₀ n, ← addBound_14, ← readConditionSubMembership h α V hV] at this

theorem prodsIdentity (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    prodsImpl S₀ S (α + Finsupp.single j 1) = prodsImpl S₀ S α * S j := by
  simp only [prodsImpl, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem subMembershipIdentity_3 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    subMembership K S₀ S (α + Finsupp.single j 1) = subMembership K S₀ S α + isAlgClosedIsLocalRing K (S j) := by
  rw [subMembership, subMembership, monoIdentity_5, monoIdentity_7, add_assoc]

theorem subMembership_16 [IrreducibleSubmoduleCondition Ω F] (ihInProof_3 : ProjectiveVarietiesCondition_8) {E : IsPrimeTrdegCondition K → EqnLocallyOpensToBaseData Ω F} {l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, SubringOrderExponentTestData Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : ElimInrCondition_2 L t y B (subMembership K S₀ S α) := by
  have n := rootsInProof.inlMemInr Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := readConditionSubMembership (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((submoduleInProof_139 (h j).1).add (submoduleInProof_139 n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (submoduleInProof_139 (h j).1) (submoduleInProof_139 n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, EqnLocallyOpensToBaseData.mLeAdd]
  have h1 := ((ihInProof_3 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem finsuppAddSingle {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem closedInProof_5 : ValuationConditionJumpCondition_2 := by
  intro _ ihInProof_3 iSupConstZero_2 hTopInProof_10 finrankLog_3 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := iSupConstZero_2 L Ω K t x ht hx B hB F y hy
  have boxSubmoduleZMod : ∀ j, rootsInProof (S j) := fun j => (hW j).2.1
  choose a Z hCutEqMin hmem using fun j => hTopInProof_10 L Ω K t x ht hx B hB F y hy E l hL (S j) (boxSubmoduleZMod j) (hW j).2.2.2.1 J S boxSubmoduleZMod
  choose C hC using fun j => finrankLog_3 L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (hCutEqMin j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K (S j)) -
    inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K (S j)) (isAlgClosedIsLocalRing K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (hCutEqMin j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := subMembershipIdentity_3 (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (rootsInProof.inlMemInr Finset.univ fun j _ => (boxSubmoduleZMod j).pow (β j)) (subMembership_16 ihInProof_3 hL hW j α)
    (fun V _ => by rw [e]) (readConditionSubMembership boxSubmoduleZMod β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : subMembership K S₀ S α = isAlgClosedIsLocalRing K S₀ + mono (fun j => isAlgClosedIsLocalRing K (S j)) β - isAlgClosedIsLocalRing K (S j) := eq_sub_of_add_eq e.symm
  rw [e', subMembership]
  generalize mono (fun j => isAlgClosedIsLocalRing K (S j)) β = R at h3 ⊢
  simp only [inlIdentity_2, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (isAlgClosedIsLocalRing K (S j)) R,
    hB.symm (isAlgClosedIsLocalRing K (S j)) (isAlgClosedIsLocalRing K S₀)] at h3 h4 ⊢
  linarith

end Arithmetic.Parshin.LatticeChernInequality
