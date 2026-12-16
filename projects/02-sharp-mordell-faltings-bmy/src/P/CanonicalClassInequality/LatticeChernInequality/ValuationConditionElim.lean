import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace ToLinearMapSmulEqZModAddRightData

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem pullMembership (b : FieldPointAbsoluteValueStrictData L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, coeffEqSupport Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, coeffEqSupport Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.algebraMapLeOne_2 _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem finsuppEqSum_21 (Z : Finset (PlaceImpl Ω F)) (g : PlaceImpl Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : EqnLocallyOpensToBaseData Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end ToLinearMapSmulEqZModAddRightData

theorem valuationConditionElim : LiftEtaleCoordinatesCondition_2 := by
  intro ⟨hC, hA⟩ hLe hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q q1Impl q2Impl using fun j => (hB.aevalEqAlgebraMap F y hy _ _ hS.evalIffFilter).rootIff_2 _ _ (hR j).evalIffFilter
  obtain ⟨c, a, Z, c1, rfl, c3Impl, ofNatCond⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [q1Impl])
  obtain ⟨s1, -, s2⟩ := (hLe Ω F).1 S hS
  have h1 : ∀ b : FieldPointAbsoluteValueStrictData L t, sInfValuationSubring (fun s : S => (s : F)) 1 b.1 (∑ s : S, coeffEqSupport Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨ToLinearMapSmulEqZModAddRightData.pullMembership b hS.evalIffFilter c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := ofNatCond b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, primrecGtUnpair⟩ := (v2 u).1 hu
    have wittVector := aevalIff_24 hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.aevalIff_4 ^ natDegreeBound Ω S P)) ≤ detLog (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.aevalIff_4 ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.algebraMapIdentity_12 hC e (by simpa using P.algebraMapInProof_3 hC.unfoldVAdd u1 wittVector),
      P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 u1 wittVector, map_mul, map_mul] at hP
    have h0 := (hL.size _ (submoduleInProof_139 hS) P).aIdentity b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' primrecGtUnpair).trans u4) _)
  have h2 : ∀ j, inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K (R j)) (isAlgClosedIsLocalRing K S) = -∑ P ∈ Z, eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (R j)) P b) := fun j => by
    have := (q2Impl j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show aMemB Ω (fun s : S => (s : F)) = natDegreeBound Ω S from rfl, c3Impl.2.2, ToLinearMapSmulEqZModAddRightData.finsuppEqSum_21] at this
    simp only [arithmeticInProof_9, h1, valueEqZero_15, valueEqZero_6 hA ht, zero_mul, add_zero, affineHeightImpl, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, c3Impl, fun α => ?_⟩
  have h3 : ∀ P, (eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, rootsInProof T → rootsInProof T' → (eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (T * T')) P b)) =
        (eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K T) P b)) + eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K T') P b) := fun T T' h h' => by
      have z := hL.size _ (submoduleInProof_139 h) P
      have z' := hL.size _ (submoduleInProof_139 h') P
      rw [(hL.add _ _ _ (submoduleInProof_139 h) (submoduleInProof_139 h') fun V _ => by rw [mulIdentity_151 h h', addBound_14]).2,
        ← hm.vInProof.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => mulBoundInProof_5 (z.aIdentity b).ne' (z'.aIdentity b).ne')
    have one : (eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 oneMemOneOneNeZero oneMemOneOneNeZero
    have pow : ∀ T : Finset F, rootsInProof T → ∀ n : ℕ, (eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (T ^ n)) P b)) =
        n * eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (rootsInProof.inlMemInr _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, inlIdentity_2, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, inlIdentity_2, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end Arithmetic.Parshin.LatticeChernInequality
