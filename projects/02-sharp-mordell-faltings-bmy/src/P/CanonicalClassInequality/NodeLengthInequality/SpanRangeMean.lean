import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace PrimesENNRealCondition

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem hNNInProof {p q : FieldPointAbsoluteValueStrictData L t → Prop} (hp : CharZeroIsHomogeneousCondition p) (h : ∀ b, p b → q b) : CharZeroIsHomogeneousCondition q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem keyInductionOnGt (hM : BothOffVData L t) {ι : Type} (s : Finset ι) (p : ι → FieldPointAbsoluteValueStrictData L t → Prop)
    (hp : ∀ i, CharZeroIsHomogeneousCondition (p i)) : CharZeroIsHomogeneousCondition fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine hNNInProof (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem finsuppIdentity_7 {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem oneBound_300 {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (hvImpl : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (hvImpl i)

end PrimesENNRealCondition

open PrimesENNRealCondition in
theorem spanRangeMean_3 : GroundConditionCondition_3 := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.spanRange_3.mean L Ω t hB
  have hD := k.spanRange_3.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have hspanImpl : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, appendInProof_8⟩ := hD.basis ν r e (hspanImpl ▸ hν) hli
  obtain ⟨N', hNN', hHNNLevel, -⟩ := hM.level N (Finset.univ.image κ)
  have ht0Impl : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => UnivSupCondition b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ appendInProof_8 (hM.both _ _ ⟨t, ht0Impl, fun b hb => hb⟩ (keyInductionOnGt hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', hValuationIff⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v hvImpl => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← finsuppIdentity_7 v, hon v] at hvImpl
      exact fun i => Finset.sup_le_iff.1 hvImpl i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact oneBound_300 b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v hvImpl => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (hValuationIff a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [finsuppIdentity_7] at hR
    have hDetIdentityEqNormIdentity : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := finsuppIdentity_7 (fun i => γ (v i))
      rw [← this, ← hR]
      exact hvImpl
    have key := hc b' (fun i => γ (v i)) hDetIdentityEqNormIdentity
    have hNormEqLtOfLeOfLt : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have cardInProof_126 : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t hNormEqLtOfLeOfLt, hfix _ cardInProof_126]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (hHNNLevel _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end Arithmetic.Parshin.CanonicalClassInequality
