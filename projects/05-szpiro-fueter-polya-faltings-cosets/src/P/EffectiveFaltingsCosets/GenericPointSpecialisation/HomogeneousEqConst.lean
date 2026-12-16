module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubsetAdjoinIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.MemVaddSetIffNegVaddMemVaddMemVaddTheory
open NumberField MvPolynomial LogForms Pointwise
variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem constEqC_2 (c : S.G.Point S.E) : S.const S.E c = c := by
  have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (Point.repInProof c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact Point.SrcCompatAevalIffTgtData.ext this (Point.repInProof c)

private theorem wittVectorIdentity_12 (f : K →ₐ[S.E] L) (c : S.G.Point S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold UltrafilterTendstoTendstoCharZero.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.hIdentity, e]

private theorem homogeneousEqP (P : S.G.Point K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof P)) (Point.repInProof P)

theorem supportMatrixIdentity_2 (P : S.G.Point K) (b : S.G.Point S.E) : S.supportMatrix (P + S.const K b) = b +ᵥ S.supportMatrix P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := OfSubEqualizerTheory.constSpecialises S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [constEqC_2, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := OfSubEqualizerTheory.constSpecialises S hp b
    have e : -b + p + S.const S.E b = p := by rw [constEqC_2]; abel
    rw [e] at this
    exact this

private theorem aevalEqZ (F : IntermediateField S.E K) {n : Type} (v : n → K) (hvImpl : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hvImpl i)

private theorem intermediateFieldBound_12 {Q : S.G.Point K} {x ξ : Fin (S.r + 1) → K} (hx : Q.SrcCompatAevalIffTgtData x)
    (c : S.G.Point S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).SrcCompatAevalIffTgtData ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (Point.repInProof c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).SrcCompatAevalIffTgtData w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have withZeroInProof : ∀ m, w m ∈ F := fun m => aevalEqZ S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, inrInProof_41⟩ := hw.existsAlgebraMapRange hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun inrInProof_41 b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [inrInProof_41, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (withZeroInProof b)) (withZeroInProof m)

theorem supportMatrixIff (P : S.G.Point K) (b : S.G.Point S.E) :
    b ∈ S.addSubgroupPoint P ↔ ∀ p ∈ S.supportMatrix P, p + b ∈ S.supportMatrix P := by
  change b +ᵥ S.supportMatrix P = S.supportMatrix P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.supportMatrix P ⊆ S.supportMatrix P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.supportMatrix P
      rw [add_comm]
      exact h p hp
    have h1 : P.Specialises S.E (P + S.const K b) := by
      rw [← OfSubEqualizerTheory.supportMatrixIffSpecialises]
      intro q e hq hvan
      refine (OfSubEqualizerTheory.supportMatrixIffSpecialises S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => hvan p (hsub ?_)
      rwa [← supportMatrixIdentity_2]
    obtain ⟨b0Impl, ξ, x, homogeneousInProof_2, hpx, hRepIdentity, hxc, -⟩ := h1.exists_etaleChart S.homogeneous
    have hle := intermediateFieldBound_12 S hpx b (by rw [add_sub_cancel_right]; exact homogeneousInProof_2) hRepIdentity.2.1
    have h2 : (P + S.const K b).Specialises S.E P := h1.specialisesInProof_2 homogeneousInProof_2 hpx hRepIdentity.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← supportMatrixIdentity_2]
    exact h2.trans hp

theorem GeneratesInProof.homogeneousEqConst {P : S.G.Point K} (h : S.GeneratesInProof P) :
    ∃ τ : Multiplicative (S.addSubgroupPoint P) →* (K ≃ₐ[S.E] K), ∀ b : S.addSubgroupPoint P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have hspImpl : ∀ b : S.addSubgroupPoint P, P.Specialises S.E (P + S.const K b) ∧ (P + S.const K b).Specialises S.E P := by
    intro b
    have hl : S.supportMatrix (P + S.const K b) = S.supportMatrix P := by
      rw [supportMatrixIdentity_2]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← OfSubEqualizerTheory.supportMatrixIffSpecialises, ← hl, OfSubEqualizerTheory.supportMatrixIffSpecialises]
      exact fun q e hq h0 => h0
    · rw [← OfSubEqualizerTheory.supportMatrixIffSpecialises, hl, OfSubEqualizerTheory.supportMatrixIffSpecialises]
      exact fun q e hq h0 => h0
  choose F hF using fun b => OfSubEqualizerTheory.GeneratesInProof.subsetAdjoinIdentity S h (hspImpl b).1 (hspImpl b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => OfSubEqualizerTheory.GeneratesInProof.fEqG_9 S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.hIdentity, hF c, map_add, hF b, wittVectorIdentity_12, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have hzeroImpl : F 0 = AlgHom.id S.E K := OfSubEqualizerTheory.GeneratesInProof.fEqG_9 S h (by
    rw [hF 0, homogeneousEqP, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.addSubgroupPoint P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, hzeroImpl]) (by rw [hcomp, neg_add_cancel, hzeroImpl])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [hzeroImpl]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.MemVaddSetIffNegVaddMemVaddMemVaddTheory
