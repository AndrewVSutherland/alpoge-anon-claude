module
public import P.SmallPlaneModels.DifferentialsAndResidues.KGcMapComap

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [submoduleInProof_4 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [submoduleInProof_4 k'' G]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem finiteDimensionalIff_4 (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem EncPrimrecCondition.topEqAlg {m : EncPrimrecCondition k F k' E} (h : m.asIdealEqP = 1) : m.CharZeroMvPolynomialCondition_2 ∧ Function.Bijective m.finrankBound ∧
    genusImpl k F = genusImpl k' E ∧ (∀ Q, m.pull (mvPolynomialEqAeval (m.finrankBound Q)) = mvPolynomialEqAeval Q) ∧
    ∀ D, canonicalHeights_2 (m.pull D) = canonicalHeights_2 D := by
  classical
  have etaleLam : m.CharZeroMvPolynomialCondition_2 := fun Q => by
    have s := m.finrankBoundIdentity_14 (m.finrankBound Q)
    have f := m.sMembership (m.finrankBound Q)
    rw [h, show (∑ᶠ (Q') (_ : m.finrankBound Q' = m.finrankBound Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.valuePos i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.valuePos Q
    omega
  have inj : Function.Injective m.finrankBound := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((etaleLam.card (m.finrankBound Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have surjectiveMulVec := m.surjectiveIff_3.1 h
  have hh : ∀ D, canonicalHeights_2 (m.pull D) = canonicalHeights_2 D := fun D => by
    let j : pImpl D →+ pImpl (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.pullIff_4 D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have bjImpl : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (surjectiveMulVec g).elim fun f hf => ⟨⟨f, (m.pullIff_4 D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j bjImpl) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨etaleLam, ⟨inj, m.surjectiveFinrankBound_2⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := genusGenus (k := k') (F := E)
    refine (GenusImpl.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.pullEqDegree, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.pullEqPow, etaleLam Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem EncPrimrecCondition.mEqN_13 {m n : EncPrimrecCondition k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.finrankBound Q = n.finrankBound Q}.Infinite) :
    m = n := by
  refine EncPrimrecCondition.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((rangeStep_2 (k := k') ((map_ne_zero m.φ).2 hf)).union
    (rangeStep_2 (k := k') ((map_ne_zero n.φ).2 hf))).union
    (rangeStep_2 (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.specMapIdentity q.1.1.le
  have b := Q.specMapIdentity q.1.2.le
  rw [m.aevalIdentity_11, hσ, show m.finrankBound Q = n.finrankBound Q from hQ, ← n.aevalIdentity_11] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem submoduleInProof_4.intermediateFieldGt (L : IntermediateField k F) (hL : L ≠ ⊥) : submoduleInProof_4 k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := transcendentalIffRange.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (finiteDimensionalIff_4 (k := k) F (⟨t, t1⟩ : L)).2 (finiteDimensionalInProof tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem submoduleInProof_4.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : submoduleInProof_4 k L := by
  obtain ⟨t, t1, t2⟩ := submoduleInProof_4.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (finiteDimensionalIff_4 L t).1 (Module.Finite.trans F L)⟩

end AlgebraicFunctionFields.V

end
