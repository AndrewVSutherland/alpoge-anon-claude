import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)

variable {D : Dt}

theorem colIdentity_5 {u u' : ℕ → FlipCondition D.n ℤ} (h : Wf D u u') : Wf D u' u :=
  ⟨fun N N' a b => (h.zModIdentity N N' a b).symm, fun N a x => (h.colIdentity N a x).symm, fun N a => (h.inv N a).symm⟩

theorem cenIff_3 {t z : MatrixMvPolynomialCondition D.n ℚ} : z ∈ D.cenImpl (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [cenIff, mulVecDotProductEq, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [matrixMapSmulEq, smul_mulVec, h, smul_zero]

theorem mulVecDotProductEq_11 (a b : MatrixMvPolynomialCondition D.n ℤ) : lamNeZero_2 D (zeroLocusGt a) (zeroLocusGt b) = (lamNeZero_2 D a b : ℤ) := by
  simp [lamNeZero_2, zeroLocusGt, isKillingDistinct, mulVec, dotProduct]

theorem spanIff (c2 : F.C2Impl) (m0 : modelInProof_2) (k : K) (prodEqZero : SubgroupZModCondition) (c1 : MvPolynomialAlgebraicNumbers) (addBound_2 : TorsionValuationSubringCondition) (pc : submoduleInProof_14) (subgroupZMod_3 : SubringSubmoduleConditionCondition) (mapMulMulNeZeroEq : ValuationPrimesExpSymCondition) : T2Impl := by
  intro D C σ y u U t y₁ m tiImpl hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := addBound_2 D (linExpSym C) σ y y u U (c1 D C) m tiImpl
  obtain ⟨u', isUnitInProof, -⟩ := (m0 D (linExpSym C) σ y y u m).1
  have isUnitComap := mapMulMulNeZeroEq D C σ y u U m tiImpl
  obtain rfl : U = U' := by
    have b := (k D u u' isUnitInProof _ _ ((k D u u' isUnitInProof U U' a1).2.1 U U isUnitComap).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, a4Impl⟩ := a3 y₁ hw
  have comapIffValuation : SupportMonomialCondition v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := a4Impl N hN
    obtain ⟨b, hb, e3Impl⟩ := isUnitComap N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ tiImpl e1).1.le ⟨_, hb, (TorCondition.castInProof _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (e3Impl j).mul_left _
  obtain ⟨v', sigmaInProof, -⟩ := (m0 D (linExpSym C) σ y₁ x v mv).1
  obtain ⟨l1, l2Impl, -⟩ := prodEqZero D v v' sigmaInProof
  have hd := fun a h => subgroupZMod_3 D (linExpSym C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (valueEqZero_5 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U comapIffValuation p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : SupportMonomialCondition v (Submodule.span ℚ {zeroLocusGt t}) (Submodule.span ℚ {zeroLocusGt t'}) := l2Impl _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (colIdentity_5 sigmaInProof) _ _ ((k D v' v (colIdentity_5 sigmaInProof) U U ((k D v v' sigmaInProof U U comapIffValuation).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' sigmaInProof _ _ d1).2.2.2.1).1).1
    have d3 : SupportMonomialCondition v (U ⊓ D.cenImpl (Submodule.span ℚ {zeroLocusGt t})) (U ⊓ D.cenImpl (Submodule.span ℚ {zeroLocusGt t'}) ⊓ D.cenImpl (D.subDep x)) :=
      l2Impl _ _ fun b hb => by
        have e := cenIff_3.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U comapIffValuation hb.1, cenIff_3.2 ?_⟩, (cenIff_2 hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have mulLePow := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' sigmaInProof _ _ d3).1)
    exact (cenIff_2 hx.1).1 (mulLePow.ge ⟨ha, cenIff_3.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [mulVecDotProductEq_11, mulVecDotProductEq_11] at this
    exact_mod_cast this.symm

end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
