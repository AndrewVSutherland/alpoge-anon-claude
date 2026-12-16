import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableConditionCountPData
import P.ShafarevichVarieties.EffectiveVarietyCounts.LtPowSelfPowLePowRight
import P.ShafarevichVarieties.EffectiveVarietyCounts.MatrixIdentityMap
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces ProjectiveVarieties.B ProjectiveVarieties.BirationalCase ProjectiveVarieties.C ProjectiveVarieties.C.DegreeEqOneIffMulEqZeroIffRightTheory
open IntermediateField hiding map

namespace ProjectiveVarieties.L

theorem matrixIdentityMap_2 : ConductorGenConditionEffectiveData → IdealCardCondition_3 → IdealAlgebraicClosureCondition_2 → NumberFieldIsAlgClosureCondition_5 → CharZeroIsAlgClosureCondition → IdealCardCondition := by
  intro o ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ mapDomainEqDegree
  have ad := fun f g a b => ((o.searchInProof f g).2 a b).1
  have matrixIdentity_5 := fun f g a b => ((o.searchInProof f g).2 a b).2.1
  refine ⟨fun σ => c₂ σ + (c₄ (c₃ σ) + (2 * c₃ σ + 1) + c₃ σ * c₃ σ + 1) + 1, ad _ _ (ad _ _ p₂ (ad _ _ (ad _ _ (ad _ _
    (p₄.comp p₃) (ad _ _ (matrixIdentity_5 _ _ (.const 2) p₃) (.const 1))) (matrixIdentity_5 _ _ p₃ p₃)) (.const 1))) (.const 1), ?_⟩
  intro σ N n d K _ _ S hσ
  beta_reduce
  obtain ⟨mvPolynomialInProof, k1Impl, k2Impl⟩ := idealPos S
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ
  refine (countImpl (s := Birational K) (Real.exp_pos (((2 * finrank ℚ K) ^ c₄ (c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) *
    EffectiveCase.cond S)).le t2 fun J minSqrt => ?_).imp fun U u =>
      ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans k1Impl))
    exact_mod_cast subgroupEquiv_4.ad r2 le_rfl (subgroupEquiv_4.ad r2 (subgroupEquiv_4.evalGtIdentity le_rfl (subgroupEquiv_4.integralBound r2 _)) (subgroupEquiv_4.integralBound r2 _))
  by_cases ex : ∃ I, Birational (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ J R z minSqrt hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) mvPolynomialInProof
  obtain ⟨𝓛, l1, l2Impl⟩ := h₄ (c₃ σ) K (AlgebraicClosure K) _ m0
  have totalDegreeIffEval : ∀ {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} {x : Fin N → R} {W : IntermediateField K R}, IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, IsFunctionField (I.map (map (algebraMap K K))) y :=
    fun h w => transitionMapImpl h (o.field N K _ _).1 (fun f m q c => CardCondition_7.submoduleMemSubring q c _) w
  obtain ⟨U, u1, primrecGtUnpair⟩ := comapEqValuation (p := fun (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (W : IntermediateField K R) => IsSmoothIsSaturatedCondition n d S I ∧ ∃ x : Fin N → R,
      IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (mapDomainEqDegree K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 l2Impl a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(totalDegreeIffEval h w).elim fun y q => CardCondition_7.intermediateFieldEqTop_2 q.2, fun a q => by
          obtain ⟨b, r⟩ := aMemIntermediateField h (q.algHom W.val) (C.IntermediateFieldSubgroupEquiv.mvPolynomialEqEval (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.effectiveInProof_11 N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, ackBound (abs_nonneg _) k1Impl k2Impl a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := C.DegreeEqOneIffMulEqZeroIffRightTheory.toPIdentity h' hz
  obtain ⟨I', m, -, y, q, w⟩ := primrecGtUnpair I _ ⟨g, _, valuationStrictBound e h, rfl⟩
  obtain ⟨s, s1⟩ := totalDegreeIffEval (valuationStrictBound e h) rfl
  obtain ⟨s', s2⟩ := totalDegreeIffEval q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ProjectiveVarieties.L
