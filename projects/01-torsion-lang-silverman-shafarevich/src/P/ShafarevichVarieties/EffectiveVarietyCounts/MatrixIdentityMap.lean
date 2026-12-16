import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.RegularPluriforms.FieldRangeEqTopTopUnique
import P.ShafarevichVarieties.EffectiveVarietyCounts.TopIsHomogeneousOne
import P.ShafarevichVarieties.EffectiveVarietyCounts.Count
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces ProjectiveVarieties.B ProjectiveVarieties.BirationalCase DegreeEqOneIffMulEqZeroIffRightTheory
open IntermediateField hiding map

theorem DegreeEqOneIffMulEqZeroIffRightTheory.toPIdentity {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {P : Ideal (AddSubmonoidSubmoduleCarrier N Ω)} {x : Fin N → R} {x' : Fin N → R'}
    (h : IsFunctionField P x) (h' : IsFunctionField P x') : Nonempty (R ≃ₐ[Ω] R') := by
  have e : ∀ f m, IsHomogeneous f m → (aeval x f = 0 ↔ aeval x' f = 0) := fun f m q => (h.1 f m q).symm.trans (h'.1 f m q)
  have z : ∀ l, x l = 0 ↔ x' l = 0 := fun l => by simpa using e (X l) 1 (isHomogeneous_X _ _)
  by_cases n : ∃ l, x l ≠ 0
  · obtain ⟨l, n⟩ := n
    have n' := mt (z l).2 n
    refine CardCondition_7.topEqAlg (CardCondition_7.idealEqLog n h.2) (CardCondition_7.idealEqLog n' h'.2) fun f => ?_
    obtain ⟨g, p, q⟩ := CardCondition_7.hmgImpl l f
    exact (q R x n).symm.trans ((e g _ p).trans (q R' x' n'))
  · have k : ∀ l, x l = 0 := fun l => by_contra fun r => n ⟨l, r⟩
    refine CardCondition_7.topEqAlg (y := (0 : Fin N → R)) (y₂ := (0 : Fin N → R')) (top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, k]⟩)))
      (top_unique (h'.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, (z i).1 (k i)]⟩))) fun f => by simp

theorem matrixIdentityMap : ConductorGenConditionEffectiveData → IdealBirationalCaseCondition → IdealCardCondition_2 → IdealAlgebraicClosureCondition → NumberFieldIsAlgClosureCondition_4 → CharZeroIsAlgClosureCondition → ComputableSizedCondition_2.ComputableNumberFieldCondition := by
  intro o ⟨c₁, p₁, h₁⟩ ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ mapDomainEqDegree
  have ad := fun f g a b => ((o.searchInProof f g).2 a b).1
  have matrixIdentity_5 := fun f g a b => ((o.searchInProof f g).2 a b).2.1
  refine ⟨fun σ => c₁ σ + (c₂ σ + (c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ)), ad _ _ p₁ (ad _ _ p₂ (ad _ _ (matrixIdentity_5 _ _ (p₄.comp (ad _ _ .id p₃))
    (ad _ _ (matrixIdentity_5 _ _ (.const 2) p₃) (.const 1))) (matrixIdentity_5 _ _ p₃ p₃))), ?_⟩
  rintro N n d K _ _ S _ rfl
  obtain ⟨mvPolynomialInProof, k1Impl, k2Impl⟩ := idealPos S
  generalize hσ : N + d + finrank ℚ K = σ
  refine ⟨fun I g => ?_, ?_⟩
  · obtain ⟨L, R, _, _, _, _, _, x, t, χ, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := h₁ σ N n d K S hσ.le I g
    exact ⟨L, R, _, ‹_›, _, _, _, x, t, χ, a1.trans le_self_add, a2, a3, a4Impl, ackBound_2, ackBound_3.trans le_self_add,
      fun α => (a7 α).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) (zero_le_one.trans k1Impl))⟩
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ.le
  refine (countImpl (s := Birational K) (Real.exp_pos ((c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) * EffectiveCase.cond S)).le t2 fun J minSqrt => ?_).imp fun U u =>
    ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul, ← Nat.cast_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_add_self) (zero_le_one.trans k1Impl))
  by_cases ex : ∃ I, Birational (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ.le J R z minSqrt hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) mvPolynomialInProof
  obtain ⟨𝓛, l1, l2Impl⟩ := h₄ (σ + c₃ σ) K (AlgebraicClosure K) _ (by omega) m0
  have totalDegreeIffEval : ∀ {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} {x : Fin N → R} {W : IntermediateField K R}, IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, IsFunctionField (I.map (map (algebraMap K K))) y :=
    fun h w => transitionMapImpl h (o.field N K _ _).1 (fun f m q c => CardCondition_7.submoduleMemSubring q c _) w
  obtain ⟨U, u1, primrecGtUnpair⟩ := comapEqValuation (p := fun (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (W : IntermediateField K R) => IsSmoothIsSaturatedCondition n d S I ∧ ∃ x : Fin N → R,
      IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (mapDomainEqDegree K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 (fun L r => l2Impl L (r.trans (Nat.cast_le.2 le_add_self))) a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(totalDegreeIffEval h w).elim fun y q => CardCondition_7.intermediateFieldEqTop_2 q.2, fun a q => by
          obtain ⟨b, r⟩ := aMemIntermediateField h (q.algHom W.val) (IntermediateFieldSubgroupEquiv.mvPolynomialEqEval (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.effectiveInProof_11 N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, ackBound (abs_nonneg _) k1Impl k2Impl a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := DegreeEqOneIffMulEqZeroIffRightTheory.toPIdentity h' hz
  obtain ⟨I', m, -, y, q, w⟩ := primrecGtUnpair I _ ⟨g, _, valuationStrictBound e h, rfl⟩
  obtain ⟨s, s1⟩ := totalDegreeIffEval (valuationStrictBound e h) rfl
  obtain ⟨s', s2⟩ := totalDegreeIffEval q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ProjectiveVarieties.C
