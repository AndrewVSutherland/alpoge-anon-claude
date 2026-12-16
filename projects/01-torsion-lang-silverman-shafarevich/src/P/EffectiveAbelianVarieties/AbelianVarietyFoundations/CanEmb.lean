import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.PolynomialMvPolynomial
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.AckSuccRightLeAckSuccLeftIsOfFinOrder
set_option autoImplicit false

namespace CanonicalHeights.P.ZmultiplesZsmulMemTheory
theorem aevalIff : DerivationSubringCondition fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : MatrixMvPolynomialMatrixZeroLocus A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.gEqInl a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : Ground} {A : Arithmetic.AbelianHeights.AbelianVariety K} {S : Set (RationalPointInProof A)} {P : RationalPointInProof A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (RationalPointInProof A)), SubalgebraCondition R O) : GeneratesInProof S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem completionIdentity (hk : YPairCondition) (proveClosedDistanceConstraints : ValuationSubringCondition_2) (mod : CharZeroCardCondition) (matrixIdentity_63 : ElimInrGroundCondition) (can : HeightCanonCondition) (overSpec : FiniteDimensionalFinrankCondition) (fin : MvPolynomialEvalCondition_4) (var : NumberFieldSubalgebraCondition_5) (canonicalHeights_29 : DimGeneratesCondition) :
    IsTranscendenceBasisSubringCondition fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, subringMvPolynomial_3 k (x (m • a))) →
      (∀ p q, AevalNormCondition (fun m : ℤ => x (m • a)) (p * q) → AevalNormCondition (fun m : ℤ => x (m • a)) p ∨ AevalNormCondition (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * subringMonomial (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 pMemIdeal ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (proveClosedDistanceConstraints ι T x L eq.expIdentity).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, s3Impl⟩ := intermediateFieldGt (fun e R h => (SubmoduleCondition.aevalEqProd_2 Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (overSpec ι T D k R β x ξ τ M) pMemIdeal ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.expIdentity.ne a, fun a b => eq.expIdentity.add a b⟩ eq.subalgebraInProof_26
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 s3Impl
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using pMemIdeal 1)
  obtain ⟨s⟩ := matrixIdentity_63 k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (aevalIff k A _ c s o _)).trans (map_zero θ))))
  have e : c.canonInProof P = subringMonomial (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (logIdentity_2 hk σ (v1 _ s.emb.isTranscendenceBasisEqTrdeg _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold subringMonomial
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := s.emb.polynomialMvPolynomial
    have o := Set.encard_le_encard_of_injOn (f := fun b : MatrixMvPolynomialMatrixZeroLocus A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (canonicalHeights_29 k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end CanonicalHeights.P.ZmultiplesZsmulMemTheory

open CanonicalHeights.P.ZmultiplesZsmulMemTheory in
theorem CanonicalHeights.P.canonicalHeights_41 (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (proveClosedDistanceConstraints : CanonicalHeights.ValuationSubringCondition_2) (mod : CanonicalHeights.CharZeroCardCondition) (pts : CanonicalHeights.FamIsAlgClosedCondition) (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition) (matrixIdentity_63 : CanonicalHeights.ElimInrGroundCondition) (mulEqDiagonal_2 : CanonicalHeights.MatrixDimCondition)
    (ind : CanonicalHeights.BallAlgebraicIndependentCondition) (derivationEqTop : CanonicalHeights.AlgebraicNumbersIsAlgebraicCondition) (can : CanonicalHeights.HeightCanonCondition) (rat : CanonicalHeights.MvPolynomialAnalyticOnNhdCondition) (overSpec : CanonicalHeights.FiniteDimensionalFinrankCondition) (canonicalHeights_25 : CanonicalHeights.SubmoduleEncardCondition) (fin : CanonicalHeights.MvPolynomialEvalCondition_4) (var : CanonicalHeights.NumberFieldSubalgebraCondition_5) (canonicalHeights_29 : CanonicalHeights.DimGeneratesCondition)
    (tor : CanonicalHeights.TorsionPointsIsOfFinAddOrder) (canonicalHeights_39 : CanonicalHeights.TorsionPointsDimCondition) (canonicalHeights_23 : CanonicalHeights.AckCondition_3) : CanonicalHeights.TorsionPointsElimInrCondition := by
  intro cg K _ A m c
  obtain ⟨s⟩ := matrixIdentity_63 K A m c
  have inj := (isTranscendenceBasisEqTrdeg K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((aevalIff K A m c s z _).trans (aevalIff K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := pts _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity
  obtain ⟨ψ, h1, -, h3, -⟩ := mulEqDiagonal_2 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, f4, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := derivationEqTop K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, addLeVal, -⟩ := canonicalHeights_25 _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity T x τ ρ p
  obtain ⟨singleMembership, two⟩ := fin _ _ T _ Λ u H ϑ x addLeVal
  obtain ⟨b1Impl, b2Impl, -⟩ := (canonicalHeights_23 A.dim).1 (Nat.pos_of_ne_zero z)
  have n := matrixEqN d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) b1Impl (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (CanonicalHeights.up A P)) (fun P hP => ?_) ((f4 h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (singleMembership _ (ackBound_2 _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun oneLtValuation => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := canonicalHeights_39 cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := completionIdentity hk proveClosedDistanceConstraints mod matrixIdentity_63 can overSpec fin var canonicalHeights_29 _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => oneLtValuation (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.canonInProof (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.canonInProof P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact n2Impl d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) b2Impl hn o w hP (q.1 P)
