import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.MaxLePow
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module Additive NumberField
open Arithmetic.AbelianHeights (AbelianVariety)

theorem SuccNsmulCastSmulEqNsmulTheory.intermediateFieldGt {K : Ground} {A : AbelianVariety K} {m : ℕ} {c : Embedding A m} (s : EmbeddingDimAddSubgroupToOverData c) {a b : matrixInProof_25 A.dim (8 * A.dim)}
    (ha : a ∈ s.Hom) (hb : b ∈ s.Hom) : a - b ∈ s.Hom := by
  obtain ⟨⟨N, h1⟩, h2⟩ := ha
  obtain ⟨⟨N', h3⟩, h4⟩ := hb
  refine ⟨⟨N - N', fun v => ?_⟩, fun v hvImpl => sub_mem (h2 v hvImpl) (h4 v hvImpl)⟩
  obtain ⟨P, hP⟩ := s.minpolyIdentity.sg.algebraMapEqAeval
  have r : ∀ p q : ZmultiplesCarrier (Fin (8 * A.dim)), existsEncArr (p - q) = existsEncArr p - existsEncArr q := fun p q => by ext <;> simp [existsEncArr]
  rw [sub_mulVec, ← h1, ← h3, LinearMap.sub_apply, r, ← hP, map_sub]

theorem den (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (filterLab : CanonicalHeights.AckNormedAddCommGroupCondition) (indexDistinct_3 : CanonicalHeights.LieFinrankCondition) (canonicalHeights_21 : CanonicalHeights.CanonicalHeightsCondition_3) (pts : CanonicalHeights.FamIsAlgClosedCondition) (gMemAdjoin : CanonicalHeights.FiniteDimensionalSubringCondition) (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition)
    (mulEqDiagonal_2 : CanonicalHeights.MatrixDimCondition) (ind : CanonicalHeights.BallAlgebraicIndependentCondition) (mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition) (derivationEqTop : CanonicalHeights.AlgebraicNumbersIsAlgebraicCondition) (rat : CanonicalHeights.MvPolynomialAnalyticOnNhdCondition) : CanonicalHeights.IsAlgClosedMvPolynomialCondition_2 := by
  intro K _ A m c s hA B t lw ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := pts _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity
  have minpolyIdentity := derivationEqTop K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, e4, e5⟩ := mulEqDiagonal_2 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, ofNatCond_2⟩ := (isTranscendenceBasisEqTrdeg K A m c).2.2 s.y s.emb.isTranscendenceBasisEqTrdeg
  obtain ⟨u1, primrecGtUnpair⟩ := indexDistinct_3 _ T _ s.k _ _ x _ τ minpolyIdentity
  have analyticAtInProof : s.l ≠ 0 := s.un.iso.ne
  have sp := gMemAdjoin _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := SuccNsmulCastSmulEqNsmulTheory.maxLePow_9 B _ _ _ _ _ _ _ finrank_pos s.fd.2 (canonicalHeights_6.1 4 5 _ _ (Nat.le_succ 4) le_rfl)
    (le_trans (le_add_left (Nat.succ_pos 65535)) (canonicalHeights_6.2.1 5 _)) (filterLab _ (Nat.pos_of_ne_zero hA)).1 t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨z1Impl, z2Impl⟩, valuationSubringInProof_2, ad, smImpl⟩ := SuccNsmulCastSmulEqNsmulTheory.addIdentity_290 s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨SuccNsmulCastSmulEqNsmulTheory.intermediateFieldGt s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : matrixInProof_25 (8 * A.dim) (8 * A.dim), (MatrixSymCondition s.W s.W C y ∧ ∀ l ∈ submoduleInProof_19 _, y l ∈ submoduleInProof_19 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(e4 C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : matrixInProof_25 (8 * A.dim) (8 * A.dim)) (P : CanonicalHeights.RationalPointInProof A),
    (MatrixSymCondition s.W s.W C y ∧ ∀ l ∈ submoduleInProof_19 _, y l ∈ submoduleInProof_19 _) ∧ c.canonInProof P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨setOf _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have k1Impl : ∀ P, c.canonInProof P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | MatrixSymCondition s.W s.W C y' ∧ ∀ l ∈ submoduleInProof_19 _, y' l ∈ submoduleInProof_19 _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, z2Impl]; exact ⟨z1Impl, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (valuationSubringInProof_2 _ ha.1).2]; exact ⟨(valuationSubringInProof_2 _ ha.1).1, neg_mem ha.2⟩
  have k2Impl : ∀ i, ∀ R ∈ CanonicalHeights.module {P | c.canonInProof P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, y1Impl, y2, hRLeY⟩ := e5 f i hf
    obtain ⟨q1Impl, q2Impl⟩ := k1Impl P hP y (sp y y1Impl y2)
    have maxInProof : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := hRLeY
    rw [maxInProof] at q1Impl q2Impl
    rw [(hF _ (smImpl _ (e1 i).1 _).1).2.2.2.2.2 f a hf q1Impl a2, ← (mvPolynomialInProof_127 K A m c s f hf).2.2.1] at q2Impl
    exact q2Impl
  have k4 : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := smImpl _ (smImpl _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := SuccNsmulCastSmulEqNsmulTheory.evalLePow (ψ i) n0 analyticAtInProof (s.φ i b)
    have h2 := ((canonicalHeights_21 (MatrixMvPolynomialMatrixZeroLocus A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (minpolyIdentity.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (ofNatCond_2 {R | n • R ∈ CanonicalHeights.module {P | c.canonInProof P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact k2Impl i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  obtain ⟨r1, r2⟩ := primrecGtUnpair _ B S ((16 * C + 1) * max t 0) s.fd.2 lw (mul_nonneg C0 (le_max_right _ _)) (fun b hb => by
      obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (e4 C y hy.1) P
      exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩)
    fun b e p hp => minpolyIdentity.dense b e p (by
      rintro _ ⟨a, rfl⟩
      exact hΓ.le (k4 a) e p hp)
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end CanonicalHeights.P
