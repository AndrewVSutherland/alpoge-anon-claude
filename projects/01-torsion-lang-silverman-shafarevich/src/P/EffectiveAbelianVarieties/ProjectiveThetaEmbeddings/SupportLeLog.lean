import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AckBound
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module Additive NumberField
open Arithmetic.AbelianHeights (AbelianVariety)

theorem notInPrime.aevalEqU {K : Ground} {A : AbelianVariety K} (g : DualCondition K) (P : CanonicalHeights.RationalPointInProof A) : g • up A P = up A P := AllData.Pt.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AllData.algebraicNumbersEqAlgebraMap])

theorem supportLeLog (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (canonicalHeights_13 : CanonicalHeights.InjectiveSubringMonomialCondition) (canonicalHeights_21 : CanonicalHeights.CanonicalHeightsCondition_3) (pts : CanonicalHeights.FamIsAlgClosedCondition) (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition) (mulEqDiagonal_2 : CanonicalHeights.MatrixDimCondition) (ind : CanonicalHeights.BallAlgebraicIndependentCondition) (mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition) (gen : CanonicalHeights.SubfieldSubringCondition)
    (derivationEqTop : CanonicalHeights.AlgebraicNumbersIsAlgebraicCondition) (rat : CanonicalHeights.MvPolynomialAnalyticOnNhdCondition) : CanonicalHeights.DimGeneratesCondition_2 := by
  intro K _ A m c s hA t H t0 ge jt
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := pts _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity
  have minpolyIdentity := derivationEqTop K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, e3Impl, -⟩ := mulEqDiagonal_2 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨i1Impl, i2Impl, -, i4Impl, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, c3Impl, -⟩ := (isTranscendenceBasisEqTrdeg K A m c).2.2 s.y s.emb.isTranscendenceBasisEqTrdeg
  obtain ⟨N, inlInr_2, lamIdentity, hN⟩ := canonicalHeights_13 _ T _ s.k _ _ x _ τ minpolyIdentity K (MatrixMvPolynomialMatrixZeroLocus A) (fun γ => DistribMulAction.toAddEquiv (MatrixMvPolynomialMatrixZeroLocus A) (overSpec le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.canonInProof P ≤ t}) (17 * t) H (i4Impl e3Impl) (mul_nonneg (by norm_num) t0) jt (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 i1Impl (e1 4).2 P
      have hP' : c.canonInProof P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => notInPrime.aevalEqU _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := notInPrime.asIdealLeFinrank K N inlInr_2
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := notInPrime.mvPolynomialIffValuation e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : subalgebraEnd_2 A) (b : MatrixMvPolynomialMatrixZeroLocus A) (n' : ℕ), IsMonHom f ∧ b ∈ isAlgClosedIsLocalRing s.y (AddSubgroup.closure (up A '' {P | c.canonInProof P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, overSpec le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, b1Impl, b2Impl, b3Impl, rfl⟩ := h
        have b4Impl : overSpec le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 b2Impl) b3Impl
          (((canonicalHeights_21 (MatrixMvPolynomialMatrixZeroLocus A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (MatrixMvPolynomialMatrixZeroLocus A) (overSpec le_rfl σ)) (fun a => ⟨c1 a, (minpolyIdentity.ext L hL).ne _⟩) c2 i2Impl
            (c3Impl (overSpec le_rfl σ))).1 _).2 b1Impl)
        rw [← (mvPolynomialInProof_127 K A m c s f f1).2.1, b4Impl]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact notInPrime.ackBound _ _ _ _ _ finrank_pos s.fd.2 (canonicalHeights_6.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (canonicalHeights_6.2.1 5 _))
      ((canonicalHeights_6.2.2.1 5 _ _ le_rfl).trans ((canonicalHeights_6.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (notInPrime.ackBound_6 A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (jt 0 Fin.elim0)) t0 lamIdentity s2

end CanonicalHeights.P
