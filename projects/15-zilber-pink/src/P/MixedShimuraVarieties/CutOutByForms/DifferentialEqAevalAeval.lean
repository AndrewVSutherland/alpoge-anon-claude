import P.MixedShimuraVarieties.CutOutByForms.PolynomialParameterBounds

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl E MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le polynomialIdentity_2 integralBoundEqMin rBound monotoneNatOfLeSuccXBoundLe addIdentity_3)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem differentialEqAevalAeval (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (bl' : CharZeroGeneralTypeCondition) (al : MatrixAlgebraicNumbersCondition) {j M M' v D : ℕ} (L : matrixInProof_25 g M) (L' : matrixInProof_25 g M')
    (naturalInProof_57 : ∀ i ≤ j, matrixInProof_25 (g * i) M') {ι : elimAddCases g r M → elimAddCases g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (Pt (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : SubSubmoduleCondition 𝔩 τ₀) (hV : V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : Pt (g + r) → Fin v → ℂ} {ok : Pt (g + r) → Prop} (instProperSpaceMatrix : ∀ φ, divisorsImageImage D φ → (∃ u, φ u ≠ 0) → ∃ W, submoduleInProof_32 M W ∧ W ⊆ V ∧
      differentiableOnGtEval M W < differentiableOnGtEval M V ∧ ∃ (Θ : MvPolynomial (elimAddCases g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, divisorsImageImage D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → Pt (g + r), (∀ i, p i ∈ V ∧ p i ∈ submoduleSubmodule 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, minpolyIdentity (𝔩 ⊓ subDep (p i)) (p i) + m * (zilberPinkConjectureEqToL M V + 1) ≤ m * minpolyIdentity 𝔩 τ₀ + finrankLeMinpoly K (co M' (fromBlocksIdentity m p)) := by
  obtain ⟨⟨𝒯, finsuppAntidiagIffDegree⟩, -⟩ := b.conjInProof_5 g r M _ _ L.good
  obtain ⟨⟨finiteSet, modelInProof_6⟩, -⟩ := b.conjInProof_5 g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, p3Impl⟩ := ih (by omega) _ ((lastCasesInlGt hΦ).1 _) ⟨_, (congrArg Φ (castSuccEqY u)).trans_ne hu⟩
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, Θ, e, t1, ⟨T, t2, t3Impl⟩, univPiFinset⟩ := instProperSpaceMatrix _ ((lastCasesInlGt hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.countableDetIdentity K (co M' (fromBlocksIdentity m p))
    have toXInProof := countableInProof_6 (K := detIdentity_2 K (co M' (fromBlocksIdentity m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', q1Impl, q2Impl⟩ := (G.f.binaryPolynomial _ _ _ _ _ finsuppAntidiagIffDegree).1 W _ w1Impl (Set.countable_coe_iff.1 toXInProof)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (w2Impl q1Impl)
    have pr := (((b.extInProof_2 g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [detLogIdentity_2 _ pr] at q2Impl
    have q3Impl := (OptimalSubvarieties.JacobiForms.ackMembershipMembership w1Impl.1 hq.1 (OptimalSubvarieties.JacobiForms.computableGtSub w1Impl.1 q1Impl) pr).1 q1Impl
    obtain ⟨oneMemPow, powBoundInProof⟩ := univPiFinset q fun z => t3Impl ((q2Impl t2).2 _ ⟨e, Θ, t1, fun d => tMembership_7 ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, continuousLinearMapInProof⟩ := L.gen r (existsIntermediateFieldCountable (detIdentity_2 K (co M' (fromBlocksIdentity m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := continuousLinearMapInProof W q3Impl q2Impl
    have r2 : zilberPinkConjectureEqToL M W ≤ _ := ((G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1).2.2.2.1 _ _ q2Impl).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (finsuppAntidiagIffDegree.ne q hq.1) (finsuppAntidiagIffDegree.ne q hq.1)).2.2.2 _ kBound_11).1).trans
      (unfoldAlgebraicIndependentLe k.hRK (modelInProof_6.ne q hq.1) (finsuppAntidiagIffDegree.ne q hq.1) fun c c' => isAlgebraicInProof_5 (by rw [hι, hι]; exact algebraMapMembership_2 _ _ _ _))))
    have addBound := al.2 _ _ g r M' K (naturalInProof_57 m (by omega)) L' _ ms q hq.1
    have zMod_4 := evalEqUniv l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨w2Impl q3Impl, hq, oneMemPow⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← castSuccEqY fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using powBoundInProof
    · have : fromBlocksIdentity (m + 1) (Fin.snoc p q) = boundedDegreeMembership (fromBlocksIdentity m p) q := by rw [fromBlocksIdentity, Fin.init_snoc, Fin.snoc_last]
      have hboundaryEq : finrankLeMinpoly K (co M' (fromBlocksIdentity m p)) + finrankLeMinpoly (detIdentity_2 K (co M' (fromBlocksIdentity m p))) (co M' q) ≤ finrankLeMinpoly K (co M' (fromBlocksIdentity (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact addBound
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end OptimalSubvarieties.matrixInProof_45
