import P.MixedShimuraVarieties.MixedLieSubalgebras.Restrict

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem schemeSettingExpSym (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) : SubmoduleInrInlCondition := fun g => PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (b.extInProof_13 g) (b.conjInProof_13 g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, IdealIndRenameBindData (D.θ p) (D.θ p') → D.aevalIdentity_2 p' ⊆ D.aevalIdentity_2 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, ackMembershipMembership (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.extInProof_2 g r M c 𝒯 hg).fin
  have sp : ∀ γ, baseVarInProof γ → ∀ p ∈ detEqUniv g r, D.aevalIdentity_2 (arithmeticActionImpl γ.1 p) = arithmeticActionImpl γ.1 '' D.aevalIdentity_2 p := fun γ hγ p hp => by
    rw [distLeAdd.aevalIdentity_2, ← ((traceDivisibility G l hγ (derivationLie G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (baseVarInProof_3 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← arithmeticActionIdentity G l (baseVarInProof_2 l h3) hγ h2.1, ← arithmeticActionIdentity G l hγ (baseVarInProof_2 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← arithmeticActionIdentity G l (baseVarInProof_2 l h1) hγ h2.1, ← arithmeticActionIdentity G l hγ (baseVarInProof_2 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, a4Impl, ackBound_2⟩ => ⟨W, a1, ackMembershipMembership a1.1 a2 hp (invNeZeroSmulSmul e),
    a3, a4Impl, e' ▸ ackBound_2⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (invNeZeroSmulSmul e))), fun γ hγ =>
      ⟨(closedIdentity G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, a4Impl, ackBound_2⟩ => ?_⟩⟩
  have hi := baseVarInProof_3 l hγ
  obtain ⟨-, b1Impl, b2Impl⟩ := closedIdentity G b hg D hi a1.1
  refine ⟨_, b1Impl a1, ⟨_, a2, arithmeticActionIdentity_2 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    a4Impl.trans b2Impl.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, arithmeticActionIdentity_2 G l hγ (wSubsetX_2 hV h.1)]
    exact h.1
  · have h := wSubsetX_2 a1.1 hT
    have := ackBound_2 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((closedIdentity G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (closedIdentity G b hg D hγ (cl p hp)).2.2 b2Impl.symm)

theorem replaceThreePos (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (nb : SubringClosedCondition) : NumberFieldSubmoduleCondition := fun g => PrimesPminLogPminData.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : Pt (g + r) → Pt (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ lieInProof_140 : Lie (g' + r'),
        (∀ T, IntegralIdentityLogCondition lieInProof_140 (β T) ↔ IntegralIdentityLogCondition 𝔥 T) ∧ ∀ N, TotalDegreeCondition 𝔥 N → TotalDegreeCondition lieInProof_140 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = elimBoxEq 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [elimBoxEq]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := Pt 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, a4Impl, ackBound_2, ackBound_3⟩ := h2 p hp
  obtain ⟨γ, b1Impl, T, b2Impl, rfl⟩ := ackBound_3.le (xMembership _ (yMemSubmoduleSubmodule _ (wSubsetX_2 hV a1)))
  obtain ⟨𝔨, b3Impl⟩ := existsDerivation G γ 𝔥
  obtain ⟨b4Impl, -, pointSubmoduleLePow⟩ := traceDivisibility G l (baseVarInProof_2 l b1Impl) b3Impl
  obtain ⟨-, phiInProof, phiInProof_2, -⟩ := pointSubmoduleLePow T b2Impl.1
  obtain ⟨lieInProof_140, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (boundedDegreeMembership 0) (fun T i j => by simp [e, boundedDegreeMembership]) 𝔨
  replace phiInProof := phiInProof (a4Impl.submoduleSubmoduleIff.1 b2Impl)
  refine ⟨a1, a2, lieInProof_140, (c1 _).2 phiInProof, c2 _ (prodLeDegree (b4Impl _ ackBound_2) a3), fun T' _ h => ?_⟩
  obtain ⟨T', c3Impl, rfl⟩ := phiInProof_2.ge (phiInProof.submoduleSubmoduleIff.2 ((c1 _).1 h))
  exact ackBound_3.ge ⟨γ, b1Impl, T', a4Impl.matrixIdentity_28 (a4Impl.submoduleSubmoduleIff.1 b2Impl) ▸ c3Impl, rfl⟩
end OptimalSubvarieties
