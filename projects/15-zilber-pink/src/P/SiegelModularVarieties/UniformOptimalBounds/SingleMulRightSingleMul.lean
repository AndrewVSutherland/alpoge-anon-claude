import P.SiegelModularVarieties.UniformOptimalBounds.BlockDiagonalToBlocksFromBlocks
import P.SiegelModularVarieties.UniformOptimalBounds.SpanBoundIndex

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.SingleMulRightSingleMulTheory
open SiegelModularVarieties Matrix SiegelOptimalBounds.U.IdealInjectiveCondition SiegelOptimalBounds.hAddIdentity_13 Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def evalEqUniv (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem singleIdentity_130 {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : matrixSymplecticGroup g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (coeffIdentityMapZero _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : matrixSymplecticGroup g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem submoduleIffSingle (Y : matrixSymplecticGroup g ℝ) : Y ∈ submoduleInProof_2 (evalEqUniv 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ submoduleInProof_2 𝔥 := by
  simp only [toRMemSubmodule]
  exact forall_congr' fun l => by rw [singleIdentity_130 _ (map_zero l)]; rfl
theorem toRSingleIdentity {q : Fin j → Pt g} (hq : ∀ k, q k ∈ pNeEval g) (h : SubSubmoduleCondition 𝔥 (fromBlocksIdentity q)) : SubSubmoduleCondition (evalEqUniv 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (iffMulIdentityMapMul _).1 (h.2.1 _ hA) i, fun A hA => (submoduleIffSingle _).2 ?_⟩
  have := h.2.2 _ hA
  rw [coeffMembershipOfRealGt hq, toR, singleIdentity_130 _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem valuationEqOne_6 {p : Fin j → Pt g} (hp : ∀ k, p k ∈ pNeEval g) {τ : Pt g} (h : τ ∈ pNeEval g) (k) : update p i τ k ∈ pNeEval g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem submoduleSubmoduleIffUpdate {p : Fin j → Pt g} (hp : ∀ k, p k ∈ pNeEval g) {τ τ' : Pt g} (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) :
    τ' ∈ submoduleSubmodule (evalEqUniv 𝔥 i) τ ↔ fromBlocksIdentity (update p i τ') ∈ submoduleSubmodule 𝔥 (fromBlocksIdentity (update p i τ)) := by
  have e : ofRealIdentity (fromBlocksIdentity (update p i τ')) - ofRealIdentity (fromBlocksIdentity (update p i τ)) = φ ℝ (Pi.single i (ofRealIdentity τ' - ofRealIdentity τ)) := by
    rw [coeffMembershipOfRealGt (valuationEqOne_6 hp h), coeffMembershipOfRealGt (valuationEqOne_6 hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨mulMembership_4 (valuationEqOne_6 hp h'), e ▸ (submoduleIffSingle _).1 a.2⟩, fun a => ⟨h', (submoduleIffSingle _).2 (e ▸ a.2)⟩⟩
theorem derivationInProof_83 (l2Impl : TendstoFilterCondition) (δ : Fin j → submoduleAddSubmonoid g) {lieInProof_140 : Lie (j * g)} (h : numberFieldHeight (derivationInProof (symplecticGroupMemIff_2 δ).1) 𝔥 lieInProof_140) :
    numberFieldHeight (derivationInProof (δ i).1) (evalEqUniv 𝔥 i) (evalEqUniv lieInProof_140 i) := fun A => (h _).trans (by
  rw [show derivationInProof (symplecticGroupMemIff_2 δ).1 = φ ℚ fun k => derivationInProof (δ k).1 from coeffIdentityMapZero _ _ Int.cast_zero _,
    castMatrixLinearCombination _ fun k => SymplecticGroup.symplectic_det ((l2Impl g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem valuationIdentity_6 (f : subgroupRingAut) {M : ℕ} {𝒯} (hl : MatrixZModCondition g M 𝒯) {V : Set (Pt g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (Pt g)) (hZImpl : ∀ a, ClosedImpl (univSubgroup M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (toLexInProof g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (spanBound M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (spanBound M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := hZImpl a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 p3Impl using this
  obtain ⟨q, q1Impl, q2Impl⟩ := (f.binaryPolynomial _ _ _ _ _ (f.coeffX_7 g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (toLexInProof g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q q1Impl
  obtain ⟨τ, t1, t2⟩ := p3Impl a
  exact t2 ((q2Impl t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : subgroupRingAut) (logLeMul : ModelSequenceOfBlowupsCondition) (alg : LieSubmoduleSubmoduleCondition_6) : SubringSubCondition_3 := by
  intro g j M V p k hl hV hp hk h
  have mvPolynomialInProof_9 : V ⊆ pNeEval g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ pNeEval g := fun i => mvPolynomialInProof_9 (hp i)
  have l2Impl := f.coeffX
  have ad : ∀ {G : ℕ} {x : Pt G}, x ∈ pNeEval G → IntegralIdentityLogCondition (subDep x) x := fun hx => ((logLeMul _).2.2.2.2 _ hx).1
  have inlEqMvPolynomial : ∀ {G : ℕ} {x : Pt G} {𝔪}, IntegralIdentityLogCondition 𝔪 x → SubSubmoduleCondition 𝔪 x := fun hx => ((f.coeffX_8 _ _).2.1 _ hx).1
  have hMinpolyIdentityIdentity_4 : ∀ i, k ≤ minpolyIdentity (evalEqUniv (subDep (fromBlocksIdentity p)) i) (p i) := fun i => by
    choose 𝔪 hIdealDivisibility using fun γ : submoduleAddSubmonoid (j * g) => (f.coeffX_6 _ _ ((l2Impl _).2.1 γ).1).1 (subDep (fromBlocksIdentity p))
    let Y : submoduleAddSubmonoid (j * g) → Pt g → Prop := fun γ τ => τ ∈ pNeEval g ∧ IntegralIdentityLogCondition (𝔪 γ) (fromBlocksIdentity (update p i τ)) ∧
      minpolyIdentity (𝔪 γ) (fromBlocksIdentity (update p i τ)) = sd (fromBlocksIdentity p)
    have oneLeMulOfOneLeOfOneLe : ∀ γ τ, Y γ τ → SubSubmoduleCondition (evalEqUniv (𝔪 γ) i) τ := fun γ τ y => by
      simpa using toRSingleIdentity (i := i) (valuationEqOne_6 hs y.1) (inlEqMvPolynomial y.2.1)
    haveI : Countable (matrixSymplecticGroup (j * g) ℤ) := inferInstanceAs (Countable (idealMvPowerSeries_2 (j * g) → idealMvPowerSeries_2 (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := valuationIdentity_6 f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule (evalEqUniv (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (oneLeMulOfOneLeOfOneLe _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.coeffX_8 _ _).2.1 _ (ad (mulMembership_4 hs))
        obtain ⟨-, -, b1Impl, -, b2Impl⟩ := ((f.coeffX_6 _ _ ((l2Impl _).2.1 γ).1).2.2 _ _ (hIdealDivisibility γ)).2.2 x hx.1
        rw [← (l2Impl _).1, ← e] at b1Impl b2Impl
        have y : Y γ τ := ⟨mvPolynomialInProof_9 hτ, b1Impl ((a x).1 hx), b2Impl.trans ((f.coeffX_10 _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (submoduleSubmoduleIffUpdate hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (arithmeticActionEqLinearMap l2Impl τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (oneLeMulOfOneLeOfOneLe γ τ₁ y) c).trans_eq ((f.coeffX_10 _ _ _ (oneLeMulOfOneLeOfOneLe γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (submoduleSubmoduleIffUpdate hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.coeffX_10 _ _ _ (inlEqMvPolynomial y.2.1)).2.1 _ w
    have eQImpl : castToBlocks (derivationInProof (symplecticGroupMemIff_2 (update 1 i δ)).1) (fromBlocksIdentity (update p i τ₂)) = fromBlocksIdentity p := by
      rw [← (l2Impl _).1, arithmeticActionIdentity_74 l2Impl _ (valuationEqOne_6 hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact arithmeticActionEqLinearMap l2Impl _
    obtain ⟨c₁, c₂, -⟩ := (f.coeffX_6 _ _ ((l2Impl _).2.1 (symplecticGroupMemIff_2 (update 1 i δ))).1).2.1 _ w.1
    rw [eQImpl] at c₁ c₂
    have le : subDep (fromBlocksIdentity (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.coeffX_10 _ _ _ n₂).2.2.2.1 _ (inlEqMvPolynomial (ad w.1))).1.1 ((((f.coeffX_10 _ _ _ (inlEqMvPolynomial (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, submoduleBound le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := derivationInProof_83 (i := i) l2Impl _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.coeffX_6 _ _ ((l2Impl _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (l2Impl _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(submoduleIffSingle _).2 (r ⟨(submoduleIffSingle _).1 hX.1,
      (iffMapMulMapAdd (valuationEqOne_6 hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(submoduleInProof_2 (evalEqUniv (subDep (fromBlocksIdentity p)) i) ⊓ normLeSingle (p i)) ≤ finrank ℝ ↥(submoduleInProof_2 (subDep (fromBlocksIdentity p)) ⊓ normLeSingle (fromBlocksIdentity p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (iffMapMulMapAdd hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (injectiveInProof_66 _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ submoduleInProof_2 (subDep (fromBlocksIdentity p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (submoduleIffSingle _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (hMinpolyIdentityIdentity_4 i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem subIffLeExp (f : subgroupRingAut) (logLeMul : ModelSequenceOfBlowupsCondition) (alg : LieSubmoduleSubmoduleCondition_6) : SubringContainsSpecialLinear_11 := fun _ => low f logLeMul alg

end SiegelOptimalBounds.U.SingleMulRightSingleMulTheory
