import P.SiegelModularVarieties.ThetaCharacteristicMaps.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

def fractionRingAlgebraMap (N : ℕ) : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrixIff {N : ℕ} {A B : matrixSymplecticGroup g ℤ} : CoreCondition N A B ↔ fractionRingAlgebraMap N A = fractionRingAlgebraMap N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem coreCondition_2 (N : ℕ) (A : matrixSymplecticGroup g ℤ) : CoreCondition N A A := matrixIff.2 rfl
theorem coreCondition_4 {N : ℕ} {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) : CoreCondition N B A := matrixIff.2 (matrixIff.1 h).symm
theorem coreCondition_3 {N : ℕ} {A B C : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) (h' : CoreCondition N B C) : CoreCondition N A C :=
  matrixIff.2 ((matrixIff.1 h).trans (matrixIff.1 h'))
theorem coreCondition {N N' : ℕ} {A B : matrixSymplecticGroup g ℤ} (d : N ∣ N') (h : CoreCondition N' A B) : CoreCondition N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem matrixIffMulAssoc {N : ℕ} {A B C D : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) (h' : CoreCondition N C D) : CoreCondition N (A * C) (B * D) := by
  rw [matrixIff] at *; rw [map_mul, map_mul, h, h']

theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem derivationIdentity_20 (A : matrixSymplecticGroup g ℤ) : derivationInProof (-A) = -derivationInProof A := by ext i j; simp [derivationInProof]
theorem mulEqOne_16 (γ : submoduleAddSubmonoid g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem mulEqOne_26 (γ : submoduleAddSubmonoid g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem mulEqOne_9 (γ : submoduleAddSubmonoid g) : (derivationInProof γ.1)⁻¹ = derivationInProof (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← mulIdentity_12, mulEqOne_16, oneIdentity_5])

section
variable (h2 : TendstoFilterCondition)
include h2
theorem arithmeticActionIdentity_9 (γ : matrixSymplecticGroup g ℤ) : arithmeticActionImpl γ = castToBlocks (derivationInProof γ) := funext fun τ => (h2 g).1 γ τ
theorem arithmeticActionMembership (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  rw [arithmeticActionIdentity_9 h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem arithmeticActionIdentity (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  simp only [arithmeticActionIdentity_9 h2]
  have : derivationInProof (δ * γ).1 = derivationInProof δ.1 * derivationInProof γ.1 := mulIdentity_12 _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem arithmeticActionEqEval (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  rw [arithmeticActionIdentity_9 h2]
  have : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := oneIdentity_5
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem inlEqOne_2 (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (γ⁻¹).1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [← arithmeticActionIdentity h2 _ _ h, inv_mul_cancel, arithmeticActionEqEval h2]
theorem arithmeticActionIdentity_2 (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 (arithmeticActionImpl (γ⁻¹).1 τ) = τ := by
  rw [← arithmeticActionIdentity h2 _ _ h, mul_inv_cancel, arithmeticActionEqEval h2]
theorem coreConditionEqArithmeticAction_2 {K : ℕ} (ε : submoduleAddSubmonoid g) (h : CoreCondition K ε.1 1 ∨ CoreCondition K ε.1 (-1)) :
    ∃ ε' : submoduleAddSubmonoid g, CoreCondition K ε'.1 1 ∧ ∀ τ ∈ pNeEval g, arithmeticActionImpl ε'.1 τ = arithmeticActionImpl ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : submoduleAddSubmonoid g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := matrixIffMulAssoc (coreCondition_2 K (-1 : matrixSymplecticGroup g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [arithmeticActionIdentity h2 _ _ hτ, arithmeticActionIdentity_9 h2 m.1]
      have : derivationInProof m.1 = -1 := by rw [← oneIdentity_5, ← derivationIdentity_20]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem evalDistinctIdentity (δ γ : submoduleAddSubmonoid g) {X : Set (Pt g)} (h : X ⊆ pNeEval g) :
    arithmeticActionImpl (δ * γ).1 '' X = arithmeticActionImpl δ.1 '' (arithmeticActionImpl γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => arithmeticActionIdentity h2 _ _ (h hτ)
theorem evalDistinctEqS (X : Set (Pt g)) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => arithmeticActionEqEval h2 τ, Set.image_id']
theorem arithmeticActionInclusion (γ : submoduleAddSubmonoid g) {X : Set (Pt g)} (h : X ⊆ pNeEval g) : arithmeticActionImpl γ.1 '' X ⊆ pNeEval g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact arithmeticActionMembership h2 γ (h hτ)
theorem arithmeticActionEqX_2 {γ : submoduleAddSubmonoid g} {X Y : Set (Pt g)} (h : X ⊆ pNeEval g) (e : arithmeticActionImpl γ.1 '' X = Y) :
    arithmeticActionImpl (γ⁻¹).1 '' Y = X := by
  rw [← e, ← evalDistinctIdentity h2 _ _ h, inv_mul_cancel, evalDistinctEqS h2]
theorem xInclusion (Γ : Subgroup (submoduleAddSubmonoid g)) (X : Set (Pt g)) : X ⊆ fixedFieldMemIcc Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (arithmeticActionEqEval h2 τ).symm⟩
theorem arithmeticActionIdentity_20 {Γ : Subgroup (submoduleAddSubmonoid g)} {γ : submoduleAddSubmonoid g} (hγ : γ ∈ Γ) {X : Set (Pt g)} (h : X ⊆ pNeEval g) :
    fixedFieldMemIcc Γ (arithmeticActionImpl γ.1 '' X) = fixedFieldMemIcc Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (arithmeticActionIdentity h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← arithmeticActionIdentity h2 _ _ (h hy), inv_mul_cancel_right]
theorem arithmeticActionIdentity_81 (Γ : Subgroup (submoduleAddSubmonoid g)) (hΓ : Γ.FiniteIndex) {X : Set (Pt g)} (h : X ⊆ pNeEval g) :
    {Z | ∃ γ : submoduleAddSubmonoid g, Z = fixedFieldMemIcc Γ (arithmeticActionImpl γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : submoduleAddSubmonoid g ⧸ Γ => fixedFieldMemIcc Γ (arithmeticActionImpl (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [evalDistinctIdentity h2 _ _ h, arithmeticActionIdentity_20 h2 (Γ.inv_mem δ.2) (arithmeticActionInclusion h2 γ h)]
theorem move (h12 : SymplecticGroupSubDepCondition) (γ : submoduleAddSubmonoid g) (𝔩 : Lie g) : ∃ lieInProof_138 : Lie g, numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138 ∧
    Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ pNeEval g, (SubSubmoduleCondition 𝔩 τ → SubSubmoduleCondition lieInProof_138 (arithmeticActionImpl γ.1 τ)) ∧
      (valuationPrimes 𝔩 τ → valuationPrimes lieInProof_138 (arithmeticActionImpl γ.1 τ)) ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ = submoduleSubmodule lieInProof_138 (arithmeticActionImpl γ.1 τ) ∧
      minpolyIdentity lieInProof_138 (arithmeticActionImpl γ.1 τ) = minpolyIdentity 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨lieInProof_138, h⟩ := a 𝔩
  obtain ⟨c1, -, c3Impl⟩ := c 𝔩 lieInProof_138 h
  refine ⟨lieInProof_138, h, c1, fun τ hτ => ?_⟩
  rw [arithmeticActionIdentity_9 h2]
  exact ⟨(c3Impl τ hτ).1, (c3Impl τ hτ).2.1, (c3Impl τ hτ).2.2.2⟩
end

theorem lieSubset (Γ : Subgroup (submoduleAddSubmonoid g)) {X Y : Set (Pt g)} (h : X ⊆ Y) : fixedFieldMemIcc Γ X ⊆ fixedFieldMemIcc Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem submoduleSubmoduleInclusion_5 (𝔩 : Lie g) (τ : Pt g) : submoduleSubmodule 𝔩 τ ⊆ pNeEval g := fun _ h => h.1

theorem arithmeticActionGtMul_3 (h4 : CoreConditionRingEquivCondition) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u) (δ : submoduleAddSubmonoid g)
    (h : CoreCondition 4 δ.1 1 ∨ CoreCondition 4 δ.1 (-1)) : SrcTgtCoreConditionToRData ρ a (arithmeticActionImpl δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem mulGt_71 (h4 : CoreConditionRingEquivCondition) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (ha : a ∈ pNeEval g) (δ : submoduleAddSubmonoid g)
    (h : CoreCondition 4 δ.1 1 ∨ CoreCondition 4 δ.1 (-1)) (m : SrcTgtCoreConditionToRData ρ (arithmeticActionImpl δ.1 a) b u) : SrcTgtCoreConditionToRData ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem coreCondition_24 {ρ : ℂ ≃+* ℂ} {a b x y : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : CoreConditionGeneralPosition ρ u N' x y) : CoreConditionGeneralPosition ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, coreCondition_3 (mv.zModIdentity N N' h0 d) (coreCondition_3 (coreCondition d c) (coreCondition_4 (m.zModIdentity N N' h0 d)))⟩
theorem coreCondition_32 {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u) (N : ℕ) : CoreConditionGeneralPosition ρ u N a b :=
  ⟨u, m, coreCondition_2 _ _⟩

theorem coreCondition_27 {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (l : MatrixZModCondition g M 𝒯) {γ : submoduleAddSubmonoid g} (h : γ ∈ adjoinLeSubmodule g M) :
    CoreCondition (2 * M) γ.1 1 ∨ CoreCondition (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.idealIdentity_2 γ h
theorem coreCondition_31 {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (l : MatrixZModCondition g M 𝒯) {γ : submoduleAddSubmonoid g} (h : γ ∈ adjoinLeSubmodule g M) :
    CoreCondition 4 γ.1 1 ∨ CoreCondition 4 γ.1 (-1) :=
  (coreCondition_27 l h).imp (coreCondition (l.2.1.mul_left 2)) (coreCondition (l.2.1.mul_left 2))

theorem existsCountable {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, hPY⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) hPY)

theorem spanBound_16 (M : ℕ) : (fun _ => 1 : Pt g → ℂ) ∈ univSubgroup M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem mulMemUnivSubgroup {M : ℕ} {f f' : Pt g → ℂ} (h : f ∈ univSubgroup M) (h' : f' ∈ univSubgroup M) :
    (fun τ => f τ * f' τ) ∈ univSubgroup M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem closedIdentity_6 {𝓕 : Set (Pt g → ℂ)} {f : Pt g → ℂ} (h : f ∈ 𝓕) : ClosedImpl 𝓕 {τ ∈ pNeEval g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem wInclusion_4 {𝓕 : Set (Pt g → ℂ)} {W : Set (Pt g)} (h : ClosedImpl 𝓕 W) : W ⊆ pNeEval g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem bSubsetY {M : ℕ} {B : Set (Pt g)} (hB : B ⊆ pNeEval g) (ne : B.Nonempty)
    (vanishingIdealEqIdeal : ∀ f ∈ univSubgroup M, ∀ f' ∈ univSubgroup M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (Pt g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, ClosedImpl (univSubgroup M) Y) (evalEqFderiv : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ univSubgroup M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear evalEqFderiv hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, spanBound_16 M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, pairIdentity, f1⟩ := ih (fun Z hZImpl => cl Z (Set.mem_insert_of_mem _ hZImpl))
        (fun Z hZImpl => hc' Z (Set.mem_insert_of_mem _ hZImpl))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, mulMemUnivSubgroup hf (hT hf'), ?_, fun h => (vanishingIdealEqIdeal f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | hZImpl) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [pairIdentity Z hZImpl τ hτ]
  obtain ⟨f, -, pairIdentity, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := evalEqFderiv hτ; pairIdentity Y hY τ h

end colIdentityMemValuationSubring
end SiegelModularVarieties
