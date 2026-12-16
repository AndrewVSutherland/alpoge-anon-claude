import P.SiegelModularVarieties.UniformOptimalBounds.UnivDimCondition
import P.SiegelModularVarieties.UniformOptimalBounds.MulVecIdentity

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.hAddIdentity_13
open SiegelModularVarieties Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmeticActionIdentity_43 (hL2 : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) ∧ arithmeticActionImpl δ.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := by
    ext i j
    simp [derivationInProof, Matrix.mul_apply]
  obtain ⟨hTotalDegreeLeS, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact hTotalDegreeLeS⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem arithmeticActionIdentity_40 (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  have honeImpl : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := by
    ext i j
    simp [derivationInProof, Matrix.one_apply]
  rw [(hL2 g).1, honeImpl, ((hL2 g).2.2.1 τ).1]

theorem invMemInvMulCancelEq (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [← (arithmeticActionIdentity_43 hL2 _ _ hτ).1, inv_mul_cancel, arithmeticActionIdentity_40 hL2]

theorem arithmeticActionIdentity_105 (hL2 : TendstoFilterCondition) {M : ℕ} {V : Set (Pt g)} (hV : ClosedImpl (univSubgroup M) V)
    (hinv : fixedFieldMemIcc (adjoinLeSubmodule g M) V = V) (γ h : submoduleAddSubmonoid g) (hh : h ∈ adjoinLeSubmodule g M) :
    arithmeticActionImpl (γ * h).1 '' V = arithmeticActionImpl γ.1 '' V := by
  have hVs : V ⊆ pNeEval g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ adjoinLeSubmodule g M, ∀ τ ∈ V, arithmeticActionImpl k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨arithmeticActionImpl h.1 τ, hmem h hh τ hτ, ((arithmeticActionIdentity_43 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨arithmeticActionImpl h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (arithmeticActionIdentity_43 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem arithmeticActionIdentity_122 (hL2 : TendstoFilterCondition) (frameInProof_20 : SymplecticGroupSubDepCondition) (γ : submoduleAddSubmonoid g) {p : Pt g} (hp : p ∈ pNeEval g)
    {𝔥 : Lie g} {N : ℕ} (hA : IntegralIdentityLogCondition 𝔥 p) (hmdImpl : minpolyIdentity 𝔥 p = sd p) (hD : MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N) :
    ∃ lieInProof_140 : Lie g, IntegralIdentityLogCondition lieInProof_140 (arithmeticActionImpl γ.1 p) ∧ minpolyIdentity lieInProof_140 (arithmeticActionImpl γ.1 p) = sd (arithmeticActionImpl γ.1 p) ∧ MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, hptImpl, hrestImpl⟩ := frameInProof_20 g _ hα
  obtain ⟨lieInProof_140, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hrestImpl 𝔥 lieInProof_140 h'
  obtain ⟨-, -, hadm, -, hFinrankEqBy_4⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨lieInProof_140, hadm hA, by rw [hFinrankEqBy_4, hmdImpl, (hptImpl p hp).2.1], hden γ rfl N hD⟩

theorem arithmeticActionIdentity_38 (hL2 : TendstoFilterCondition) (frameInProof_20 : SymplecticGroupSubDepCondition) (γ : submoduleAddSubmonoid g) {p : Pt g} (hp : p ∈ pNeEval g) :
    sd (arithmeticActionImpl γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((frameInProof_20 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem minpolyIdentityIdentity_8 (frameInProof_13 : LieSubmoduleSubmoduleCondition) (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (clsInProof_11 : LieCastCondition_2) {𝔥 : Lie g} {N : ℕ} {v : DerivationConstLinOrdCases g ℤ}
    {p q : Pt g} (hA : IntegralIdentityLogCondition 𝔥 p) (hmdImpl : minpolyIdentity 𝔥 p = sd p) (hvImpl : AddSubmonoidFormIsHomogeneousData 𝔥 N v) (hq : q ∈ pNeEval g)
    (hk : DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : IntegralIdentityLogCondition 𝔥 q ∧ minpolyIdentity 𝔥 q = sd q := by
  obtain ⟨hNormalIdentity, hdom, hdn, hda, -⟩ := (frameInProof_16 g p).2.1 𝔥 hA
  have hnq : SubSubmoduleCondition 𝔥 q := (clsInProof_11 g 𝔥 N v p hNormalIdentity hvImpl q hq).1 hk
  have hDLtQ : q ∈ existsSurjectiveMapRingHom 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hDLtQ, ?_⟩
  rw [((frameInProof_13 g 𝔥 p hNormalIdentity).2.1 q (hdom ▸ hDLtQ)).2.2, hmdImpl, hs]

theorem tEqPolynomial (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (clsInProof_11 : LieCastCondition_2) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔩 τ →
      MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N → ∃ v : DerivationConstLinOrdCases g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : Pt g} (hτ : MatrixIsSymmHermiteHermiteData c τ) {𝔥 : Lie g} {N : ℕ} (cardInProof_125 : N ≤ T)
    (hA : IntegralIdentityLogCondition 𝔥 τ) (hD : MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N) :
    ∃ v : DerivationConstLinOrdCases g ℤ, AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have hNormalIdentity : SubSubmoduleCondition 𝔥 τ := ((frameInProof_16 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, hvImpl⟩ := hC 𝔥 τ N hτ hNormalIdentity hD
  have hp : AddSubmonoidFormIsHomogeneousData 𝔥 N v := ⟨hD.1, hvImpl⟩
  refine ⟨v, hp, (clsInProof_11 g 𝔥 N v τ hNormalIdentity hp τ hA.1).2 hNormalIdentity, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast cardInProof_125
  have inlInr : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := by
  simpa [derivationInProof] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem arithmeticActionEqLinearMap (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  rw [(hL2 g).1, show derivationInProof ((1 : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 by simp [derivationInProof]]
  exact ((hL2 g).2.2.1 τ).1

theorem arithmeticActionMembership (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨hq, hspImpl, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hspImpl γ).1).2 τ hτ).1

theorem arithmeticActionIdentity_12 (hL2 : TendstoFilterCondition) (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  obtain ⟨hq, hspImpl, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, mulIdentity_12]
  exact ((hα _ (hspImpl γ).1).2 τ hτ).2.2 _ (hspImpl δ).1

theorem arithmeticActionIdentity_28 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (-γ.1) τ = arithmeticActionImpl γ.1 τ := by
  obtain ⟨hq, hspImpl, h1, hα⟩ := hL2 g
  have hm : (-1 : matrixSymplecticGroup g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : derivationInProof (-γ.1) = -1 * derivationInProof γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hspImpl γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem idealIdentityMulMemEq (hL2 : TendstoFilterCondition) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (hl : MatrixZModCondition g M 𝒯)
    {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Over Γ M) {D : Set (Pt g)} (hD : D ⊆ pNeEval g) :
    fixedFieldMemIcc Γ (fixedFieldMemIcc (adjoinLeSubmodule g M) D) = fixedFieldMemIcc Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.idealIdentity_2 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (arithmeticActionIdentity_12 hL2 γ s (hD hτ')).symm
    · let t : submoduleAddSubmonoid g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [arithmeticActionIdentity_12 hL2 γ t (hD hτ')]
      exact congrArg (arithmeticActionImpl γ.1) (arithmeticActionIdentity_28 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (adjoinLeSubmodule g M).one_mem, τ', hτ', (arithmeticActionEqLinearMap hL2 τ').symm⟩, rfl⟩

theorem arithmeticActionIdentity_39 (hL2 : TendstoFilterCondition) {M : ℕ} (hst : (adjoinLeSubmodule g M).FiniteIndex)
    (hinv : ∀ W, ClosedImpl (univSubgroup M) W → fixedFieldMemIcc (adjoinLeSubmodule g M) W = W) (Γ : Subgroup (submoduleAddSubmonoid g))
    {W : Set (Pt g)} (hW : ClosedImpl (univSubgroup M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticActionImpl γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ pNeEval g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ adjoinLeSubmodule g M, (fun τ => arithmeticActionImpl s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ adjoinLeSubmodule g M, (fun τ => arithmeticActionImpl s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticActionImpl (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticActionImpl s.1 (arithmeticActionImpl (s⁻¹).1 τ) = τ
    rw [← arithmeticActionIdentity_12 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, arithmeticActionEqLinearMap hL2]
  have := hst
  refine (Set.finite_range fun q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M => (fun τ => arithmeticActionImpl q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) γ
  refine ⟨(γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => arithmeticActionIdentity_12 hL2 γ s (hWs hτ)

theorem inrBoundIff (hL2 : TendstoFilterCondition) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Over Γ M) (S' : Set (Pt g)) :
    ArithmeticActionCondition Γ S' ↔ ∃ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ S' = F.inrBound (fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, existsSurjectiveMapRingHom 𝔥 ⊆ pNeEval g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hNeInProof, rfl⟩
    exact ⟨fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥), ⟨𝔥, hNeInProof, rfl⟩, (idealIdentityMulMemEq hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hNeInProof, rfl⟩, rfl⟩
    exact ⟨𝔥, hNeInProof, idealIdentityMulMemEq hL2 hl hΓ (hdom 𝔥)⟩

theorem powMemSpanBound (hA2 : submoduleMatrix_4) (hL2 : TendstoFilterCondition) {M : ℕ} {𝒯} (hl : MatrixZModCondition g M 𝒯) (γ : submoduleAddSubmonoid g) : ∃ (π : toLexInProof g M → toLexInProof g M) (ζ : toLexInProof g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ pNeEval g, IdealIndRenameBindData (fun i => ζ i * spanBound M τ (π i)) (spanBound M (arithmeticActionImpl γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : spanBound M (arithmeticActionImpl γ.1 τ) = s • fun i => ζ (π.symm i) * spanBound M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (arithmeticActionMembership hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem indexBound (hA2 : submoduleMatrix_4) (hL2 : TendstoFilterCondition) {M : ℕ} {𝒯} (hl : MatrixZModCondition g M 𝒯) :
    (adjoinLeSubmodule g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using powMemSpanBound hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (toLexInProof g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := toLexInProof g M → toLexInProof g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (arithmeticActionMembership hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (arithmeticActionMembership hL2 q.out⁻¹ hτ)
      rw [← arithmeticActionIdentity_12 hL2 _ _ hτ, mul_inv_cancel, arithmeticActionEqLinearMap hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [arithmeticActionIdentity_12 hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem mvPolynomialIdentity_13 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : IdealIndRenameBindData x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, TorCondition.mvPolynomialIdentity_21 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem univArithmeticAction (hA2 : submoduleMatrix_4) (hL2 : TendstoFilterCondition) {M δ : ℕ} {𝒯} (hl : MatrixZModCondition g M 𝒯) (γ : submoduleAddSubmonoid g) {V : Set (Pt g)}
    (hV : MvPolynomialEvalCondition_9 Set.univ M δ V) : MvPolynomialEvalCondition_9 Set.univ M δ (arithmeticActionImpl γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := powMemSpanBound hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ pNeEval g, ∀ P ∈ 𝒢, eval (spanBound M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (spanBound M (arithmeticActionImpl γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [mvPolynomialIdentity_13 hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨arithmeticActionMembership hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (arithmeticActionMembership hL2 γ hτ.1) P hP, invMemInvMulCancelEq hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨arithmeticActionMembership hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← arithmeticActionIdentity_12 hL2 _ _ hτ.1, mul_inv_cancel, arithmeticActionEqLinearMap hL2]⟩

theorem existsSubmoduleAnalyticAt (f : subgroupRingAut) {M : ℕ} {𝒯} {𝔉 : Pt g → Prop} {c K B ε : ℝ} (hl : MatrixZModCondition g M 𝒯) (hASImpl : MetricBallCondition_5 g M)
    (hred : ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, 𝔉 (arithmeticActionImpl γ.1 τ)) (monotoneInProof_94 : ∀ τ, 𝔉 τ → MatrixIsSymmHermiteHermiteData c τ) (hCS : FlipConditionCondition g c K) (hK1 : 1 ≤ K)
    {V : Set (Pt g)} (hV : ClosedImpl (univSubgroup M) V)
    (hC : ∀ (γ : submoduleAddSubmonoid g) (T : ℝ) (S : Finset (Pt g)) (v : Pt g → DerivationConstLinOrdCases g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ arithmeticActionImpl γ.1 '' V ∧ 𝔉 p ∧ DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ),
        MetricBallCondition τ ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ arithmeticActionImpl γ.1 '' V ∧ DifferentiableOnIccCondition (w t) (τ t))
    (r T : ℕ) (S : Finset (Pt g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) (lieMvPolynomial M p) = r ∧ ∃ N ≤ T, LieMvPolynomialCondition M (lieMvPolynomial M p) N)
    (hparImpl : ∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (spanBound M p) (spanBound M q) → p = q)
    (hcard : ((adjoinLeSubmodule g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.ClosedConditionDimCondition (pNeEval g) (spanBound M) (lieMvPolynomial M) V p := by
  classical
  have hL2 := f.coeffX
  have frameInProof_13 := f.coeffX_10
  have frameInProof_16 := f.coeffX_8
  have frameInProof_20 := f.coeffX_6
  have clsInProof_11 := f.coeffX_19
  have hCls := f.coeffX_9
  have hT2Impl := f.coeffX_18
  have coefficientNormMvPolynomial := f.coeffX_17
  obtain ⟨hstab, -, hfin, -, hclosed, hColMembership, -, -⟩ := f.submoduleMatrix_17 g M 𝒯 hl
  have hVs : V ⊆ pNeEval g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hValueNonneg_34 := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (adjoinLeSubmodule g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : submoduleAddSubmonoid g, τ ∈ pNeEval g → 𝔉 (arithmeticActionImpl γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ pNeEval g
    · obtain ⟨γ, hγ⟩ := hred τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose clsInProof_16 hPowEqAdd using hγ
  let cls : Pt g → Q := fun p => (clsInProof_16 p : Q)
  have hout : ∀ p, arithmeticActionImpl (Quotient.out (cls p)).1 '' V = arithmeticActionImpl (clsInProof_16 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) (clsInProof_16 p)
    change arithmeticActionImpl (Quotient.out (QuotientGroup.mk (clsInProof_16 p) : Q)).1 '' V = _
    rw [hh]
    exact arithmeticActionIdentity_105 hL2 hV (hColMembership V hV) _ _ h.2
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpowImpl : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set toRingHomInProof := S.filter fun p => cls p = x with hSLeStep
  have hClsEqMemFilter : ∀ p ∈ toRingHomInProof, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have hCoeffInProof_9 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, IntegralIdentityLogCondition 𝔥 (arithmeticActionImpl (clsInProof_16 p).1 p) ∧
      minpolyIdentity 𝔥 (arithmeticActionImpl (clsInProof_16 p).1 p) = sd (arithmeticActionImpl (clsInProof_16 p).1 p) ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, cardInProof_125, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (hCls g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, hmdImpl, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨lieInProof_140, h'⟩ := arithmeticActionIdentity_122 hL2 frameInProof_20 (clsInProof_16 p) hps hA hmdImpl hD
    exact ⟨lieInProof_140, N, cardInProof_125, h'⟩
  have hvImpl : ∀ τ : Pt g, ∃ v : DerivationConstLinOrdCases g ℤ, (∃ p ∈ S, τ = arithmeticActionImpl (clsInProof_16 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      IntegralIdentityLogCondition 𝔥 τ ∧ minpolyIdentity 𝔥 τ = sd τ ∧ AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = arithmeticActionImpl (clsInProof_16 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, cardInProof_125, hA, hmdImpl, hD⟩ := hCoeffInProof_9 p hp
      obtain ⟨v, hv1, hv2Impl, hOneIdentity_14⟩ := tEqPolynomial frameInProof_16 clsInProof_11 hCS le_rfl hK0
        (monotoneInProof_94 _ (hPowEqAdd p (hVs (hS p hp).1))) cardInProof_125 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, hmdImpl, hv1, hv2Impl, hOneIdentity_14⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mvPolynomialEqEval_2 hvf using hvImpl
  set S' := toRingHomInProof.image fun p => arithmeticActionImpl (clsInProof_16 p).1 p with hS'
  have hinj : Set.InjOn (fun p => arithmeticActionImpl (clsInProof_16 p).1 p) toRingHomInProof := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := hClsEqMemFilter p hp
    obtain ⟨hqS, evalDerivative_2⟩ := hClsEqMemFilter q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q hqS).1
    have hclImpl : ((clsInProof_16 p)⁻¹ * clsInProof_16 q) ∈ adjoinLeSubmodule g M := QuotientGroup.eq.1 (hpx.trans evalDerivative_2.symm)
    have hpq' : p = arithmeticActionImpl ((clsInProof_16 p)⁻¹ * clsInProof_16 q).1 q := by
      rw [(arithmeticActionIdentity_43 hL2 _ _ hqs).1, ← show arithmeticActionImpl (clsInProof_16 p).1 p = arithmeticActionImpl (clsInProof_16 q).1 q from hpq,
        invMemInvMulCancelEq hL2 _ hps]
    have := (hstab _).1 hclImpl q hqs
    rw [← hpq'] at this
    exact (hparImpl q hqS p hpS this).symm
  have hCardIdentity_42 : S'.card = toRingHomInProof.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, subgroupSubgroupEquiv_5, reflInProof_11, inlInProof_57, hw0, hrk, hCls_4⟩ := hValueNonneg_34 x (K * (T : ℝ) ^ 2) S' mvPolynomialEqEval_2
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := hClsEqMemFilter p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, hPowEqAdd p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [hCardIdentity_42]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← hpowImpl]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨hqS, evalDerivative_2⟩ := hClsEqMemFilter q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨hHq_6, -⟩ := hClsEqMemFilter q' hq'
  have hqs := hVs (hS q hqS).1
  obtain ⟨𝔥, N, hA, hmdImpl, hproj, -, -⟩ := hvf _ ⟨q', hHq_6, rfl⟩
  have hk0Impl : DifferentiableOnIccCondition ((mvPolynomialEqEval_2 (arithmeticActionImpl (clsInProof_16 q').1 q')).map (Int.cast : ℤ → ℂ)) (arithmeticActionImpl (clsInProof_16 q).1 q) := by
    have := (hCls_4 0 (Metric.mem_ball_self one_pos)).2
    rwa [inlInProof_57, hw0] at this
  have hsdImpl : sd (arithmeticActionImpl (clsInProof_16 q).1 q) = sd (arithmeticActionImpl (clsInProof_16 q').1 q') := by
    rw [arithmeticActionIdentity_38 hL2 frameInProof_20 _ hqs, arithmeticActionIdentity_38 hL2 frameInProof_20 _ (hVs (hS q' hHq_6).1), (hCoeffInProof_9 q hqS).1,
      (hCoeffInProof_9 q' hHq_6).1]
  obtain ⟨hA₁, hFrameHproj⟩ := minpolyIdentityIdentity_8 frameInProof_13 frameInProof_16 clsInProof_11 hA hmdImpl hproj
    (arithmeticActionIdentity_43 hL2 1 (clsInProof_16 q) hqs).2 hk0Impl hsdImpl
  have hA₀ : IntegralIdentityLogCondition 𝔥 (τ 0) := by rw [inlInProof_57]; exact hA₁
  have hMinpolyIdentityIdentity : minpolyIdentity 𝔥 (τ 0) = sd (τ 0) := by rw [inlInProof_57]; exact hFrameHproj
  have hJImpl := hT2Impl g M 𝒯 hl hASImpl (arithmeticActionImpl (Quotient.out x).1 '' V) 𝔥 N (mvPolynomialEqEval_2 (arithmeticActionImpl (clsInProof_16 q').1 q')) τ w
    (hclosed _ V hV) subgroupSubgroupEquiv_5 reflInProof_11 hrk hw0 hproj hA₀ hMinpolyIdentityIdentity hCls_4
  have hVx : arithmeticActionImpl (Quotient.out x).1 '' V = arithmeticActionImpl (clsInProof_16 q).1 '' V := by rw [← evalDerivative_2]; exact hout q
  rw [inlInProof_57, hVx] at hJImpl
  exact ⟨q, hqS, coefficientNormMvPolynomial g M 𝒯 hl (clsInProof_16 q) V q hVs hqs hJImpl⟩

theorem spanBoundIndex (f : subgroupRingAut) {M b δ n : ℕ} {𝒯} {𝔉 : Pt g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : MatrixZModCondition g M 𝒯) (hASImpl : MetricBallCondition_5 g M)
    (hred : ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, 𝔉 (arithmeticActionImpl γ.1 τ)) (monotoneInProof_94 : ∀ τ, 𝔉 τ → MatrixIsSymmHermiteHermiteData c τ) (hCS : FlipConditionCondition g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : UnivCastCondition g M 𝔉 C) :
    UnivDimCondition (pNeEval g) (spanBound M) (lieMvPolynomial M) (LieMvPolynomialCondition M) δ n ((adjoinLeSubmodule g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS hparImpl hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := existsSubmoduleAnalyticAt f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl hASImpl hred monotoneInProof_94 hCS hb' (hV.nontrivialTensorProduct subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (univArithmeticAction f.submoduleMatrix_17 f.coeffX hl γ hV)) r T S hT hS hparImpl h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((adjoinLeSubmodule g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end SiegelOptimalBounds.hAddIdentity_13
