import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ResidueMaps.MinpolyAdjoin

set_option autoImplicit false
noncomputable section
namespace UniformBounds.NonemptyOfCardLeIsAlgebraicFieldTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set
open DynamicalSetting (AlgebraicClosureCarrier)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem iSupCompFieldRange [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : PadicAlgClCondition ι) (e : I' ≃ I) : PadicAlgClCondition (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem colIdentityIdentity_39 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : colIdentity ψ ι = ∏ l, colIdentity ψ (ι ∘ equivPerm_2 l) := Fintype.prod_prod_type _
theorem colIdentityIdentity_17 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : colIdentity ψ (ι ∘ equivPerm_5 π) = ∏ l, colIdentity ψ ((ι ∘ equivPerm_2 l) ∘ π l) :=
  (colIdentityIdentity_39 ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (colIdentity ψ) (equivPermIdentity_9 π ι l))
theorem lamBound_34 (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem colIdentityEqAlgebraMap (h : ∀ i a, α (j i a) = j' i a) : α (colIdentity ψ j) = colIdentity ψ j' :=
  matrixIdentity_110 (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem colIdentityIdentity_3 (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (colIdentity ψ (j ∘ π) / colIdentity ψ j) = colIdentity ψ (j' ∘ π) / colIdentity ψ j' := by
  rw [map_div₀, colIdentityEqAlgebraMap ψ α h, colIdentityEqAlgebraMap ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem comapAdjoinLeIffMem (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (colIdentity ψ (j ∘ π) / colIdentity ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (colIdentityIdentity_3 ψ α h π).symm⟩)
end

theorem valuationLtOne {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (vAddRingChar : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : BoundedByJacobianPower D O m G (h ^ c)) (g2 : ∀ q, BoundedByJacobianPower D O m (G * x q) (h ^ c)) (continuousLinearMapInProof : ∀ π : _ → P, BoundedByJacobianPower D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : BoundedByJacobianPower D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, euImpl⟩ := valuationDistinct x O
  choose v hvImpl v0 ev using fun l => valuationDistinct (w l) O
  have h1 : BoundedByJacobianPower D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases hvImpl l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, vAddRingChar]⟩
  choose f' hf' efImpl using h2
  have h3 : BoundedByJacobianPower D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := powLeSubmodule (o := o) le_rfl C (detEqFromCols α ρ G (submoduleInProof_104 D m (h ^ c) F o) continuousLinearMapInProof C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, euImpl, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine comapIffValuation_5 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (valuePos_14 _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => efImpl l, prodIdentity_40 _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : ColIdentityCardCondition) (submoduleZMod_10 : IntermediateFieldCharZeroCondition Ω R) (ge : NumberFieldHeightOneSpectrum Ω R) (bi : IsHomogeneousBindCondition Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (permInProof_14 : PadicAlgClCondition ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (equivPerm_2 l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi _ L ι permInProof_14
  obtain ⟨e⟩ := supIdentity (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (equivPerm_2 l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (equivPerm_2 l))
  have h1 : ⨆ i, (ι ((e.trans (equivPerm_2 l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := permInProof_14.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact mvPolynomialEqAeval bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem algebraMapIdentity_18 (hP : NumberFieldSubfieldCondition) (hC : ColIdentityCardCondition) (submoduleZMod_10 : IntermediateFieldCharZeroCondition Ω R) (ge : NumberFieldHeightOneSpectrum Ω R) (bi : IsHomogeneousBindCondition Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : PadicAlgClCondition j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (permInProof_14 : PadicAlgClCondition ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ equivPerm_2 l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := zeroLocusGt F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R submoduleZMod_10 ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi _ L ι permInProof_14
  obtain ⟨α, hα⟩ := pB L _ ι (equivPerm_2 l) permInProof_14
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (equivPerm_2 l) (comapAdjoinLeIffMem ψ (α.restrictScalars F) (j' := ι ∘ equivPerm_2 l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem prodIdentity_2 {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ equivPerm_2 l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (colIdentity ψ (j ∘ π l) / colIdentity ψ j) = colIdentity ψ (ι ∘ equivPerm_5 π) / colIdentity ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => colIdentityIdentity_3 ψ (α l) (hα l) (π l), Finset.prod_div_distrib, colIdentityIdentity_17, colIdentityIdentity_39 ψ ι]
end

theorem isAlgebraicInProof_59 {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => isAlgebraicInProof_32 (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((isAlgebraicAdjoin_14 h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem rangeEqIdeal (hP : NumberFieldSubfieldCondition) (hD : IntermediateFieldIsAlgClosed) (hC : ColIdentityCardCondition) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (permInProof_13 : IntermediateFieldCharZeroCondition F Ω) (submoduleZMod_10 : IntermediateFieldCharZeroCondition Ω R) (ge : NumberFieldHeightOneSpectrum Ω R) {r : ℕ} {ψ : Fin r → R} (bi : IsHomogeneousBindCondition Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : PadicAlgClCondition j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ CharZeroCondition_3 F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → subringInProof_4 z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), TwoFamGenSymData D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • colIdentity ψ (ι ∘ π))) →
      GeneralType F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := zeroLocusGt F Ω
  have := zeroLocusGt F (Φ F ψ j)
  obtain ⟨specInProof_3, -⟩ := hP.2 Ω R submoduleZMod_10 ge B _ j pj
  obtain ⟨j0Impl, -⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := IntermediateFieldCharZeroCondition.fin (IntermediateFieldCharZeroCondition.top (Φ F ψ j) (IntermediateFieldCharZeroCondition.trans permInProof_13 specInProof_3))
  obtain ⟨θ, χ, T, hT⟩ := aevalNeEval (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, pairIdentity, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => colIdentity ψ (j ∘ π) / colIdentity ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self j0Impl]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι permInProof_14 σ _ _ z D g g0Impl isHomogeneousIdentity hg => ?_⟩
  obtain ⟨b0Impl, -⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi _ L ι permInProof_14
  choose α β hα cα hβ using algebraMapIdentity_18 (F := F) hP hC submoduleZMod_10 ge bi pj permInProof_14
  choose l1 l2Impl expLeNorm logLeMul using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC submoduleZMod_10 ge bi hs permInProof_14 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have submoduleSubfield_32 := isAlgebraicInProof_59 (top (.inl ⟨0, pos⟩)) (l2Impl _) (expLeNorm _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = colIdentity ψ (ι ∘ π) / colIdentity ψ ι :=
    ⟨fun π => ⟨colIdentity ψ (ι ∘ π) / colIdentity ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have matrixInProof_30 : adjoin F (range x) = ⊤ := adjoinEqTop_11 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have EvalEvalCondition : g • colIdentity ψ ι ≠ 0 := smul_ne_zero g0Impl b0Impl
  have submonoidInProof : (g • colIdentity ψ ι) ^ C * (∏ l, α l f) * (g • colIdentity ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ EvalEvalCondition) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 pairIdentity)) EvalEvalCondition
  have etaleLam : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → Et O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨l2Impl l, expLeNorm l, (logLeMul l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ isHomogeneousIdentity (isAlgebraicAdjoin_14 matrixInProof_30) submoduleSubfield_32 pos submonoidInProof (fun l => etaleLam (.inl l)) fun O o => ?_, submoduleSubfield_32⟩
  have h0 : ∀ π : Equiv.Perm _, BoundedByJacobianPower D O m (g • colIdentity ψ ι * (colIdentity ψ (ι ∘ π) / colIdentity ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ b0Impl]
    exact hg π O o
  have h1 : BoundedByJacobianPower D O m (g • colIdentity ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact valuationLtOne o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prodIdentity_2 α hα π]; exact h0 _) fun l => heightLogHeight (oneBound_2 _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((logLeMul l O).1 _ (oneBound_2 _ O) (heightBound (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem uniformBounds_63 : UniformBounds.SubfieldAddSubmonoidCondition := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity ge gt
  classical
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D permInProof_13 tb isHomogeneousIdentity ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ AlgebraicClosureCarrier ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, valuationBound⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, rangeInclusion_2, isTranscendenceBasisInProof_33⟩ := aevalEqRange tb A
  have := zeroLocusGt AlgebraicClosureCarrier F
  have tA : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have finrankEqLinearMap : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := tA L i hi
    exact isAlgebraicInProof_2 (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), PadicAlgClCondition ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => finrankEqLinearMap L _ i hi⟩
    by_contra q
    refine hi (valuationBound.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι permInProof_14 => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' hValuationBoundInsert => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, lieInProof_7⟩ := hP.2 Ω R isHomogeneousIdentity.fg ge L _ ι permInProof_14
    obtain ⟨α, hα⟩ := lieInProof_7 L' _ ι' ε hValuationBoundInsert
    obtain ⟨-, le, -⟩ := hC F Ω R isHomogeneousIdentity.fg ge r ψ bi (Fin s) L' ι' hValuationBoundInsert
    have n1 : IsAlgebraic (adjoin (Φ AlgebraicClosureCarrier ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨valuationBound.1 Λ L ι permInProof_14, h⟩))
    have a1 : ∀ a : Φ AlgebraicClosureCarrier ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      isAlgebraicInProof_2 (le Λ ε (comapAdjoinLeIffMem ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (lamBound_34 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (finrankEqLinearMap L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (isAlgebraicInProof_32 (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R isHomogeneousIdentity.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, h6Impl⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R isHomogeneousIdentity.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : AlgebraicClosureCarrier, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap AlgebraicClosureCarrier Ω d)) := fun d => isAlgebraicInProof_2 ((Φ F ψ j).algebraMap_mem (algebraMap AlgebraicClosureCarrier F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (h6Impl i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => isAlgebraicInProof_32 (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have a4Impl : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => isAlgebraicInProof_32 (RingHom.id B) a3 (fun x hx => isAlgebraicInProof_2 hx) (a4Impl.isAlgebraic x)⟩
  obtain ⟨M, M', hM, aevalEqZero⟩ := rangeEqIdeal hP hD hC (IntermediateFieldCharZeroCondition.top F permInProof_13) isHomogeneousIdentity.fg ge bi c hm b h4 j pj al
  obtain ⟨g, g0Impl, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, permInProof_14⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, PadicAlgClCondition ι := ⟨_, iSupCompFieldRange p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, hEvalEqBy, -⟩ := hP.2 Ω R isHomogeneousIdentity.fg ge L _ ι permInProof_14
  have mvPolynomialEval_2 : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L := IntermediateFieldCharZeroCondition.trans permInProof_13 fL
  obtain ⟨D', hTopInProof_45, -⟩ := (hF F L (IntermediateFieldCharZeroCondition.top F mvPolynomialEval_2) _ (Z (fun i : ↥Aᶜ => t i) y ι) (isTranscendenceBasisElim isTranscendenceBasisInProof_33 (hEvalEqBy κ y isHomogeneousIdentity.tb))).1
  obtain ⟨g1, g2⟩ := aevalEqZero L ι permInProof_14 _ _ D' g g0Impl hTopInProof_45 fun π O o => by
    obtain ⟨-, -, -, hSubfieldIdentity_8, -⟩ := hP.2 Ω R isHomogeneousIdentity.fg ge L _ (ι ∘ π) (iSupCompFieldRange permInProof_14 π)
    obtain ⟨D₁, f₁, -⟩ := (hF AlgebraicClosureCarrier L mvPolynomialEval_2 _ (Z t y (ι ∘ π)) (isTranscendenceBasisElim tb (hSubfieldIdentity_8 κ y isHomogeneousIdentity.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact tA L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR AlgebraicClosureCarrier F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact hTopInProof_45) e2).2 O o _ _ _).1 (hg L _ (iSupCompFieldRange permInProof_14 π) D₁ f₁ O o.transitionMapImpl)
  have algebraicIndependentElim : AlgebraicIndependent (Φ AlgebraicClosureCarrier ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (valuationBound.1 _ L ι permInProof_14) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := vEqAlgebraicIndependent (W := Φ AlgebraicClosureCarrier ψ ι) (E := Φ F ψ ι) rfl rfl rangeInclusion_2 algebraicIndependentElim
  refine ⟨Φ AlgebraicClosureCarrier ψ ι, hN AlgebraicClosureCarrier F (Φ F ψ ι) (Φ AlgebraicClosureCarrier ψ ι) φ n s rangeInclusion_2.1 top (intermediateFieldInProof_53 (E := Φ AlgebraicClosureCarrier ψ ι) rfl) ⟨mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ AlgebraicClosureCarrier ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => isAlgebraicInProof_2 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => colIdentity ψ (ι ∘ π) / colIdentity ψ ι, IsAlgebraic (adjoin Ω (Φ AlgebraicClosureCarrier ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => isAlgebraicInProof_2 (subset_adjoin Ω _ (subset_adjoin AlgebraicClosureCarrier _ h))
  exact isAlgebraicInProof_32 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformBounds.NonemptyOfCardLeIsAlgebraicFieldTheory
