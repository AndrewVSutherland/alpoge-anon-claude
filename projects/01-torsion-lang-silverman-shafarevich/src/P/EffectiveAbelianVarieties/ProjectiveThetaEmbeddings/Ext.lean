import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.CenterInvariant
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.CanonicalHeights2
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.BasisFunHP
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.MemEquivFin
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.OptionEquivLeftEqAeval
set_option autoImplicit false

namespace CanonicalHeights.P.DifferentiableCompSymmTheory
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix CategoryTheory AlgebraicGeometry CanonicalHeights.P.NsmulMemCondTheory
variable {g h : ℕ}

theorem jointProjectiveImageZariskiClosed {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (idealInProof_2 : NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ X) : submoduleResidueField Λ X := by
  intro I _ β ⟨d, n0, valuationLtOne_3⟩ p p0 p' hValueNeZero_39 h
  obtain ⟨K, toXInProof, hK⟩ := idealInProof_2.existsValuationSubringAlgebraMap
  have co : IsOpenIsOpenConnConnData (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticAtGtPolynomial idealInProof_2.diff, fun u _ _ => idealInProof_2.ne u, ⟨K, toXInProof, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (idealInProof_2.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact idealInProof_2.imm u v c r
  obtain ⟨S, hS⟩ := IsOpenIsOpenConnConnData.ringHomIff_2 (ι := fun _ : Bool => J ⊕ I) (f := fun b z => subMemSubmodule (X z) (β z) b) co (fun b => analyticAtGtPolynomial (differentiableGt_3 idealInProof_2.diff d b))
    (fun u _ => valueNeZero_91 (idealInProof_2.ne u) (n0 u)) ⟨K, toXInProof, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := valuationLtOne_3 w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, iffImpInl.2 ⟨(idealInProof_2.inj _ _).2 l, this⟩, fun _ => (idealInProof_2.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (subMemSubmodule p p') (valueNeZero_91 p0 hValueNeZero_39)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (subMemSubmodule (X z) (β z)) (valueNeZero_91 (idealInProof_2.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, iffImpInl.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : subringMvPolynomial Ω) (o' : subringMvPolynomial W) {f : ZmultiplesCarrier (Fin g) → ZmultiplesCarrier (Fin h)} (l : MatrixCondition_7 Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (existsEncArr a) = existsEncArr (f a)) ∧ ∀ b, mapsToIdentity W (L b) = N *ᵥ mapsToIdentity Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := AlgebraicIndependentIntermediate.natDegreeNeEval_2 o
  obtain ⟨P', hP'⟩ := AlgebraicIndependentIntermediate.natDegreeNeEval_2 o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ mapsToIdentity Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem specCommRingCatEq {K : snocLast} (A : OverSpecGrpGaloisData K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : DualCondition K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) :
    cjImpl A k (AllData.Pt.map A e rfl P) = AllData.Pt.map A e rfl (γ • P) := by
  refine AllData.Pt.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.xIdentity_2 = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.xIdentity_2
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem resultantIffRoots (canonicalHeights_5 : AddSubgroupMatrixCondition_4) {K : Ground} [NumberField K] {A : Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ} (c : Embedding A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ EncArrTopEncData (avImpl A) e} (t : subringInProof_7 (avImpl A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (mapsToIdentity Ω a) = κ • Θ (mapsToIdentity Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', mvPowerSeries_3 σ (Θ (mapsToIdentity Ω a)) (Θ (mapsToIdentity Ω a')) ↔ cjImpl (avImpl A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : EncArrTopEncData (avImpl A) e → Fin m → Prop := fun P j => ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ c.U j
  let val : EncArrTopEncData (avImpl A) e → Fin m → Fin m → ℂ := fun P j i => AllData.ev P.xIdentity_2 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => AddGroupBasicOpenTheory.evalEqFderiv P.xIdentity_2 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (AllData.ev P.xIdentity_2 (c.U j)) (c.self j)).trans (AddGroupBasicOpenTheory.aevalEqOptionEquivLeft P.xIdentity_2 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => AddGroupBasicOpenTheory.optionEquivLeftEqAeval_2 P.xIdentity_2 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, aevalMemSubmodule_2, -, t2, -, univPiFinset⟩ :=
    AddGroupBasicOpenTheory.tor canonicalHeights_5 u (AllData.allData K (avImpl A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.differentiableAtGtTop (c.U j) (c.s j i)
  have ltOfLeOfNeSubAddCancel : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ mapsToIdentity Ω a)) = κ • val (j a) i := fun a i => by
    have := univPiFinset (N⁻¹ *ᵥ (N₀ *ᵥ mapsToIdentity Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), aevalMemSubmodule_2.diff.comp ((aevalIdentity_100 _).comp (aevalIdentity_100 _)), fun _ => t2 _,
    fun a a' o => (subfieldIff (σ := .refl ℂ) h0 h1 h2 h4 ltOfLeOfNeSubAddCancel (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => subfieldIff h0 h1 h2 h4 ltOfLeOfNeSubAddCancel (S := cjImpl (avImpl A) k) fun P i p => (AddGroupBasicOpenTheory.evalEqMatrix (avImpl A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := AddGroupBasicOpenTheory.surjectiveMulVec d₀ w
  obtain ⟨P, hP⟩ := AlgebraicIndependentIntermediate.natDegreeNeEval_2 t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end CanonicalHeights.P.DifferentiableCompSymmTheory
