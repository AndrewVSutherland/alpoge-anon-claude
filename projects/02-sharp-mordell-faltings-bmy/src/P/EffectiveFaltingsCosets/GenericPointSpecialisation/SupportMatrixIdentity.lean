module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HcHomogeneous
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HgenMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero)

private theorem isAlgClosedInProof_4 {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem lamIdentity_45 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (mvPolynomialInProof_1020 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, mvPolynomialInProof_1020 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, mvPolynomialInProof_1020 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, mvPolynomialInProof_1020 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, mvPolynomialInProof_1020 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v hvImpl => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at hvImpl
    rw [LinearMap.mem_ker, hK]
    exact h v hvImpl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem subIdentity_132 (D : Derivation S.E K K) (A B : S.G.Point K) :
    S.homogeneousRestrictScalars D (A - B) = S.homogeneousRestrictScalars D A - S.homogeneousRestrictScalars D B := by
  funext a
  simp [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_sub]

private theorem lamIdentityLam {p : ℕ} {P : S.G.Point K} {δ : S.G.Point L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.homogeneousRestrictScalars D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.homogeneousRestrictScalars D δ b = 0) : S.StepSubmoduleSystemCondition P δ := by
  intro mvPolynomialInProof_1020 expInProof_154 D
  obtain ⟨c, hcb⟩ := lamIdentity_45 lam mvPolynomialInProof_1020 fun v hvImpl => expInProof_154 v ((hc v).1 hvImpl)
  calc ∑ b, mvPolynomialInProof_1020 b • S.homogeneousRestrictScalars D δ b = ∑ b, ∑ i, c i • (lam i b • S.homogeneousRestrictScalars D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.homogeneousRestrictScalars D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem homogeneousIff {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.Point K₀) (δ : S.G.Point L) :
    S.StepSubmoduleSystemCondition (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.StepSubmoduleSystemCondition P₀ δ := by
  simp only [UltrafilterTendstoTendstoCharZero.StepSubmoduleSystemCondition, S.derivationIff]

private theorem homogeneousIdentity_5 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.Point K₀) :
    S.addSubgroupPoint (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.addSubgroupPoint P₀ := by
  rw [UltrafilterTendstoTendstoCharZero.addSubgroupPoint, UltrafilterTendstoTendstoCharZero.addSubgroupPoint, S.supportMatrixIdentity]

private theorem specialisesInProof_9 {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises C p) :
    P.Specialises S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem pointMemSupportMatrix_2 {P : S.G.Point K} (h : P.Specialises S.E (0 : S.G.Point L)) :
    (0 : S.G.Point S.E) ∈ S.supportMatrix P := by
  have h0 : (0 : S.G.Point S.E) ∈ S.supportMatrix (0 : S.G.Point L) := by
    have := S.supportMatrixIdentity (Algebra.ofId S.E L) (0 : S.G.Point S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact LogForms.Point.Specialises.trans h h0

private theorem homogeneousEqSum_2 {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.Point K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.homogeneousRestrictScalars D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous P
  have hfo : S.ω.AevalCondition o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [CharZeroMvPolynomialCondition.aevalIdentity_21, ho.2.2 j, map_zero]⟩
  have hvImpl : ∀ (D : Derivation S.E K K) b, S.homogeneousRestrictScalars D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, S.G.evalIdentity_11 S.homogeneous b _ hx ho]
    simp [LogForms.value]
  have hv' : ∀ b, S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, S.G.evalIdentity_11 S.homogeneous b _ (S.G.pointGtHIdentityGt S.homogeneous _ hx) hfo]
    simp only [LogForms.value, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      CharZeroMvPolynomialCondition.aevalIdentity_21 (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [hvImpl, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have hD'' : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, hD'', RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem CharZeroPointLamGData.supportMatrixIdentity_3 (hsub : PointGeneratesCondition_2) (halImpl : PointGeneratesCondition) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.CharZeroPointLamGData g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.Point C} {η : Fin (S.r + 1) → C} (hη : S.ω.AevalCondition o η) (hQ : Q.SrcCompatAevalIffTgtData η)
    (hspec : MvPolynomialAevalCondition_3 C ξ η) :
    ∃ H : AddSubgroup (S.G.Point S.E),
      S.supportMatrix (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.addSubgroupPoint P := by
  classical
  set matrixInProof_958 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - matrixInProof_958 with hδ
  haveI : IsAlgClosed C := isAlgClosedInProof_4 _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.generatesEqP P
  have hstab : S.addSubgroupPoint P = S.addSubgroupPoint P₀ := by rw [← hP₀]; exact S.homogeneousIdentity_5 _ _
  have hFilterIdentity_4 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.Point L), S.StepSubmoduleSystemCondition P δ' ↔ S.StepSubmoduleSystemCondition P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.homogeneousIff _ _ _
  have hPQ : P.Specialises C matrixInProof_958 := by
    refine (LogForms.Point.aevalEqZero_5 Γ.hasImpl (S.G.pointGtHIdentityGt S.homogeneous _ hQ) Γ.mvPolynomialInProof_35.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have logHeightInProof_11 : P.Specialises C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with hLe_2
  have hByIdentity_414 : S.StepSubmoduleSystemCondition P δ' := by
    refine S.lamIdentityLam Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.homogeneousEqSum_2 (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.homogeneousEqSum_2 (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [hLe_2, subIdentity_132]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have hValueNonneg_5 : (0 : S.G.Point S.E) ∈ S.supportMatrix δ' := by
    have := S.G.restrictScalarsSpecialises S.homogeneous i i' hi logHeightInProof_11 logHeightInProof_11
    rw [sub_self] at this
    exact S.pointMemSupportMatrix_2 (S.specialisesInProof_9 this)
  have hMinLeRightIdentity_4 : δ'.Specialises S.E δ := S.specialisesInProof_9 (S.G.restrictScalarsSpecialises S.homogeneous i i' hi logHeightInProof_11 hPQ)
  have hLogGt : S.supportMatrix δ' ⊆ S.addSubgroupPoint P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((hFilterIdentity_4 δ').1 hByIdentity_414) c hc 0 hValueNonneg_5
    rwa [sub_zero, ← hstab] at this
  have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P) δ := by
    have := (S.supportMatrixIffSpecialises δ' δ).2 hMinLeRightIdentity_4
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (hLogGt hp)
  have hHstabIdentity_2 : S.StepSubmoduleSystemCondition P δ := (hFilterIdentity_4 δ).2 (halImpl S K₀ Ω P₀ δ hgen (hstab ▸ hclImpl))
  have hPointEqBy_3 : (0 : S.G.Point S.E) ∈ S.supportMatrix δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have hAddBound_19 : Q.Specialises C matrixInProof_958 := PointGeneratesCondition_2.specialisesToAlgHom S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.restrictScalarsSpecialises S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ hAddBound_19
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof P)) (LogForms.Point.repInProof P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = matrixInProof_958 := rfl
    rw [e1, e2, sub_self] at this
    exact S.pointMemSupportMatrix_2 (S.specialisesInProof_9 this)
  have hSupportMatrixIdentity : S.supportMatrix δ ⊆ S.addSubgroupPoint P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((hFilterIdentity_4 δ).1 hHstabIdentity_2) c hc 0 hPointEqBy_3
    rwa [sub_zero, ← hstab] at this
  have hByIdentity_512 : S.StepSubmoduleSystemCondition δ δ := by
    intro mvPolynomialInProof_1020 expInProof_154 D
    refine hHstabIdentity_2 mvPolynomialInProof_1020 (fun v hvImpl => expInProof_154 v ?_) D
    obtain ⟨D₀, hFactorialIdentity⟩ := hvImpl
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [hFactorialIdentity]
      have := ((Γ.constant v).2 ⟨D₀, hFactorialIdentity⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have hAevalGtElim : S.homogeneousRestrictScalars D₀ matrixInProof_958 = 0 := by
      funext a
      have := S.G.algebraMapIdentity_11 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, Pi.zero_apply]
      rw [this]
      have h00Impl := congrFun (PointGeneratesCondition.valueEqZero_737 S Q) a
      simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, Pi.zero_apply] at h00Impl
      rw [h00Impl, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, subIdentity_132, hFactorialIdentity, hAevalGtElim, sub_zero]
  obtain ⟨K₁, δ₀, hGenusEqCardLe, hδ₀⟩ := S.generatesEqP δ
  have hSupportMatrix : ∀ c ∈ S.supportMatrix δ, c ∈ S.addSubgroupPoint δ := fun c hc => by
    have hA : S.StepSubmoduleSystemCondition δ₀ δ := (S.homogeneousIff K₁.val δ₀ δ).1 (by rw [hδ₀]; exact hByIdentity_512)
    have := hsub S K₁ Ω δ₀ δ hGenusEqCardLe hA c hc 0 hPointEqBy_3
    rwa [sub_zero, ← S.homogeneousIdentity_5 K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.addSubgroupPoint δ → c ∈ S.supportMatrix δ := fun c hc => by
    have := (S.supportMatrixIff δ c).1 hc 0 hPointEqBy_3
    rwa [zero_add] at this
  exact ⟨S.addSubgroupPoint δ, Set.ext fun c => ⟨hSupportMatrix c, hmem c⟩, fun c hc => hSupportMatrixIdentity (hmem c hc)⟩

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
