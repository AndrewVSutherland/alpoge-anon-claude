module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.ResidueConePoints.ProfileSpans.MatrixNonpos
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CubeModMod
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.Framework.PointHyperplaneModels.ModelAxioms.Isomorphic
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.AuxInsertEraseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

section Aux
open ArithmeticProofFramework.PrimePowerModules

theorem spanEqZero_6 {K : Type} [Field K] {W : GaussianGeometry K} {σ : Type} (s : Finset σ) :
    boxSum s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, RadialMetricAction.boxEqTop]

theorem indepGt_30 {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : MixedSampleSpace → Δ}
    (E' : Unit × T → MixedSampleSpace → ZMod m) (hEImpl : IsUniformLocal (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    IsUniformLocal (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : IsUniformLocal (E' ((), i.2)) := ((iffCardSubmoduleIndep (E := E')).1 hEImpl).1 ((), i.2)
  have submoduleMatrix_215 : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  exact Indep.mvPolynomialDvdAeval hc submoduleMatrix_215 fun d => Equiv.addRight (g i d)

theorem measurableConditionMembership_5 {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, MeasurableCondition n (b k))
    (s : Finset κ) : MeasurableCondition n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, continuousLinearMapInProof, subgroupInProof_2⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (continuousLinearMapInProof m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, subgroupInProof_2 m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem matrixEqZero_43 {Γ Δ : Type} {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z₁ x) (hu : IsFixedByStabilizer Z₂ u) : conePairing u x = 0 := by
  have h1 := IndepIsDenseTheory.matrixIdentity_51 h hN hx hu hu
  have h2 := Top.powIdentity_79 u x
  rw [RadialMetricAction.boxMidIdentityEq u x, matrixIdentity u (x ⊞₂ u), h1, matrixEqPow] at h2
  linarith

theorem spanRangeEqSpan_4 [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (coneInProof_45 : SmulBoxMatrixInfixlData ℒ)
    {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (hmem : ∀ c, MeasurableCondition n c → spanRange S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, MeasurableCondition n (b k)) (s : Finset κ) :
    spanRange S n (∑ k ∈ s, b k) E = boxSum s fun k => spanRange S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ZeroFreeHalfPlane.Cone.valueEqZero_37 S hE]
    simp [boxSum]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ZeroFreeHalfPlane.Cone.addEqCastAdd S (hb k) (measurableConditionMembership_5 b hb s) hE, ih,
      ArithmeticProofFramework.ResidueGeometry.spanIdentity_4 coneInProof_45 hk fun i _ => hmem _ (hb i)]

theorem spanIdentity_147 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i)) (ha1Impl : ∀ i j μ, a i j μ ≤ 1)
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : Loc Z) (E' : Unit × T → MixedSampleSpace → ZMod (p ^ n)) (hEImpl : IsUniformLocal (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (hJImpl : IsUniformLocal (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : conePairing (boxSum Finset.univ fun i => spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (entropyFiltration W Z) ≤ 0) :
    (boxSum Finset.univ fun i => spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ entropyFiltration W Z =
      (boxSum Finset.univ fun q : Unit × T => spanRange S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ entropyFiltration W Z := by
  classical
  set F : W.M.F := entropyFiltration W Z with hF
  set y : W.M.F := boxSum Finset.univ fun i => spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := boxSum Finset.univ fun q : Unit × T => spanRange S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, MeasurableCondition n (∑ k, a (k, q.2)) := fun q =>
    measurableConditionMembership_5 (fun k => a (k, q.2)) (fun k => ha _) _
  have hXc : ∀ i, IsUniformLocal (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => indepGt_30 E' hEImpl hi g i
  have hEcImpl : ∀ q, IsUniformLocal (E' q) := fun q => ((iffCardSubmoduleIndep (E := E')).1 hEImpl).1 q
  obtain ⟨ℒ, coneInProof_45, hmem, hNF, -⟩ := S.matrixEqZero_5 (E := E') hEImpl
  have hmemE : ∀ q c, MeasurableCondition n c → spanRange S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (ZeroFreeHalfPlane.Cone.coneSpanRange S hc)
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer Z F := submoduleMatrix_3 hZImpl
  have linkInProof_3 : IsPolarToInvariants F := matrixCondition hZImpl
  have hMatrixIdentity_202 : ∀ x ∈ ℒ, conePairing F x = 0 := fun x hx => matrixEqZero_43 hi (hNF x hx).1 (hNF x hx).2 hSubmoduleMatrixIdentity
  have hConeGenIdentity : R ∈ ℒ := coneInProof_45.coneGen.spanInProof fun q _ => hmemE q _ (hs q)
  have hny : radius y ^ 2 = ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n (a i) (a i) := by
    rw [← matrixEqPow]
    exact ZeroFreeHalfPlane.Cone.matrixEqSum S ha ha hJImpl
  have hgs : ∀ q : Unit × T, ZeroFreeHalfPlane.Cone.cardEqT p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (hs q) (hs q) (hEcImpl q),
      spanRangeEqSpan_4 S coneInProof_45 (hEcImpl q) (hmemE q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      coneInProof_45.matrixIdentity_76 (fun k _ => hmemE q _ (ha _)) (fun k _ => hmemE q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (ha _) (ha _) (hEcImpl q)
    · rw [ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (ha _) (ha _) (hEcImpl q)]
      exact hYIdentity_2 k l q.2 (Ne.symm hlk)
  have hnR : radius R ^ 2 = ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n (a i) (a i) := by
    rw [← matrixEqPow, show conePairing R R = ∑ q : Unit × T, ZeroFreeHalfPlane.Cone.cardEqT p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      ZeroFreeHalfPlane.Cone.matrixEqSum S hs hs hEImpl]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have injectiveAlgebraMap_26 : conePairing R F = 0 := by rw [matrixIdentity]; exact hMatrixIdentity_202 R hConeGenIdentity
  have logHeightInProof_9 : conePairing (R ⊞₂ F) F = radius F ^ 2 := by
    rw [IndepIsDenseTheory.matrixIdentity_51 hi (hNF R hConeGenIdentity).1 (hNF R hConeGenIdentity).2 hSubmoduleMatrixIdentity hSubmoduleMatrixIdentity, matrixEqPow]
  have hci : ∀ i, ZeroFreeHalfPlane.Cone.cardEqT p n (a i) (a i) ≤
      conePairing (spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have hq0Impl := hEcImpl ((), τ)
    have hIndepIdentity_142 : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    set c := spanRange S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := spanRange S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := boxSum (Finset.univ.erase k) fun l => spanRange S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := boxSum (Finset.univ.erase ((), τ)) fun q : Unit × T => spanRange S n (∑ l, a (l, q.2)) (E' q) with hr2Impl
    have hHmemEIdentity : c' ∈ ℒ := hmemE _ _ (ha _)
    have hConeGenIdentity_2 : r1 ∈ ℒ := coneInProof_45.coneGen.spanInProof fun l _ => hmemE _ _ (ha _)
    have hConeGenIdentity_3 : r2 ∈ ℒ := coneInProof_45.coneGen.spanInProof fun q _ => hmemE q _ (hs q)
    have e1 : R = spanRange S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, hr2Impl]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_4 coneInProof_45 (by simp) fun q _ => hmemE q _ (hs q)]
    have e2 : spanRange S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [spanRangeEqSpan_4 S coneInProof_45 hq0Impl (hmemE _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_4 coneInProof_45 (by simp) fun l _ => hmemE _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := coneInProof_45.box _ hConeGenIdentity_2 _ hConeGenIdentity_3
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.coneEq coneInProof_45 hHmemEIdentity hConeGenIdentity_2 hConeGenIdentity_3]
    set r := r1 ⊞₂ r2 with maxInProof_116
    have hsh : c ⊞₂ F = c' ⊞₂ F := by
      have key := addIdentity_10 (ZeroFreeHalfPlane.Cone.spanRange_4 S (ha (k, τ))).eqv
        (ZeroFreeHalfPlane.Cone.spanRangeGt S (ha (k, τ)) (ϱ := 1) fun μ _ => ha1Impl _ 0 μ) hq0Impl hIndepIdentity_142 (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : conePairing F (r ⊞₂ c') ≤ conePairing F r + conePairing F c' := by
      rw [hMatrixIdentity_202 _ (coneInProof_45.box _ hr _ hHmemEIdentity), hMatrixIdentity_202 _ hr, hMatrixIdentity_202 _ hHmemEIdentity]; norm_num
    have hy' : conePairing r (F ⊞₂ c') ≤ conePairing r F + conePairing r c' := by
      rw [matrixIdentity r (F ⊞₂ c'), IndepIsDenseTheory.matrixIdentity_51 hi.symm linkInProof_3 hSubmoduleMatrixIdentity (hNF _ hHmemEIdentity).2 (hNF _ hr).2,
        matrixIdentity r F, hMatrixIdentity_202 _ hr, matrixIdentity c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, hsh]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [RadialMetricAction.boxMidIdentityEq, RadialMetricAction.boxMidIdentityEq c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.expandEq hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [RadialMetricAction.boxMidIdentityEq F c']
    have hcF : conePairing c F = 0 := by
      rw [matrixIdentity]
      exact matrixEqZero_43 (hXc (k, τ)).2 ((ZeroFreeHalfPlane.Cone.spanRange_4 S (ha _)).isCentered _ (hXc (k, τ)).1)
        ((ZeroFreeHalfPlane.Cone.spanRange_4 S (ha _)).eqv.aevalEqU (hXc (k, τ)).1) hSubmoduleMatrixIdentity
    have hcrImpl : 0 ≤ conePairing c r := ZeroFreeHalfPlane.Cone.valuePos_11 S (ha _) (hXc (k, τ)).1 ((hNF _ hr).2.impMono hEImpl.1)
    have hcc : conePairing c c = ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, τ)) (a (k, τ)) := ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (ha _) (ha _) (hXc (k, τ)).1
    rw [hcomm]
    have h1 := RadialMetricAction.matrixBound c r (c ⊞₂ F)
    have h2 := Top.powIdentity_79 c F
    rw [← matrixEqPow, hcc] at h2
    linarith
  have hlowerImpl : ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n (a i) (a i) + radius F ^ 2 ≤ conePairing (y ⊞₂ F) (R ⊞₂ F) := by
    rw [matrixIdentity]
    have h1 := RadialMetricAction.matrixBound (R ⊞₂ F) y F
    have h2 : ∑ i, conePairing (R ⊞₂ F) (spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ conePairing (R ⊞₂ F) y :=
      ArithmeticProofFramework.ResidueGeometry.matrixBound_2 _ _ _
    have h3 : ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n (a i) (a i) ≤
        ∑ i, conePairing (R ⊞₂ F) (spanRange S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [matrixIdentity]; exact hci i
    linarith
  apply Top.xEqY_35
  · rw [RadialMetricAction.powEqMatrix, hny]
    linarith
  · rw [RadialMetricAction.powEqMatrix, hnR, injectiveAlgebraMap_26]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distIdentity_11 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, MeasurableCondition n (a i)) (ha1Impl : ∀ i j μ, a i j μ ≤ 1) (h01Impl : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : IsUniformLocal Z) (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hEImpl : IsUniformLocal (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (hJImpl : IsUniformLocal (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (boxSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.derivationInProof.coneImpl P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z) =
      (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.polynomialIdentity P (entropyFiltration w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := EmptyInterDisjointIffInterEqEmptyTheory.matrixNonpos_6 w hP a ha ha1Impl h01Impl hYIdentity_2 hZImpl E' hEImpl hi g hJImpl
    rw [w.polynomialIdentityEqRes_2 hP hZImpl.1] at hip
    erw [← (w.derivationInProof.core P).rangeStepEq hZImpl.1] at hip
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7] at hip
    rw [← ZeroFreeHalfPlane.spanIdentity_10, ((w.derivationInProof.core P).isometryDistEqEq_2 _ _).1] at hip
    have key := spanIdentity_147 (w.derivationInProof.sys P h7) a ha ha1Impl hYIdentity_2 hZImpl.1 E' hEImpl hi g hJImpl hip
    have keyImpl := congrArg (w.derivationInProof.core P).evalEqZero_2 key
    erw [(w.derivationInProof.core P).coneIdentityMatrixEq, (w.derivationInProof.core P).coneIdentityMatrixEq, (w.derivationInProof.core P).rangeStepEq hZImpl.1] at keyImpl
    simp only [ZeroFreeHalfPlane.spanIdentity_10] at keyImpl
    rw [w.polynomialIdentityEqRes_2 hP hZImpl.1]
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
    exact keyImpl
  · simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_neg h7, spanEqZero_6]

theorem matrixEqZero_41 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, MeasurableCondition n (a i)) (ha1Impl : ∀ i j μ, a i j μ ≤ 1) (h01Impl : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : IsUniformLocal Z) (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hEImpl : IsUniformLocal (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (hJImpl : IsUniformLocal (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    conePairing (boxSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.derivationInProof.coneImpl P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.polynomialIdentity P (entropyFiltration w.W Z)) = 0 := by
  refine le_antisymm (EmptyInterDisjointIffInterEqEmptyTheory.matrixNonpos_6 w hP a ha ha1Impl h01Impl hYIdentity_2 hZImpl E' hEImpl hi g hJImpl) ?_
  have hc := matrixIdentity (boxSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.derivationInProof.coneImpl P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.polynomialIdentity P (entropyFiltration w.W Z))
  have h := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (w.polynomialIdentity P (entropyFiltration w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.derivationInProof.coneImpl P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), conePairing (w.polynomialIdentity P (entropyFiltration w.W Z))
      (w.derivationInProof.coneImpl P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := indepGt_30 E' hEImpl hi g i
    rw [w.polynomialIdentityEqRes_2 hP hZImpl.1]
    exact w.matrixEqZero_40 P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.AuxInsertEraseTheory
