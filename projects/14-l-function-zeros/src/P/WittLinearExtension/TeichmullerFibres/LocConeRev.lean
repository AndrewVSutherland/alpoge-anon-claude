module
public import P.WittLinearExtension.TeichmullerFibres.Restrict
public import P.WittLinearExtension.TeichmullerFibres.Foldr
public import P.WittLinearExtension.TeichmullerFibres.MatrixLeSubmonoidEnd
public import P.WittLinearExtension.ProjectiveLineCones.ConeBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem submonoidEndIdentity_23 (x y : W.M.F) :
    submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (x ⊞₂ y) = submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) x ⊞₂ submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) y := by
  refine submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
  rw [submonoidEnd.zIdentity_3, submonoidEnd.antisymmMatrixBoundEq_2]
  · rw [submonoidEnd.zIdentity_3, submonoidEnd.zIdentity_3]
  · rw [submonoidEnd.zIdentity_3, submonoidEnd.zIdentity_3, submonoidEnd.matrixIdentity_67]

theorem distIdentity_177 (x y : W.M.F) :
    dist (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) x) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, radius (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) z) = radius z := fun z => by
    rw [← submonoidEnd.matrixIdentityMatrixEq (ξ := submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) z) (s := OnePoint.infty), submonoidEnd.zIdentity_3]
  have h := integrableOnEqIoi (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) x) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) y)
  rw [hn, hn, submonoidEnd.matrixIdentity_67, ← integrableOnEqIoi x y] at h
  calc dist (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) x) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) y)
      = √(dist (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) x) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem submonoidEndEqZero_5 : submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (0 : W.M.F) = 0 := by
  have h := submonoidEnd.matrixLintegralCongrEq (Λ := Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem matrixLeDist_11 (X X' Y Y' : W.M.F) :
    conePairing X Y - conePairing X' Y' ≤ dist X X' * radius Y + radius X' * dist Y Y' := by
  have h1 := matrixLeDist_2 Y X X'
  have h2 := matrixLeDist_2 X' Y Y'
  rw [matrixIdentity Y X, matrixIdentity Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem matrixBound_263 {α : Type} (m : List α) (x : α → W.M.F) (ξ : MonotoneCharZeroCondition p W.M) :
    (m.map fun k => conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (x k)) ξ).sum ≤
      conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [submonoidEndEqZero_5]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [submonoidEndIdentity_23]
    have h := matrixBound ξ (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (x a))
      (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [matrixIdentity ξ, matrixIdentity ξ, matrixIdentity ξ] at h
    linarith

theorem locConeRev (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {σ : FinSignTypeAttributeData r}
    (hσ : MeasurableConditionCondition n σ) (hyyInProof : CastSuccSuccCondition p σ) {J : Type} [Fintype J] (y : J → FinSignTypeAttributeData r) (hy : ∀ j, MeasurableConditionCondition n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (SubmoduleZModOnePointConData S n σ Z y δ) := by
  classical
  have hloc : Loc Z := hZImpl.1
  have sqrtLog_7 : ∀ {b : FinSignTypeAttributeData r}, MeasurableConditionCondition n b → ∀ v w : SpecAlgebraicClosureCarrier, radius (coneRev S n b Z v) = radius (coneRev S n b Z w) := by
    intro b hb v w
    have h1 := matrixIdentity_32 S hb hb hZImpl v
    have h2 := matrixIdentity_32 S hb hb hZImpl w
    rw [matrixEqPow] at h1 h2
    have h3 := h1.trans h2.symm
    calc radius (coneRev S n b Z v) = √(radius (coneRev S n b Z v) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
      _ = √(radius (coneRev S n b Z w) ^ 2) := by rw [h3]
      _ = radius (coneRev S n b Z w) := Real.sqrt_sq (valueNonneg _)
  have hRevIdentity : MeasurableConditionCondition n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set coneRev_5 : ℝ := radius (coneRev S n σ Z none) with hArithmeticActionMemA_2
  set coneRevRev : ℝ := radius (coneRev S n (σ ∘ Fin.rev) Z none) with hMulEqMulLeMul_3
  set valueEqZero_403 : ℝ := ∑ j, radius (coneRev S n (y j) Z none) with hAy
  have hValueNonnegIdentity_20 : 0 ≤ coneRev_5 := valueNonneg _
  have hValueNonnegIdentity_17 : 0 ≤ coneRevRev := valueNonneg _
  have hDerivativeDistinct_3 : 0 ≤ valueEqZero_403 := Finset.sum_nonneg fun j _ => valueNonneg _
  have hny : ∀ j (v : SpecAlgebraicClosureCarrier), radius (coneRev S n (y j) Z v) ≤ valueEqZero_403 := fun j v => by
    rw [sqrtLog_7 (hy j) v none]
    exact Finset.single_le_sum (f := fun j => radius (coneRev S n (y j) Z none)) (fun j _ => valueNonneg _)
      (Finset.mem_univ j)
  obtain ⟨submoduleMatrix_50, hSubmoduleMatrixConeBound, hExpBound_11⟩ := coneBound_5 p n r
  obtain ⟨intermediateFieldInProof_6, hIntermediateFieldDslopeBound, hIntermediateFieldNonneg⟩ := coneBound_6 p n r
  set M : ℝ := submoduleMatrix_50 + intermediateFieldInProof_6 + 2 * coneRev_5 + coneRevRev + 2 * valueEqZero_403 + 4 with hM
  have hM0Impl : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have hLtMinIdentity_10 : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ hM0Impl) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hSubMemPow : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have hSqrtEqLeTrans : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ hM0Impl).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h hM0Impl.le
      _ = δ := div_mul_cancel₀ _ hM0Impl.ne'
  have hscImpl : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans hSqrtEqLeTrans
  have hLe_73 : ε * ε ≤ ε := mul_le_of_le_one_right hε0 hSubMemPow
  let a : Option J → FinSignTypeAttributeData r := fun o => o.elim σ y
  have ha : ∀ o, MeasurableConditionCondition n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, hUdImpl, -, hμU, happ⟩ := tendstoIdentity (p := p) hW a ha hLtMinIdentity_10
  have measurableSetInProof_34 : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ windowRange p := fun k => (hUp k).2.1
  have hMvPolynomialIdentity_16 : ∀ k, μ k ∈ windowRange p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => filterRange (a o) (μ k) with hcf
  have hcTImpl : ∀ o k, AntitoneCondition n (cf o k) := fun o k => antitoneConditionFilterRange (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have hNodupEqNodupToList : l.Nodup := Finset.nodup_toList _
  have hDisjointIdentity_8 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => hUdImpl h
  have hsTImpl : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, AntitoneCondition n (e k)) → MeasurableConditionCondition n (gamSum_2 l e U) := fun e he =>
    gamSum l (fun k _ => he k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k)
  have hGamIdentity_16 : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, AntitoneCondition n e → ∀ k, MeasurableConditionCondition n (gam_2 e (U k)) := fun e he k =>
    gam_7 he (measurableSetInProof_34 k) (hUI k)
  have hExteriorPowerMembership : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have hUnivEqLog : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => hExteriorPowerMembership s f
  have hDistLeLam : ∀ o, ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (a o i) (gamSum_2 l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, gamSum_2 l (cf o) U i = ∑ k, gam_2 (cf o k) (U k) i := fun i => by
      show ((l.map fun k => gam_2 (cf o k) (U k)).sum) i = _
      rw [hl, hExteriorPowerMembership, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : SpecAlgebraicClosureCarrier), dist (coneRev S n (a o) Z v) (coneRev S n (gamSum_2 l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := distEqCone_3 S hZImpl (ha o) (hsTImpl _ (hcTImpl o)) v
    calc dist (coneRev S n (a o) Z v) (coneRev S n (gamSum_2 l (cf o) U) Z v)
        = √(dist (coneRev S n (a o) Z v) (coneRev S n (gamSum_2 l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (a o i) (gamSum_2 l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (hDistLeLam o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, AntitoneCondition n (e k)) → (∀ k, AntitoneCondition n (e' k)) →
      coneInProof_3 p n (gamSum_2 l e U) (gamSum_2 l e' U) = ∑ k, coneInProof_3 p n (gam_2 (e k) (U k)) (gam_2 (e' k) (U k)) := by
    intro e e' he heImpl
    rw [coneIdentity_32 l (fun k _ => he k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k) (hsTImpl e' heImpl), hl, hUnivEqLog]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coneIdentity_34 l (fun k _ => heImpl k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k) (hGamIdentity_16 _ (he k) k), hl,
      hUnivEqLog]
    refine Finset.sum_eq_single k (fun k' _ hk' => coneEqZero_3 (hUdImpl (Ne.symm hk')) _ _) (by simp)
  have topInProof_65 : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → MonotoneCharZeroCondition p W.M,
      (∀ v₀ c, AntitoneCondition n c → SubmoduleZModFixOnePointData S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c zMod_277 c', AntitoneCondition n c → AntitoneCondition n c' → CastSuccSuccCondition p (gam_2 c' (U k)) →
        conePairing (F v₀ c) (F zMod_277 c') = coneInProof_3 p n (gam_2 c (U k)) (gam_2 c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact existsIco S hW (hUp k).1 (hUI k) ok hZImpl hn
  choose F hFtImpl hFi using topInProof_65
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have hCIdentity_3 : ∀ k, CastSuccSuccCondition p (gam_2 (c k) (U k)) := fun k => gamFilterRange_3 hyyInProof (hMvPolynomialIdentity_16 k) (U k)
  set T : ι → MonotoneCharZeroCondition p W.M := fun k => F k 0 (c k) with hT
  have tendstoFilter_6 : ∀ k, SubmoduleZModFixOnePointData S n (U k) Z 0 (c k) (T k) := fun k => hFtImpl k 0 (c k) (hcTImpl none k)
  obtain ⟨hfin, torsionPoints, hfix, hCexpIdentity, hTorsionPoints⟩ := foldrLeSum_2 S hZImpl l hNodupEqNodupToList (fun k _ => (hUp k).1) (fun k _ => hUI k)
    hDisjointIdentity_8 (fun k _ => hcTImpl none k) (fun k _ => hCIdentity_3 k) (fun k _ => tendstoFilter_6 k)
  set η := foldrInProof_5 l T with hη
  have hMatrixIdentity_73 : ∀ ξ : MonotoneCharZeroCondition p W.M, ∑ k, conePairing ξ (T k) ≤ conePairing ξ η := fun ξ => by
    have h := hTorsionPoints ξ
    rwa [hl, hUnivEqLog] at h
  have hLtOfLtOfLeIdentity : ∀ k (u : W.M.F), SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) (T k) := fun k => (tendstoFilter_6 k).pos
  have hValuePos_37 : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => hLtOfLtOfLeIdentity k u hu).trans (hMatrixIdentity_73 _)
  have hCardEqBy_17 : radius η ≤ coneRev_5 + ε := by
    have h1 : dist (coneRev S n σ Z none) (coneRev S n (gamSum_2 l c U) Z none) ≤ ε := hdist none none
    rw [← submonoidEnd.matrixIdentityMatrixEq (ξ := η) (s := SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p none), hCexpIdentity none]
    have h2 := dist_triangle (coneRev S n (gamSum_2 l c U) Z none) (coneRev S n σ Z none) 0
    have e1 : radius (coneRev S n (gamSum_2 l c U) Z none) = dist (coneRev S n (gamSum_2 l c U) Z none) 0 := rfl
    have e2 : coneRev_5 = dist (coneRev S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hptImpl : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), AntitoneCondition n e → ∀ k (v : SpecAlgebraicClosureCarrier), SubmoduleMatrixSubmoduleSize (coneRev S n (gam_2 e (U k)) Z v) :=
    fun e he k v => (submoduleMatrix_22 S (hGamIdentity_16 e he k) hZImpl v).impMono hloc
  have orderTopInProof_2 : ∀ (b b' : FinSignTypeAttributeData r), MeasurableConditionCondition n b → MeasurableConditionCondition n b' → ∀ j,
      coneInProof_3 p n (y j) b - coneInProof_3 p n (gamSum_2 l (cf (some j)) U) b' ≤
        ε * radius (coneRev S n b Z none) + (valueEqZero_403 + ε) * dist (coneRev S n b Z none) (coneRev S n b' Z none) := by
    intro b b' hb hb' j
    rw [← matrixIdentity_32 S (hy j) hb hZImpl none, ← matrixIdentity_32 S (hsTImpl _ (hcTImpl (some j))) hb' hZImpl none]
    have h1 := matrixLeDist_11 (coneRev S n (y j) Z none) (coneRev S n (gamSum_2 l (cf (some j)) U) Z none)
      (coneRev S n b Z none) (coneRev S n b' Z none)
    have h2 : dist (coneRev S n (y j) Z none) (coneRev S n (gamSum_2 l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : radius (coneRev S n (gamSum_2 l (cf (some j)) U) Z none) ≤ valueEqZero_403 + ε := by
      have h4 := dist_triangle (coneRev S n (gamSum_2 l (cf (some j)) U) Z none) (coneRev S n (y j) Z none) 0
      have e1 : radius (coneRev S n (gamSum_2 l (cf (some j)) U) Z none) =
          dist (coneRev S n (gamSum_2 l (cf (some j)) U) Z none) 0 := rfl
      have e2 : radius (coneRev S n (y j) Z none) = dist (coneRev S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (valueNonneg (coneRev S n b Z none))
    have h6Impl := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := coneRev S n b Z none) (y := coneRev S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, hValuePos_37, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (coneRev S n σ Z v) (coneRev S n (gamSum_2 l c U) Z v) ≤ ε := hdist none v
    have h2 : η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (v.idealInclusion p)) = coneRev S n (gamSum_2 l c U) Z v := hCexpIdentity v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans hSqrtEqLeTrans)
  ·
    intro B
    have h1 := hMatrixIdentity_73 (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W))
    have h2 : ∑ k, -coneInProof_9 p n (gam_2 (c k) (U k)) ≤ ∑ k, conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) (T k) :=
      Finset.sum_le_sum fun k _ => (tendstoFilter_6 k).neg B
    have h3 : coneInProof_9 p n (gamSum_2 l c U) = ∑ k, coneInProof_9 p n (gam_2 (c k) (U k)) := by
      rw [coneIdentity_56 l (fun k _ => hcTImpl none k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k), hl, hUnivEqLog]
    have h4 := hExpBound_11 (gamSum_2 l c U) σ (hsTImpl _ (hcTImpl none)) hσ
    have h5 : √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (σ i) (gamSum_2 l c U i)) ≤ ε := Real.sqrt_le_sqrt (hDistLeLam none)
    have h6Impl := mul_le_mul_of_nonneg_left h5 hSubmoduleMatrixConeBound
    have h7 := hscImpl submoduleMatrix_50 (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).ringHomEqSupport ≤ ∑ k, matrixZModRange p n (gam_2 (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (tendstoFilter_6 k).dg (hCIdentity_3 k).1
    have h0 : (l.map fun k => (T k).ringHomEqSupport).sum = ∑ k, (T k).ringHomEqSupport := by rw [hl, hUnivEqLog]
    have h3 : matrixZModRange p n (gamSum_2 l c U) = ∑ k, matrixZModRange p n (gam_2 (c k) (U k)) := by
      rw [gamSumEqGam l (fun k _ => hcTImpl none k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k), hl, hUnivEqLog]
    have h4 := hIntermediateFieldNonneg (gamSum_2 l c U) σ (hsTImpl _ (hcTImpl none)) hσ
    have h5 : √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (σ i) (gamSum_2 l c U i)) ≤ ε := Real.sqrt_le_sqrt (hDistLeLam none)
    have h6Impl := mul_le_mul_of_nonneg_left h5 hIntermediateFieldDslopeBound
    have h7 := hscImpl intermediateFieldInProof_6 (by rw [hM]; linarith)
    rw [h0] at torsionPoints
    linarith
  ·
    intro j dirInProof_10 v
    have hHcoordEachIdentity : ∀ k, UnivFilterCondition_2 p (gam_2 (cf (some j) k) (U k)) := fun k => gamFilterRange dirInProof_10 (hMvPolynomialIdentity_16 k) (U k)
    have ecInProof_3 : dist (coneRev S n (y j) Z v) (coneRev S n (gamSum_2 l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (gamSum_2 l (cf (some j)) U) Z v)) η -
        conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (y j) Z v)) η ≤ radius η * ε := by
      have h := matrixLeDist_2 η (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (coneRev S n (gamSum_2 l (cf (some j)) U) Z v))
        (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (coneRev S n (y j) Z v))
      rw [distIdentity_177, matrixIdentity η, matrixIdentity η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left ecInProof_3 (valueNonneg η)
      linarith
    have hNormEqLtOfLeOfLt := coneRevIdentity_2 S hZImpl l (fun k _ => hcTImpl (some j) k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k) v
    have h2 : ∀ k, coneRev_3 p n (gam_2 (cf (some j) k) (U k)) (gam_2 (c k) (U k)) ≤
        conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (gamSum_2 l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [hNormEqLtOfLeOfLt]
      refine le_trans ?_ (matrixBound_263 l (fun k' => coneRev S n (gam_2 (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, hUnivEqLog]
      have hg := (tendstoFilter_6 k).gen (hCIdentity_3 k).1 (cf (some j) k) (hcTImpl (some j) k) (hHcoordEachIdentity k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (coneRev S n (gam_2 (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => hLtOfLtOfLeIdentity k _ (hptImpl _ (hcTImpl (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := hMatrixIdentity_73 (submonoidEnd.coeffEqSupport _ (coneRev S n (gamSum_2 l (cf (some j)) U) Z v))
    have h4 : coneRev_3 p n (gamSum_2 l (cf (some j)) U) (gamSum_2 l c U) =
        ∑ k, coneRev_3 p n (gam_2 (cf (some j) k) (U k)) (gam_2 (c k) (U k)) := by
      have hcrImpl : ∀ k, AntitoneCondition n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (hcTImpl none k).1 (Fin.rev i), fun i m hm => (hcTImpl none k).2 (Fin.rev i) m hm⟩
      show coneInProof_3 p n (gamSum_2 l (cf (some j)) U) (gamSum_2 l c U ∘ Fin.rev) = _
      rw [gamSumIdentity, hdiag _ _ (hcTImpl (some j)) hcrImpl]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have hAevalIdentity_8 : MeasurableConditionCondition n (gamSum_2 l c U ∘ Fin.rev) := fun i => hsTImpl _ (hcTImpl none) (Fin.rev i)
    have h6Impl := orderTopInProof_2 (σ ∘ Fin.rev) (gamSum_2 l c U ∘ Fin.rev) hRevIdentity hAevalIdentity_8 j
    rw [← hMulEqMulLeMul_3] at h6Impl
    have h7 : dist (coneRev S n (σ ∘ Fin.rev) Z none) (coneRev S n (gamSum_2 l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := distEqCone_3 S hZImpl hRevIdentity hAevalIdentity_8 none
      have e : ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n ((σ ∘ Fin.rev) i) ((gamSum_2 l c U ∘ Fin.rev) i) =
          ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (σ i) (gamSum_2 l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => ZeroFreeHalfPlane.Cone.finrankZMod p n (σ i) (gamSum_2 l c U i))
      calc dist (coneRev S n (σ ∘ Fin.rev) Z none) (coneRev S n (gamSum_2 l c U ∘ Fin.rev) Z none)
          = √(dist (coneRev S n (σ ∘ Fin.rev) Z none) (coneRev S n (gamSum_2 l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (σ i) (gamSum_2 l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (hDistLeLam none)
    have h8Impl := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ valueEqZero_403 + ε)
    have h9Impl := mul_le_mul_of_nonneg_right hCardEqBy_17 hε0
    have h10Impl := hscImpl (coneRevRev + valueEqZero_403 + coneRev_5 + 2) (by rw [hM]; linarith)
    show coneRev_3 p n (y j) σ - δ ≤ _
    have e1 : coneRev_3 p n (y j) σ = coneInProof_3 p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : coneRev_3 p n (gamSum_2 l (cf (some j)) U) (gamSum_2 l c U) =
        coneInProof_3 p n (gamSum_2 l (cf (some j)) U) (gamSum_2 l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j hMatrixBound v hvImpl
    show coneInProof_3 p n (y j) σ - δ ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) (coneRev S n (y j) Z v) η
    have hGamIdentity_15 : ∀ k, c k ≠ 0 → CastSuccSuccCondition_2 p (gam (U k)) (gam_2 (cf (some j) k) (U k)) := fun k hk => by
      apply gamFilterRange_2 (hMvPolynomialIdentity_16 k)
      intro i m
      apply hMatrixBound i m (μ k) (hMvPolynomialIdentity_16 k)
      by_contra hNeInProof
      simp only [not_exists, ne_eq, not_not] at hNeInProof
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [hNeInProof i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, coneInProof_3 p n (gam_2 (cf (some j) k) (U k)) (gam_2 (c k) (U k)) ≤ conePairing (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := hMatrixIdentity_73 (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ conePairing (F k v' (cf (some j) k)) (T k') := fun k' =>
          matrixNonneg_27 hloc (hFtImpl k v' (cf (some j) k) (hcTImpl (some j) k)).fix (hLtOfLtOfLeIdentity k')
        have h3 := Finset.single_le_sum (f := fun k' => conePairing (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (hcTImpl (some j) k) (hcTImpl none k) (hCIdentity_3 k)
        have h5 : conePairing (F k v' (cf (some j) k)) (T k) = coneInProof_3 p n (gam_2 (cf (some j) k) (U k)) (gam_2 (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have hConeBound : ∑ k ∈ P, coneInProof_3 p n (gam_2 (cf (some j) k) (U k)) (gam_2 (c k) (U k)) ≤
        submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) (coneRev S n (gamSum_2 P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := hvImpl rfl
        have hHcoordEachIdentity : ∀ k, UnivFilterCondition_2 p (gam_2 (cf (some j) k) (U k)) := fun k => gamFilterRange hfy (hMvPolynomialIdentity_16 k) (U k)
        have h := matrixLeSubmonoidEnd_6 S hW hZImpl P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => hUdImpl h) (fun k _ => hcTImpl (some j) k) (fun k _ => hHcoordEachIdentity k)
          (fun k hk => hGamIdentity_15 k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => hFtImpl k 0 (cf (some j) k) (hcTImpl (some j) k)) hfin
        rw [hUnivEqLog] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := matrixLeSubmonoidEnd_5 S hW hZImpl P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => hUdImpl h) (fun k _ => hcTImpl (some j) k)
          (fun k hk => hGamIdentity_15 k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => hFtImpl k v' (cf (some j) k) (hcTImpl (some j) k)) hfin
        rw [hUnivEqLog] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : gamSum_2 l (cf (some j)) U = gamSum_2 P.toList (cf (some j)) U + gamSum_2 Q.toList (cf (some j)) U := by
      simp only [gamSum_2]
      rw [hl, hExteriorPowerMembership, hExteriorPowerMembership, hExteriorPowerMembership]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsT' : ∀ s : Finset ι, MeasurableConditionCondition n (gamSum_2 s.toList (cf (some j)) U) := fun s =>
      gamSum _ (fun k _ => hcTImpl (some j) k) (fun k _ => measurableSetInProof_34 k) (fun k _ => hUI k)
    have hPdimT := hsT' P
    have hLogLePow_11 := hsT' Q
    have haddImpl := addIdentity_40 S hPdimT hLogLePow_11 hZImpl v
    have prodMulDistribHprod := submonoidEnd.addBound_8 (ξ := η) (s := SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) (z := coneRev S n (gamSum_2 P.toList (cf (some j)) U) Z v)
      (z' := coneRev S n (gamSum_2 Q.toList (cf (some j)) U) Z v)
    have hQPos := hValuePos_37 _ ((submoduleMatrix_22 S hLogLePow_11 hZImpl v).impMono hloc)
    rw [← haddImpl, ← hsplit] at prodMulDistribHprod
    have hfull : ∑ k ∈ P, coneInProof_3 p n (gam_2 (cf (some j) k) (U k)) (gam_2 (c k) (U k)) =
        coneInProof_3 p n (gamSum_2 l (cf (some j)) U) (gamSum_2 l c U) := by
      rw [hdiag _ _ (hcTImpl (some j)) (hcTImpl none), hP]
      refine Finset.sum_filter_of_ne fun k _ hNeInProof => ?_
      intro hTotalDegreeLePow
      apply hNeInProof
      rw [hTotalDegreeLePow]
      simp [coneInProof_3, ZeroFreeHalfPlane.Cone.cardEqT, gam_2, weightInner, ZeroFreeHalfPlane.aevalEqRange]
    have hlip := submonoidEnd.subLeDist (ξ := η) (s := SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) (z := coneRev S n (gamSum_2 l (cf (some j)) U) Z v)
      (z' := coneRev S n (y j) Z v)
    have ecInProof_3 : dist (coneRev S n (y j) Z v) (coneRev S n (gamSum_2 l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right ecInProof_3 (valueNonneg η)
    have hm2Impl := mul_le_mul_of_nonneg_left hCardEqBy_17 hε0
    have h6Impl := orderTopInProof_2 σ (gamSum_2 l c U) hσ (hsTImpl _ (hcTImpl none)) j
    rw [← hArithmeticActionMemA_2] at h6Impl
    have h7 : dist (coneRev S n σ Z none) (coneRev S n (gamSum_2 l c U) Z none) ≤ ε := hdist none none
    have h8Impl := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ valueEqZero_403 + ε)
    have h10Impl := hscImpl (2 * coneRev_5 + valueEqZero_403 + 2) (by rw [hM]; linarith)
    linarith

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
