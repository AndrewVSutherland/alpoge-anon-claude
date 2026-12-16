import P.EllipticTranscendence.NonstandardPointCounting.ZetaCastAdd
import P.EllipticTranscendence.NonstandardPointCounting.LamOneNeZero
import P.EllipticTranscendence.NonstandardPointCounting.ExistsCongr
import P.EllipticTranscendence.NonstandardPointCounting.ArgAppendRight
import P.EllipticTranscendence.NonstandardPointCounting.SequenceOfBlowupsSubringCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelModularVarieties.CountImpl.subringInProof_4

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.ModelPointCounting UnlikelyIntersections.ModelPointCounting.HDetHBoundTheory UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory UnlikelyIntersections.GL.CexpTendstoLogAtTopTheory

def canonicalHeights_3 {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem canonicalHeightsEqSym {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    canonicalHeights_3 κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem addGt_137 {N ℓ : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 N ℓ} (hT : Tendsto T filterInProof_5 atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : ArgCondition_3 T S (fun m y => a m + L m y.1) := by
  classical
  refine addGt_82 addGtFilter hT (subalgebraMulGtGt analyticAtConstOneNeZero valuationBoundAnalyticAtConst hT a) ?_
  refine subalgebraInProof_126 (sumGt_47 addGtFilter analyticAtConstOneNeZero valuationBoundAnalyticAtConst hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => mulGt_37 analyticAtConstOneNeZero hT _ (subalgebraGt_5 valuationBoundAnalyticAtConst hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem canonicalHeightsGt {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) {S : SequenceOfBlowups_2 N ℓ} (hB : Base T S)
    (naturalInProof_46 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => eeImpl (naturalInProof_46 m j)) filterInProof_5 (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      subringInProof_3 S (fun m x => submoduleInProof_23 T m < ((naturalInProof_46 m + (L x.1 + canonicalHeights_3 κ' x.2)) j).im)) :
    ArgCondition_3 T S (fun m x => φ (ofRealIdentity_5 (naturalInProof_46 m + (L x.1 + canonicalHeights_3 κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : IdealIndRenameBindData ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else eeImpl (naturalInProof_46 m j) - qs j
      c := fun m i => eeImpl (naturalInProof_46 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      algebraMapDistinct_2 := fun _ _ => Complex.exp_ne_zero _
      tendstoGtLam_3 := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * eeImpl (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, hToContinuousLinearMap⟩ := hB
    have differentiableOnEqExp : Tendsto (fun m => Real.log (T m)) filterInProof_5 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [hToContinuousLinearMap, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      differentiableOnEqExp.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m hMatrixBound_2 hIm hLLeM
    intro x hx
    have coefficientNormInProof : 1 ≤ T m := hT.2 m
    have hLtOfLtOfLeIdentity : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hLtOfLtOfLeIdentity.le _)]
    intro i
    show ‖eeImpl (naturalInProof_46 m (e.symm i).1) * eeImpl (canonicalHeights_3 κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← singleIdentity_9, normEqExp, Real.rpow_def_of_pos hLtOfLtOfLeIdentity, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (hMatrixBound_2 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by linarith))
    have hBlockTriangularEqBy : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have hIdealDistinct := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, submoduleInProof_23] at hIdealDistinct
    exact sumBound_76 _ _ _ _ _ _ (norm_nonneg _) hBlockTriangularEqBy hLLeM (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, oneIdentity_19]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (analyticAtInProof_38 ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact analyticAtInProof_19 _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (analyticAtInProof_29 _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show eeImpl (naturalInProof_46 m j + (L y.1 j + canonicalHeights_3 κ' y.2 j)) =
      (if h : P j then π.isUnitIffEval m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * eeImpl (L y.1 j)
    rw [singleIdentity_9, singleIdentity_9]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [IdealIndRenameBindData.isUnitIffEval, π, Equiv.symm_apply_apply, canonicalHeightsEqSym]
      ring
    · rw [dif_neg h]
      simp [π, h, canonicalHeightsEqSym, (h1 j h).1, oneIdentity_19]

structure subalgebraInProof_5 (M : ModelInProof) (β L : Type) where
  T : ℕ → ℝ
  g : ZetaCarrier_2 M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  subsemiringMvPolynomial : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace subalgebraInProof_5

variable {M : ModelInProof} {β L : Type} [Fintype β] [Fintype L] (cd : subalgebraInProof_5 M β L) (x0 : ℕ → X M.K 0)

abbrev toLexInProof : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def PrimrecPredEncCondition : ℕ := Fintype.card cd.toLexInProof

def mvPolynomialBound_2 : cd.toLexInProof ≃ Fin cd.PrimrecPredEncCondition := Fintype.equivFin _

def primrecGtUnpair_2 : cd.toLexInProof → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => canonicalHeights_3 cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (canonicalHeights_3 cd.μ' x.1) l

def supIdentity (m : ℕ) (x : X M.K 0) : X cd.PrimrecPredEncCondition cd.ℓ :=
  (fun q => cd.primrecGtUnpair_2 (cd.mvPolynomialBound_2.symm q) m x - cd.primrecGtUnpair_2 (cd.mvPolynomialBound_2.symm q) m (x0 m), canonicalHeights_3 cd.μ' x.1)

def inrGtEqMatrix : (Fin cd.PrimrecPredEncCondition → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.mvPolynomialBound_2 (Sum.inr (Sum.inl i))

def psImpl : (Fin cd.PrimrecPredEncCondition → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.mvPolynomialBound_2 (Sum.inr (Sum.inr i))

def inlInProof_38 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.mvPolynomialBound_2 (Sum.inl e))

def succPos_2 (m : ℕ) : Fin M.K → ℂ := canonicalHeights_3 cd.κ (canonicalHeights_3 cd.μ (x0 m).1)

def lowOnePoint : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((canonicalHeights_3 cd.κ).comp cd.inrGtEqMatrix).comp (LinearMap.fst ℂ _ _) + (canonicalHeights_3 cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : Fin M.K → ℂ :=
  cd.succPos_2 x0 m + (canonicalHeights_3 cd.κ (cd.inrGtEqMatrix y.1) + canonicalHeights_3 cd.κ' y.2)

def hlinImpl (m : ℕ) : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.psImpl.comp (LinearMap.fst ℂ _ _)

def canonicalHeights_2 (m : ℕ) : Fin cd.r → ℂ := cd.B m (canonicalHeights_3 cd.μ' (x0 m).1)

def succPosInr (m : ℕ) (t : Fin cd.PrimrecPredEncCondition → ℂ) : Fin M.K → ℂ :=
  cd.succPos_2 x0 m + canonicalHeights_3 cd.κ' (cd.ρ m (cd.canonicalHeights_2 x0 m)) +
    (canonicalHeights_3 cd.κ (cd.inrGtEqMatrix t) + canonicalHeights_3 cd.κ' (cd.ρ m (cd.psImpl t)))

def subgroupInProof_16 : M.ι ⊕ β ⊕ L → ℕ → X cd.PrimrecPredEncCondition cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.inlInProof_38 x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.inlInProof_38 x0 m y) (cd.succPosInr x0 m y.1)) (cd.subsemiringMvPolynomial m l)

def frameInProof : ModelEmbZetaZetaData M where
  PrimrecPredEncCondition := cd.PrimrecPredEncCondition
  ℓ := cd.ℓ
  naturalInProof_11 := cd.r
  sumLeMul := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.supIdentity x0
  galInProof_2 := cd.inlInProof_38 x0
  zeta := cd.zeta x0
  f := fun q => cd.subgroupInProof_16 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.hlinImpl
  eg := fun e => cd.mvPolynomialBound_2 (Sum.inl e)
  g0Impl := fun m => cd.g m (x0 m)
  submoduleInProof_31 := cd.μ'

omit [Fintype β] [Fintype L]

theorem subIdentity_289 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : cd.hlinImpl m y = cd.B m y.2 - cd.psImpl y.1 := rfl

theorem inlEqMatrix (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.inlInProof_38 x0 m (cd.supIdentity x0 m x) = matrixInProof_81 (cd.g m x) := by
  funext e
  have hT0Impl : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [inlInProof_38, supIdentity, Equiv.symm_apply_apply, primrecGtUnpair_2, matrixInProof_81]
  field_simp
  ring

theorem supIdentityEqCanonicalHeights (m : ℕ) (x : X M.K 0) :
    cd.inrGtEqMatrix (cd.supIdentity x0 m x).1 = canonicalHeights_3 cd.μ x.1 - canonicalHeights_3 cd.μ (x0 m).1 := by
  funext i
  simp [inrGtEqMatrix, supIdentity, primrecGtUnpair_2, LinearMap.funLeft_apply]

theorem supIdentityEqCanonicalHeights_2 (m : ℕ) (x : X M.K 0) :
    cd.psImpl (cd.supIdentity x0 m x).1 = cd.B m (canonicalHeights_3 cd.μ' x.1) - cd.canonicalHeights_2 x0 m := by
  funext i
  simp [psImpl, supIdentity, primrecGtUnpair_2, canonicalHeights_2, LinearMap.funLeft_apply]

theorem zetaIdentity_6 (hdec : ∀ z, canonicalHeights_3 cd.κ (canonicalHeights_3 cd.μ z) + canonicalHeights_3 cd.κ' (canonicalHeights_3 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.supIdentity x0 m x) = x.1 := by
  rw [zeta, supIdentityEqCanonicalHeights, succPos_2, map_sub]
  conv_rhs => rw [← hdec x.1]
  show _ + (_ + canonicalHeights_3 cd.κ' (canonicalHeights_3 cd.μ' x.1)) = _
  abel

theorem supIdentityIdentity_13 (m : ℕ) (x : X M.K 0) : cd.hlinImpl m (cd.supIdentity x0 m x) = cd.canonicalHeights_2 x0 m := by
  rw [subIdentity_289, supIdentityEqCanonicalHeights_2]
  show cd.B m (canonicalHeights_3 cd.μ' x.1) - _ = _
  abel

theorem zetaIdentity_5 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (hh : cd.hlinImpl m y = cd.canonicalHeights_2 x0 m) :
    cd.zeta x0 m y = cd.succPosInr x0 m y.1 + canonicalHeights_3 cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [succPosInr, zeta, ← hh, subIdentity_289]
  simp only [map_sub]
  abel

theorem supIdentityIdentity_25 (hdec : ∀ z, canonicalHeights_3 cd.κ (canonicalHeights_3 cd.μ z) + canonicalHeights_3 cd.κ' (canonicalHeights_3 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.succPosInr x0 m (cd.supIdentity x0 m x).1 = x.1 + canonicalHeights_3 cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.zetaIdentity_5 x0 m _ (cd.supIdentityIdentity_13 x0 m x)
  rw [cd.zetaIdentity_6 x0 hdec] at e1
  generalize cd.supIdentity x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem inlGt_15 (hT : Tendsto cd.T filterInProof_5 atTop) (S : SequenceOfBlowups_2 cd.PrimrecPredEncCondition cd.ℓ) (e : M.ι) :
    ArgCondition_3 cd.T S (fun m y => cd.inlInProof_38 x0 m y e) :=
  addGt_82 addGtFilter hT (subalgebraMulGtGt analyticAtConstOneNeZero valuationBoundAnalyticAtConst hT _)
    (mulGt_37 analyticAtConstOneNeZero hT _ (subalgebraGt_5 valuationBoundAnalyticAtConst hT _))

theorem addGtSuccPosGt (hT : Tendsto cd.T filterInProof_5 atTop) (S : SequenceOfBlowups_2 cd.PrimrecPredEncCondition cd.ℓ) (j : Fin M.K) :
    ArgCondition_3 cd.T S (fun m y => cd.succPosInr x0 m y.1 j) := by
  refine subalgebraInProof_126 (addGt_137 hT (fun m => (cd.succPos_2 x0 m + canonicalHeights_3 cd.κ' (cd.ρ m (cd.canonicalHeights_2 x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((canonicalHeights_3 cd.κ).comp cd.inrGtEqMatrix + ((canonicalHeights_3 cd.κ').comp (cd.ρ m)).comp cd.psImpl))) ?_
  funext m y
  simp only [succPosInr, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem subgroupInr (hT : Tendsto cd.T filterInProof_5 atTop) (S : SequenceOfBlowups_2 cd.PrimrecPredEncCondition cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.subsemiringMvPolynomial m l).totalDegree ≤ δ) (l : L) :
    ArgCondition_3 cd.T S (cd.subgroupInProof_16 x0 (Sum.inr (Sum.inr l))) := by
  refine subalgebraInProof_126 (mvPolynomialGt_26 addGtFilter tendstoTendstoConstNhds analyticAtConstOneNeZero valuationBoundAnalyticAtConst hT
    (fun k m y => Sum.elim (cd.inlInProof_38 x0 m y) (cd.succPosInr x0 m y.1) k) ?_ (fun m => cd.subsemiringMvPolynomial m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.inlGt_15 x0 hT S e
  · exact cd.addGtSuccPosGt x0 hT S j

theorem existsDifferentiableOnMetric (hT : Tendsto cd.T filterInProof_5 atTop) : ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ (naturalInProof_46 : Fin M.K → ℂ)
    (laurentSeries : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = naturalInProof_46 + laurentSeries x) ∧
      ∀ x, ‖laurentSeries x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.lowOnePoint‖] with m hm
  refine ⟨cd.succPos_2 x0 m, cd.lowOnePoint, fun x => by simp [zeta, lowOnePoint], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.lowOnePoint).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem normLePadicAlgCl (coefficientNormInProof : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', canonicalHeights_3 cd.κ u + canonicalHeights_3 cd.κ' E = canonicalHeights_3 cd.κ u' + canonicalHeights_3 cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.PrimrecPredEncCondition cd.ℓ) (hh : cd.hlinImpl m y = cd.hlinImpl m y₀)
    (hg : cd.inlInProof_38 x0 m y = cd.inlInProof_38 x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have hT0Impl : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := coefficientNormInProof m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.mvPolynomialBound_2.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold inlInProof_38 at this
    exact mul_left_cancel₀ hT0Impl (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.subIdentity_289, cd.subIdentity_289, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.PrimrecPredEncCondition cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.hlinImpl m y - cd.hlinImpl m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.psImpl (y.1 - y'.1) + (cd.hlinImpl m y - cd.hlinImpl m y') := by
    rw [cd.subIdentity_289, cd.subIdentity_289, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem canonicalHeightsIdentity_2 (hSpanGtWithLp : ∀ u E, canonicalHeights_3 cd.μ' (canonicalHeights_3 cd.κ u + canonicalHeights_3 cd.κ' E) = E) (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) :
    y.2 = canonicalHeights_3 cd.μ' (cd.zeta x0 m y) := by
  have := hSpanGtWithLp (canonicalHeights_3 cd.μ (x0 m).1 + cd.inrGtEqMatrix y.1) y.2
  rw [map_add (canonicalHeights_3 cd.κ), add_assoc] at this
  exact this.symm

theorem zetaGt (hTT : UnlikelyIntersections.GL.submoduleInProof_26 cd.T) (hdec : ∀ z, canonicalHeights_3 cd.κ (canonicalHeights_3 cd.μ z) + canonicalHeights_3 cd.κ' (canonicalHeights_3 cd.μ' z) = z)
    (S : SequenceOfBlowups_2 cd.PrimrecPredEncCondition cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (monotoneInProof_94 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (filterInProof_57 : ∀ᶠ m in filterInProof_5, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in filterInProof_5, submoduleInProof_23 cd.T m < ((x0 m).1 j).im) ∧
      subringInProof_3 S (fun m y => submoduleInProof_23 cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), AnalyticAt ℂ φ q) :
    ArgCondition_3 cd.T S (fun m y => φ (ofRealIdentity_5 (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => ofRealIdentity_5 (x0 m).1) filterInProof_5 (𝓝 qs) := by
    have logHeightLeFinrank : ∀ᶠ m in filterInProof_5, ofRealIdentity_5 (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [filterInProof_57] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖eeImpl ((x0 m).1 j)‖ ≤ 1
      rw [normEqExp, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (monotoneInProof_94 _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => ofRealIdentity_5 (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr logHeightLeFinrank))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (ofRealIdentity_5 '' 𝔉) :=
    mem_closure_of_tendsto hqs (filterInProof_57.mono fun m hm => ⟨_, hm, rfl⟩)
  refine canonicalHeightsGt hTT hbase (cd.succPos_2 x0) ((canonicalHeights_3 cd.κ).comp cd.inrGtEqMatrix) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (hdec (x0 m).1) j
    rw [Pi.add_apply, canonicalHeightsEqSym cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show eeImpl ((x0 m).1 j) = eeImpl (canonicalHeights_3 cd.κ (canonicalHeights_3 cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have differentiableOnEqExp : Tendsto (fun m => submoduleInProof_23 cd.T m) filterInProof_5 atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp hTT.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp differentiableOnEqExp)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖eeImpl ((x0 m).1 j)‖ ≤ Real.exp (-submoduleInProof_23 cd.T m)
    rw [normEqExp, Real.exp_le_exp]
    nlinarith [submoduleNonneg_3 cd.T m, Real.pi_gt_three]

end subalgebraInProof_5

theorem filterLePow_6 {K : ℕ} {T : ℕ → ℝ} (coefficientNormInProof : ∀ m, 1 ≤ T m) {S : SequenceOfBlowups_2 K 0} {c : ℝ}
    (hreImpl : subringInProof_3 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ UnlikelyIntersections.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have hTendstoRpowAtTopIdentity : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (coefficientNormInProof m) hη.le
  have hL : μ ∈ UnlikelyIntersections.GL.filterInProof_23 T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, hreImpl] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have hreImpl : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have himImpl : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [hTendstoRpowAtTopIdentity m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [hreImpl, himImpl]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := hTendstoRpowAtTopIdentity m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem locNotMem {K : ℕ} {T : ℕ → ℝ} (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) {S : SequenceOfBlowups_2 K 0} (containsSpecialLinearLog : ContainsSpecialLinearImpl T S)
    (hMax : UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial T S) (himImpl : subringInProof_3 S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : SequenceOfBlowups_2 K 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ UnlikelyIntersections.GL.Loc T S →
        subringInProof_3 S' (fun m x => submoduleInProof_23 T m < (x.1 j).im) := by
  classical
  let aevalIff_12 : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (submoduleInProof_23 T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.tendstoFilter_3 (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => aevalIff_12 m x = P)) containsSpecialLinearLog
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, aevalIff_12 m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ UnlikelyIntersections.GL.filterInProof_23 T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [himImpl] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ submoduleInProof_23 T m := by simpa [aevalIff_12] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (logLePow_72 η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [aevalIff_12] using hP

def RealZMODConditionCondition {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 K 0) (subsemiringMvPolynomial : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, canonicalHeights_3 κ (canonicalHeights_3 μ z) + canonicalHeights_3 κ' (canonicalHeights_3 μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c0, ∀ x ∈ S m, ‖canonicalHeights_3 μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in filterInProof_5, ∃ c0, ∀ x ∈ S m, ‖B m (canonicalHeights_3 μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in filterInProof_5, ∀ d ζ E, ValuationSubmonoidCondition (subsemiringMvPolynomial m) d ζ → ValuationSubmonoidCondition (subsemiringMvPolynomial m) d (ζ + canonicalHeights_3 κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem filterLeFrame (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (hTT : UnlikelyIntersections.GL.submoduleInProof_26 T)
    (containsSpecialLinearLog : ContainsSpecialLinearImpl T S) (hMax : UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (subsemiringMvPolynomial : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (derivationAddSubmonoid_2 : ℕ)
    (monotoneInProof_94 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (hDegreeLeMul : ∀ m l, (subsemiringMvPolynomial m l).totalDegree ≤ derivationAddSubmonoid_2)
    (lastInProof_6 : ∀ m d ζ, M.subalgebraInProof_9 m d ζ ↔ MvPolynomialTotalDegreeCondition_2 F (a m) ζ ∧ ValuationSubmonoidCondition (subsemiringMvPolynomial m) d ζ)
    (hS : subringInProof_3 S (fun m x => x.1 ∈ 𝔉 ∧ M.subalgebraInProof_9 m (matrixInProof_81 (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (zetaInProof_5 : RealZMODConditionCondition T S subsemiringMvPolynomial Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (hdegImpl : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (hSubringGtMvPolynomial : ∀ e, subringInProof_3 S (fun m x => MvPolynomial.eval (matrixInProof_81 (g m x)) (Pm e m) = 0)) :
    ∃ (S' : SequenceOfBlowups_2 M.K 0) (frameInProof : ModelEmbZetaZetaData M), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧
      D.ModelFrameSequenceOfBlowupsEmbData frameInProof T S' g (UnlikelyIntersections.GL.Loc T S) Pm ∧
      (Q → frameInProof.naturalInProof_11 = frameInProof.ℓ → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∀ x x' : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖frameInProof.h m x - frameInProof.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', hslImpl, hli, hspImpl, hHcomp_3, realInProof_51, hcomp, hInjOnEqBy⟩ :=
    UnlikelyIntersections.GL.ProjectionApplyProjectionOntoApplyTheory.submoduleExistsIsCompl_2 M.K (UnlikelyIntersections.GL.Loc T S)
  have coefficientNormInProof : ∀ m, 1 ≤ T m := hTT.2
  have tendstoFilter_6 : Tendsto T filterInProof_5 atTop := hTT.1
  have hμ : ∀ i, μ i ∈ UnlikelyIntersections.GL.Loc T S := fun i => hspImpl ▸ Submodule.subset_span ⟨i, rfl⟩
  have hdec : ∀ z, canonicalHeights_3 κ (canonicalHeights_3 μ z) + canonicalHeights_3 κ' (canonicalHeights_3 μ' z) = z := fun z =>
    funext fun j => sumIdentity_286 μ μ' κ κ' hHcomp_3 z j
  have hinj : ∀ u E u' E', canonicalHeights_3 κ u + canonicalHeights_3 κ' E = canonicalHeights_3 κ u' + canonicalHeights_3 κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @hInjOnEqBy 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [canonicalHeightsEqSym] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hSpanGtWithLp : ∀ u E, canonicalHeights_3 μ' (canonicalHeights_3 κ u + canonicalHeights_3 κ' E) = E := fun u E => (hinj _ _ _ _ (hdec _)).2
  have hreImpl : subringInProof_3 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    subringInProof_65 hS fun m x h j => (monotoneInProof_94 _ h.1 j).2
  obtain ⟨r, B, ρ, hr, hBBound_6, hinv, hQ⟩ := zetaInProof_5 s' ℓ μ μ' κ κ' hdec (by
    choose C hC using fun i => filterLePow_6 coefficientNormInProof hreImpl (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have hT0Impl : 0 ≤ T m := by linarith [coefficientNormInProof m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) hT0Impl)
  obtain ⟨S1, hs1, hb1, hAddLeL⟩ := locNotMem hTT containsSpecialLinearLog hMax (subringInProof_65 hS fun m x h j => (monotoneInProof_94 _ h.1 j).1)
  let cd : subalgebraInProof_5 M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (ofRealIdentity_5 ζ), subsemiringMvPolynomial, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', hsub1Impl, hCardEqBy_7, existsCongr, hx0, hcb⟩ := UnlikelyIntersections.GL.ProjectionApplyProjectionOntoApplyTheory.existsCongr_3
    UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.tendstoFilter_3 UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.cardInProof_39 (X M.K 0) T hTT S1 cd.PrimrecPredEncCondition
    (fun q => cd.primrecGtUnpair_2 (cd.mvPolynomialBound_2.symm q)) (by
      intro q η hη
      have hTendstoRpowAtTopIdentity : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (coefficientNormInProof m) hη.le
      generalize cd.mvPolynomialBound_2.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have hPowEqPolynomial : 0 < T m := by linarith [coefficientNormInProof m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hPowEqPolynomial]
        exact ((div_le_one hPowEqPolynomial).2 hb).trans (hTendstoRpowAtTopIdentity m)
      · obtain ⟨C, hC⟩ := filterLePow_6 coefficientNormInProof hreImpl (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, hBBound_6.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (canonicalHeights_3 μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (hTendstoRpowAtTopIdentity m))
    hb1
  have hsub : ArgCondition_2 S' S := fun m => (hsub1Impl m).trans (hs1 m)
  have hS' := subringInProof_58 hS hsub
  have hFrameIffSupIdentity : ∀ {m : ℕ} {y : X cd.PrimrecPredEncCondition cd.ℓ}, y ∈ (cd.frameInProof x0).toRingHomInProof S' m ↔ ∃ x ∈ S' m, cd.supIdentity x0 m x = y :=
    fun {m y} => UnlikelyIntersections.ModelPointCounting.HBoundVarsBindTheory.frameIff_2 (frameInProof := cd.frameInProof x0)
  have hSubringGtSupIdentity : ∀ {P : ℕ → X cd.PrimrecPredEncCondition cd.ℓ → Prop}, subringInProof_3 S' (fun m x => P m (cd.supIdentity x0 m x)) →
      subringInProof_3 ((cd.frameInProof x0).toRingHomInProof S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := hFrameIffSupIdentity.1 hy
    exact hm x hx
  have hbase : Base T ((cd.frameInProof x0).toRingHomInProof S') := by
    refine ⟨η', existsCongr, hSubringGtSupIdentity ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [coefficientNormInProof m]) _)).2
      fun q => hm q x hx
  have filterInProof_57 : ∀ᶠ m in filterInProof_5, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have relIntermediateField : ∀ G, ArgCondition_3 T ((cd.frameInProof x0).toRingHomInProof S') (cd.subgroupInProof_16 x0 G) := by
    rintro (e | k | l)
    · exact mvPolynomialGt_26 addGtFilter tendstoTendstoConstNhds analyticAtConstOneNeZero valuationBoundAnalyticAtConst tendstoFilter_6 _ (cd.inlGt_15 x0 tendstoFilter_6 _) (Pm e) δ
        (hdegImpl e)
    · refine sumGt_47 addGtFilter analyticAtConstOneNeZero valuationBoundAnalyticAtConst tendstoFilter_6 Finset.univ
        (fun i m y => a m k i * F i (ofRealIdentity_5 (cd.zeta x0 m y)))
        fun i _ => mulGt_37 analyticAtConstOneNeZero tendstoFilter_6 (fun m => a m k i) ?_
      refine cd.zetaGt x0 hTT hdec _ hbase 𝔉 (fun ζ h j => (monotoneInProof_94 ζ h j).1) filterInProof_57
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ UnlikelyIntersections.GL.Loc T S)
        (fun j hj => (realInProof_51 j).1 (not_not.1 hj)) (fun j hj => ⟨?_, hSubringGtSupIdentity ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, hAddLeL j hj] with m h1 h2 using h2 _ (hsub1Impl m h1)
      · filter_upwards [hAddLeL j hj] with m hm x hx
        rw [cd.zetaIdentity_6 x0 hdec]
        exact hm x (hsub1Impl m hx)
    · exact cd.subgroupInr x0 tendstoFilter_6 _ derivationAddSubmonoid_2 hDegreeLeMul l
  have wittVector_4 : ∀ G, subringInProof_3 S' (fun m x => cd.subgroupInProof_16 x0 G m (cd.supIdentity x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 hSubringGtMvPolynomial, hinv] with m h1 h2 h3 x hx
    have h4 := (lastInProof_6 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.inlInProof_38 x0 m _) _ = 0
      rw [cd.inlEqMatrix x0 coefficientNormInProof]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.zetaIdentity_6 x0 hdec]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.inlInProof_38 x0 m _) (cd.succPosInr x0 m _)) (subsemiringMvPolynomial m l) = 0
      obtain ⟨E, e2⟩ := cd.supIdentityIdentity_25 x0 hdec m x
      rw [cd.inlEqMatrix x0 coefficientNormInProof, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.PrimrecPredEncCondition cd.ℓ}, (∀ i, (cd.frameInProof x0).f i m y = 0) →
      ∀ G, cd.subgroupInProof_16 x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [subalgebraInProof_5.frameInProof] using this
  refine ⟨S', cd.frameInProof x0, hsub, hCardEqBy_7, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.supIdentity x0 m x = cd.supIdentity x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.zetaIdentity_6 x0 hdec m x, ← cd.zetaIdentity_6 x0 hdec m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      frameInProof_30 := fun q => relIntermediateField _
      hSubringIdentity := fun q => hSubringGtSupIdentity (wittVector_4 _)
      hFrameEqMvPolynomial := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.subgroupInProof_16 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      hFrameEqToC := fun m x _ => cd.inlEqMatrix x0 coefficientNormInProof m x
      hFrameIdentity_2 := fun m x _ => cd.zetaIdentity_6 x0 hdec m x
      injectiveFrame := fun e e' h => Sum.inl_injective (cd.mvPolynomialBound_2.injective h)
      hFrameIdentity := fun m x e => rfl
      filterFrame := cd.existsDifferentiableOnMetric x0 tendstoFilter_6
      derivativeEqCoeff := fun m x => cd.canonicalHeightsIdentity_2 x0 hSpanGtWithLp m x
      maxIdentity_2 := by
        show ℓ + Module.finrank ℚ (UnlikelyIntersections.GL.Loc T S) = M.K
        rw [← hspImpl, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      hFrameNotMem := fun padicAlgCl_21 hκ hm => hκ (hcomp padicAlgCl_21 hm)
      hFrameBound := hr
      hFrameIdentity_3 := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := hFrameIffSupIdentity.1 hy
        obtain ⟨x', -, rfl⟩ := hFrameIffSupIdentity.1 hy'
        exact (cd.supIdentityIdentity_13 x0 m x).trans (cd.supIdentityIdentity_13 x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 y0Impl hy0
        obtain ⟨x, -, rfl⟩ := hFrameIffSupIdentity.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.hlinImpl m y = cd.canonicalHeights_2 x0 m := hh.trans (cd.supIdentityIdentity_13 x0 m x)
        refine (lastInProof_6 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show ValuationSubmonoidCondition (subsemiringMvPolynomial m) (cd.inlInProof_38 x0 m y) (cd.zeta x0 m y)
        rw [cd.zetaIdentity_5 x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      normLePadicAlgCl := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.normLePadicAlgCl x0 coefficientNormInProof hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [coefficientNormInProof m]) _)

end

end SiegelModularVarieties.CountImpl.subringInProof_4
