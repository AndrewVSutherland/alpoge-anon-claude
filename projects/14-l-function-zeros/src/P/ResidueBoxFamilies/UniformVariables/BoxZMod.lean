module

public import P.ResidueBoxFamilies.UniformVariables.BoxPiSplitAt
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.ResidueConePoints.CoordinateUpdates.UpdateHconv
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem xIdentity_75 {A : ArithmeticGaussianGeometry} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := addIdentity_5 (0 : ℝ≥0) 1 x
  rwa [RadialMetricAction.zero_smul', one_smul, zero_add, one_smul] at h

theorem distBound_44 {A : ArithmeticGaussianGeometry} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (boxSum s u) (boxSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)

def liftIdentity_5 (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def inlInr_114 {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.boxInProof_7 v X π else 0
  | Sum.inr _ => 0

def mulIdentityEvalIdentity (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem inlInrIdentity_15 {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (hvImpl : 0 ≤ v)
    (polynomialAeval_26 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    inlInr_88 e v X α = mulIdentityEvalIdentity e q α (inlInr_114 e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [inlInr_88, mulIdentityEvalIdentity, inlInr_114, Equiv.symm_apply_apply, ite_true, InjectiveElimCondition.boxInProof_7]
      rcases posOfNeZeroNeZeroEq e hvImpl polynomialAeval_26 X π  with h | h <;> simp [h]
    · simp [inlInr_88, mulIdentityEvalIdentity]
  · simp [inlInr_88, mulIdentityEvalIdentity]

def boxZMod (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // liftIdentity_5 e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (liftIdentity_5 e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem famGt_8 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (hvImpl : 0 ≤ v) (polynomialAeval_26 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (inrInProof_38 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (st α)) :
    Le (fun b X => boxInProof_20 e v b X) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (distDistBound 1 (e.boxInProof_7 v) (aevalIff : FamImpl w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((inlInr_88 e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X modInProof => ?_⟩
  set B : ∀ α, MixedSampleSpace → ZMod (Q₀ α) := fun α o => A o α with hBdefImpl
  set W : ∀ α, MixedSampleSpace → Fin 2 := fun α o => inlInr_114 e v (X o) α with hWdef
  set E : ∀ α, MixedSampleSpace → ZMod (Q₀ α) × ∀ b : {β // liftIdentity_5 e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with hBallIdentity_2
  have hR : IsUniformLocal fun o α => E α o := ExportDependsOnTheory.submoduleIndep modInProof (boxZMod e Q₀ q)
  obtain ⟨aevalInProof_82, hRI⟩ := iffCardSubmoduleIndep.mp hR
  have hBX : ∀ α, IsUniformLocal (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := indepIff.mp (aevalInProof_82 α); ⟨h.1, h.2.2⟩
  have hWfImpl : ∀ α, IsDeterminedBy (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : liftIdentity_5 e (e.up π) = e (Sum.inl (π, 0)) := by simp [liftIdentity_5, InjectiveElimCondition.up]
        have hl : liftIdentity_5 e (e.lo π) = e (Sum.inl (π, 0)) := by simp [liftIdentity_5, InjectiveElimCondition.lo, InjectiveElimCondition.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [hWdef, inlInr_114, Equiv.symm_apply_apply, ite_true, InjectiveElimCondition.boxInProof_7, InjectiveElimCondition.pairIndicatorIdentity, h1, h2]
        rfl
      · simp [hWdef, inlInr_114]
    · simp [hWdef, inlInr_114]
  have hBMemW : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (hWfImpl α)
  have hLocIdentity : ∀ α, Loc (W α) := fun α => (hBMemW α).2.1
  have qParamInProof_5 : MutuallyIndependent fun α => pairVariables (B α) (W α) := LocSubmoduleCondition.locLoc hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := hWfImpl α ω ω' (congrArg Prod.snd h)
    simp only [pairVariables, h1, h2]
  have dependsOnInProof_14 : MutuallyIndependent W := LocSubmoduleCondition.locLoc hRI fun α ω ω' h => hWfImpl α ω ω' (congrArg Prod.snd h)
  have hBuImpl : ∀ α, IsUniformLocal (B α) := fun α => (hBX α).1
  have hF1Impl : entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_7 v (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o α => W α o) := by
    refine MeasurableIndicatorConstIffMemMapTheory.updateEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [hWdef, inlInr_114, InjectiveElimCondition.up] using h3
    · funext α
      simp only [hWdef, inlInr_114]
      rw [h]
  have hMap_2 : entropyFiltration w.A.toGaussianGeometry (fun o α => W α o) = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (W α) :=
    (spanIdentity_11 w.A dependsOnInProof_14 hLocIdentity).symm
  have hsh : ∀ α, (fun o => boxInProof_20 e v (A o) (X o) α) = mvPolynomialPolynomial_2 (B α) (fun o => mulIdentityEvalIdentity e q α (W α o)) := by
    intro α
    funext o
    simp only [boxInProof_20, mvPolynomialPolynomial_2, hBdefImpl, hWdef, inlInrIdentity_15 e hvImpl polynomialAeval_26]
  have hZModEqBy_2 : ∀ α, IsUniformLocal (mvPolynomialPolynomial_2 (B α) (fun o => mulIdentityEvalIdentity e q α (W α o))) := fun α =>
    (Indep.mvPolynomialDvdAeval (hBuImpl α) (hBMemW α) fun c => Equiv.addRight ((mulIdentityEvalIdentity e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).firstMoment = 0 ∧ IsFixedByStabilizer (pairVariables (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hBuImpl α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hBuImpl α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (mvPolynomialPolynomial_2 (B α) (fun o => mulIdentityEvalIdentity e q α (W α o)))).firstMoment = 0 ∧
      IsFixedByStabilizer (pairVariables (B α) (W α)) ((J α).Y (mvPolynomialPolynomial_2 (B α) (fun o => mulIdentityEvalIdentity e q α (W α o)))) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hZModEqBy_2 α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hZModEqBy_2 α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [mvPolynomialPolynomial_2, h1, h2]⟩
  have hy : ∀ α, (entropyFiltration w.A.toGaussianGeometry (W α)).firstMoment = 0 ∧ IsFixedByStabilizer (pairVariables (B α) (W α)) (entropyFiltration w.A.toGaussianGeometry (W α)) :=
    fun α => ⟨valueEqZero_44 _ (hLocIdentity α), (submoduleMatrix_3 (hLocIdentity α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have tendstoGtAtTop := (zMod_8 qParamInProof_5 hx0 hy).1
  have r1 := (zMod_8 qParamInProof_5 hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := logBound_3 (hLocIdentity α)
    norm_num at h1
    linarith [sc.tEqLeSelfPowLe, sc.maxBound, Real.log_two_lt_d9]
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.tEqLeSelfPowLe 10)
  have isSymmInProof_32 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hcoordEach_2
    simpa [one_div] using h1
  have hκ : ∀ α c, |(mulIdentityEvalIdentity e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [inrInProof_38 α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [mulIdentityEvalIdentity] <;> linarith
      · simpa [mulIdentityEvalIdentity, hi] using h0
    · simpa [mulIdentityEvalIdentity] using h0
  have hgoal : dist (boxSum Finset.univ (fun α => (J α).Y (B α)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o α => W α o))
      (boxSum Finset.univ (fun α => (J α).Y (mvPolynomialPolynomial_2 (B α) (fun o => mulIdentityEvalIdentity e q α (W α o)))) ⊞₂
        entropyFiltration w.A.toGaussianGeometry (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [hMap_2, tendstoGtAtTop, r1]
    refine (distBound_44 _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w (J α) (hBuImpl α) (hLocIdentity α) (hBMemW α) (hH α) (mulIdentityEvalIdentity e q α) isSymmInProof_32 (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfunImpl : (fun α => (J α).toNeZeroSubmoduleZModDigitsData.Y (fun o => boxInProof_20 e v (A o) (X o) α)) =
      fun α => (J α).Y (mvPolynomialPolynomial_2 (B α) (fun o => mulIdentityEvalIdentity e q α (W α o))) := funext fun α => by rw [hsh α]
  change dist (boxSum Finset.univ (fun α => (J α).toNeZeroSubmoduleZModDigitsData.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o)))
      (boxSum Finset.univ (fun α => (J α).toNeZeroSubmoduleZModDigitsData.Y (fun o => boxInProof_20 e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o))) ≤ _
  rw [one_smul, xIdentity_75, hF1Impl, hfunImpl]
  exact hgoal

end ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory
