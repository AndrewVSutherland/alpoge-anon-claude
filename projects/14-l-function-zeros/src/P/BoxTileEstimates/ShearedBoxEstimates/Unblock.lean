module
public import P.BoxTileEstimates.ShearedBoxEstimates.SumIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxNeZeroTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxDepthTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section Blocks

variable {Pl rInProof_4 σ : Type}

def detEqFromCols (e : InjectiveElimCondition Pl rInProof_4 σ) (α : σ) : Pl ⊕ rInProof_4 :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem inlIdentity_90 (e : InjectiveElimCondition Pl rInProof_4 σ) (π : Pl) (i : Fin 2) : detEqFromCols e (e (.inl (π, i))) = .inl π := by
  simp [detEqFromCols]

theorem inrIdentity_62 (e : InjectiveElimCondition Pl rInProof_4 σ) (j : rInProof_4) : detEqFromCols e (e (.inr j)) = .inr j := by
  simp [detEqFromCols]

theorem inlIff_9 (e : InjectiveElimCondition Pl rInProof_4 σ) (α : σ) (π : Pl) :
    detEqFromCols e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [inlIdentity_90]
    simp only [Sum.inl.injEq, InjectiveElimCondition.up, InjectiveElimCondition.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [inrIdentity_62]
    simp [InjectiveElimCondition.up, InjectiveElimCondition.lo, e.injective.eq_iff]

theorem inrIff_14 (e : InjectiveElimCondition Pl rInProof_4 σ) (α : σ) (j : rInProof_4) : detEqFromCols e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [inlIdentity_90]
    simp [e.injective.eq_iff]
  · rw [inrIdentity_62]
    simp [e.injective.eq_iff]

theorem injectiveNe (e : InjectiveElimCondition Pl rInProof_4 σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem notInjective (e : InjectiveElimCondition Pl rInProof_4 σ) (π : Pl) : ¬ e.LimitsPullbackCondition (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem notInr (e : InjectiveElimCondition Pl rInProof_4 σ) (j : rInProof_4) : ¬ e.LimitsPullbackCondition (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem inlIdentityEq (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, detEqFromCols e β = detEqFromCols e α → X β = X' β) : e.mvPolynomialDvdAeval u X α = e.mvPolynomialDvdAeval u X' α := by
  by_cases hupImpl : e.LimitsPullbackCondition α
  · obtain ⟨π, rfl⟩ := hupImpl
    have hlo : detEqFromCols e (e.lo π) = detEqFromCols e (e.up π) := by
      rw [InjectiveElimCondition.up, InjectiveElimCondition.lo, inlIdentity_90, inlIdentity_90]
    rw [e.zModIdentity_23, e.zModIdentity_23, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.boxSurjectiveEq u X α hupImpl, e.boxSurjectiveEq u X' α hupImpl]
    exact h α rfl

end Blocks

section RangeCondition_2

variable {Pl rInProof_4 σ : Type}

def inlBox (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) : Pl ⊕ rInProof_4 → Type
  | .inl π => Box fun i : Fin 2 => Q (inlInProof_15 e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance instInlBox (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (inlBox e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (inlInProof_15 e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def zMod_8 (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, inlBox e Q x
  | .inl π => fun i => X (inlInProof_15 e π i)
  | .inr j => X (e (.inr j))

def unblock (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) (Y : ∀ x, inlBox e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ rInProof_4, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def boxInlBox (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, inlBox e Q x where
  toFun := zMod_8 e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (zMod_8 e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem zModGt_27 (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype rInProof_4] [DecidableEq Pl] [DecidableEq rInProof_4] {X : MixedSampleSpace → Box Q} (hX : IsUniformLocal X) : IsUniformLocal fun o => zMod_8 e Q (X o) :=
  FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (boxInlBox e Q)) X hX

def famInlBox (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) :
    ∀ x, FamImpl w (inlBox e Q x)
  | .inl π => famBox emptyInProof (fun i => J (inlInProof_15 e π i)) u
  | .inr j => J (e (.inr j))

end RangeCondition_2

section unblockInProof

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [DecidableEq Pl] [DecidableEq rInProof_4] [Fintype σ]
  [DecidableEq σ]

theorem famIdentity_31 (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ)
    (X : MixedSampleSpace → Box Q) (hX : IsUniformLocal X) :
    (famBox e J u).Y X = (FamImpl.productSubmodules (famInlBox e J u)).Y (fun o => zMod_8 e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.mvPolynomialDvdAeval u (X o) α) with hp
  have hU : ∀ α, IsUniformLocal (fun o => e.mvPolynomialDvdAeval u (X o) α) := fun α =>
    (iffCardSubmoduleIndep.mp (FamilyOperations.comapGt (e.submoduleCondition_3 u) X hX)).1 α
  have hL : (famBox e J u).Y X = sumIdentity_5 (Finset.univ : Finset σ).toList p := rfl
  have hR : (FamImpl.productSubmodules (famInlBox e J u)).Y (fun o => zMod_8 e Q (X o)) =
      sumIdentity_5 (Finset.univ : Finset (Pl ⊕ rInProof_4)).toList
        (fun k => (famInlBox e J u k).Y (fun o => zMod_8 e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // detEqFromCols e β = k}) => X o β) (fun o (β : {β // ¬ detEqFromCols e β = k}) => X o β) :=
    fun k => IsUniformLocal.pEqZero (FamilyOperations.comapGt
      (FamilyOperations.uniqueApplySymmApply (Equiv.piEquivPiSubtypeProd (fun β => detEqFromCols e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).firstMoment = 0 := fun α => (J α).mean _ (hU α)
  have hinImpl : ∀ k α, detEqFromCols e α = k → IsFixedByStabilizer (fun o (β : {β // detEqFromCols e β = k}) => X o β) (p α) := fun k α hk =>
    IsFixedByStabilizer.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      inlIdentityEq e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, detEqFromCols e α ≠ k → IsFixedByStabilizer (fun o (β : {β // ¬ detEqFromCols e β = k}) => X o β) (p α) := fun k α hk =>
    IsFixedByStabilizer.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      inlIdentityEq e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, sumIdentityIdentity_2 p (detEqFromCols e) _ _ hind hm hinImpl hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply sumIdentityIdentity_3
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (detEqFromCols e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [sumIdentityIdentity_4 hnd (injectiveNe e π) (fun i => by simp [inlIff_9]) p]
    show _ = boxSum Finset.univ (fun i : Fin 2 => (J (inlInProof_15 e π i)).Y
      (fun o => emptyInProof.mvPolynomialDvdAeval u (fun i => X o (inlInProof_15 e π i)) i))
    rw [spanIdentity_23]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := emptyInProof.zModIdentity_23 u (fun i => X o (inlInProof_15 e π i)) ()
      rw [e.zModIdentity_23]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := emptyInProof.boxSurjectiveEq u (fun i => X o (inlInProof_15 e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (emptyInProof.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.boxSurjectiveEq u (X o) _ (notInjective e π)]
      exact h1.symm
  · rw [sumIdentityIdentity hnd (a := e (.inr j)) (fun i => by simp [inrIff_14]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.boxSurjectiveEq u (X o) _ (notInr e j)

theorem famIdentity_14 (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, FamImpl w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : MixedSampleSpace → Box Q)
    (hX : IsUniformLocal X) :
    (FamilyOperations.aevalEqAlgebraMap hν pt t R fun v => famBox e J (ν v)).Y X =
      (FamilyOperations.aevalEqAlgebraMap hν pt t R fun v => FamImpl.productSubmodules (famInlBox e J (ν v))).Y (fun o => zMod_8 e Q (X o)) := by
  show FamilyOperations.relationsInProof hν pt t R _ X = FamilyOperations.relationsInProof hν pt t R _ _
  unfold FamilyOperations.relationsInProof FamilyOperations.supportMonomialData_2
  simp only [famIdentity_31 e J _ X hX]

end unblockInProof

section Range

theorem stepConditionR {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {R R'' : ℝ} (hx : StepCondition x R) (hR : R ≤ R'') :
    StepCondition x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem stepCondition_27 {L : Type} [CompleteRankLattice L] {x y : L2Filtration L} {R R' : ℝ} (hx : StepCondition x R) (hy : StepCondition y R') :
    StepCondition (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [L2Filtration.stepEqIcc]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [L2Filtration.stepEqIcc]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section OnePointZModCondition

theorem coeffCondition_20 {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : FamilyOperations.CoeffCondition_3 J.toNeZeroSubmoduleZModDigitsData.toFamImpl ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.toNeZeroSubmoduleZModDigitsData.approx Y hY
  exact ⟨y, stepConditionR hy.range hρ, hd.trans (by linarith [sc.valuePos])⟩

theorem coeffConditionGtMul_2 {sc : UltrafilterTendstoAtTopRepData} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.AtTopMeasureCondition sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    FamilyOperations.CoeffCondition_3 (famBox emptyInProof (fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, IsUniformLocal (fun o => emptyInProof.mvPolynomialDvdAeval u (Y o) i) := fun i =>
    (iffCardSubmoduleIndep.mp (FamilyOperations.comapGt (emptyInProof.submoduleCondition_3 u) Y hY)).1 i
  choose y hy hd using fun i => (J i).toNeZeroSubmoduleZModDigitsData.approx _ (hU i)
  refine ⟨boxSum Finset.univ y, ?_, ?_⟩
  · rw [spanIdentity_23]
    exact stepConditionR (stepCondition_27 (hy 0).range (hy 1).range) (by linarith)
  · show dist (boxSum Finset.univ y)
      (boxSum Finset.univ fun i => (J i).toNeZeroSubmoduleZModDigitsData.Y fun o => emptyInProof.mvPolynomialDvdAeval u (Y o) i) ≤ _
    refine (distBound_7 _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end OnePointZModCondition

theorem powBoundInProof_673 (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have hpowImpl : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have hT2Impl : 100 * T ≤ T ^ 2 := by nlinarith
  have hcoordEach_2 : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have hprodImpl : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := hpowImpl
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end ArtinLSeries.BoxNeZeroTheory_2
