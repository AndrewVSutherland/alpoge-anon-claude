module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem cardCardCongrGt_3 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    SubmoduleCondition_3 fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨b1Impl, b2Impl⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem equivProdCommGt {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    SubmoduleCondition_3 fun a => (E a).2 :=
  cardCardCongrGt_3 (E.trans (Equiv.prodComm Δ Φ))

private theorem bijectiveGt {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => zMod_2 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [zMod_2] using this
  · funext i
    simp [zMod_2]

private theorem spanIdentity_140 {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : MixedSampleSpace → ∀ α, Γ α) (hA : IsUniformLocal A) (u : σ → w.A.M.F)
    (hu : ∀ α, IsFixedByStabilizer (fun o => A o α) (u α) ∧ (u α).firstMoment = 0) :
    boxSum Finset.univ u =
      boxSum Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ boxSum Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry)
    ((iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨matrixCondition_2 (hu α).2, (hu α).1⟩)
  rw [spanInProof_19.spanIdentity_19 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact spanIdentity_30 spanInProof_19 (u := u ∘ e.symm) (fun s => hmem _)

private theorem zModGt_105 {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.AtTopMeasureCondition sc (Q' i) (a i)) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) (a i))
    (hJImpl : ∀ i, HEq (J' i) (J i)) (y : FamImpl w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le zMod_2 (FamImpl.productSubmodules fun i => (J' i).toNeZeroSubmoduleZModDigitsData.toFamImpl) y ε) :
    Le zMod_2 (FamImpl.productSubmodules fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl) y ε := by
  subst hQ
  have hJJ : J' = J := funext fun i => eq_of_heq (hJImpl i)
  subst hJJ
  exact h

private theorem namesZModConditionLe {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) : radius (J.Y X) ≤ sc.e := by
  obtain ⟨P, errInProof_14, hP⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (J.names X hX) sc.oneStrictBound_3
  obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_2 w hX P errInProof_14
  have hd := hP E (ZModCondition_2.mono hE (by linarith [sc.valuePos_2]))
  have h7 := sc.ω.naturalInProof P errInProof_14
  have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P errInProof_14).1
  have hc : radius (w.coneImpl P sc.n a E) ^ 2 = rangeIoi sc.n a a := by
    rw [← matrixEqPow, w.matrixEqCone P h7 J.of_applyInProof J.of_applyInProof (ZModCondition_2.valuationIdentity_2 hE), coneIdentity_8 w.fueterPolyaConjectureStatement hlo J.supp J.supp]
  have h0 : rangeIoi sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [rangeIoi]
  have hc0 : radius (w.coneImpl P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |radius (J.Y X) - radius (w.coneImpl P sc.n a E)| ≤ sc.e := by
    rw [← ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity_3 P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem distEqSum_4 {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : MixedSampleSpace → ∀ j, Γ j) (hA : IsUniformLocal A) (u : τ → w.A.M.F)
    (hu : ∀ j, IsFixedByStabilizer (fun o => A o j) (u j) ∧ (u j).firstMoment = 0) :
    dist (boxSum Finset.univ u) 0 = √(∑ j, radius (u j) ^ 2) := by
  have hI := ((iffCardSubmoduleIndep (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ submoduleMatrix_14 w.A (fun o => A o j) := fun j => (submoduleMatrix_19 w.A _).1
  have hd := (distIdentity_18 w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [spanEqZero_3 (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = radius (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def zModInl (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem zModGt_64 (e : σ ≃ σ₁ ⊕ σ₀) :
    SubmoduleCondition_3 fun X : (∀ α, ZMod (q α)) => (zModInl e q X).1 :=
  cardCardCongrGt_3 (zModInl e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem inlIdentity_122 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (zModInl e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem inrIdentity_52 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (zModInl e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def famZMod_19 (e : σ ≃ σ₁ ⊕ σ₀) (y : FamImpl w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : FamImpl w (∀ α, ZMod (q α)) :=
  comapSubmodule (fun X => (zModInl e q X).1) (zModGt_64 e) y

def famZMod_25 (e : σ ≃ σ₁ ⊕ σ₀) (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (comapSubmodule (zModInl e q).symm (ResidueGeometry.uniqueApplySymmApply _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem famZMod_30 (e : σ ≃ σ₁ ⊕ σ₀) (y : FamImpl w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : AlgebraMapCondition_2 sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    AlgebraMapCondition_2 sc p (famZMod_19 e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => bijectiveGt d, fun A X modInProof => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (zMod_2 pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [zMod_2]
      right_inv := fun pr => by ext <;> simp [zMod_2] }
  let A' : MixedSampleSpace → ∀ α, ZMod (Q α) := fun o => zMod_2 (A o) (X o)
  have hA : IsUniformLocal A := IsUniformLocal.comp modInProof (cardCardCongrGt_3 (Equiv.refl _))
  have hA' : IsUniformLocal A' := IsUniformLocal.comp modInProof (cardCardCongrGt_3 E)
  have extInProof : IsUniformLocal fun o => ((zModInl e Q (A o)).1, (zModInl e q (X o)).1) :=
    IsUniformLocal.comp modInProof (cardCardCongrGt_3
      (((zModInl e Q).prodCongr (zModInl e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have hd1Impl := h1.2 (fun o => (zModInl e Q (A o)).1) (fun o => (zModInl e q (X o)).1) extInProof
  have hasCompactSupportInProof_5 := ((iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA).1
  have hCardIdentity_48 := ((iffCardSubmoduleIndep (E := fun α o => A' o α)).1 hA').1
  have hsA := spanIdentity_140 e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (hasCompactSupportInProof_5 α), (J α).mean _ (hasCompactSupportInProof_5 α)⟩)
  have hsA' := spanIdentity_140 e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (hCardIdentity_48 α), (J α).mean _ (hCardIdentity_48 α)⟩)
  have hzeroImpl : ∀ B : MixedSampleSpace → ∀ α, ZMod (Q α), IsUniformLocal B →
      dist (boxSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : IsUniformLocal fun o => (zModInl e Q (B o)).2 := IsUniformLocal.comp hB (equivProdCommGt (zModInl e Q))
    have hMean_3 := ((iffCardSubmoduleIndep (E := fun j o => (zModInl e Q (B o)).2 j)).1 hB0).1
    rw [distEqSum_4 (fun o => (zModInl e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (hMean_3 j), (J _).mean _ (hMean_3 j)⟩)]
    have hle : ∑ j, radius ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, radius ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (valueNonneg _) (namesZModConditionLe (J _) (hp0 j) (hMean_3 j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.valuePos.le (Real.sqrt_nonneg _))).le
  have hz := hzeroImpl A hA
  have hz' := hzeroImpl A' hA'
  show dist (boxSum Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (boxSum Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, hsA']
  set Y := y.Y fun o => (zModInl e q (X o)).1
  set P₁ := boxSum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := boxSum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := boxSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set spanUniv_36 := boxSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have hFinrankEqFinrankPos : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := hd1Impl
  have hstepImpl : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (ShareDistSmulTheory.distBound_17 _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [boxEqTop]
      _ ≤ dist b 0 := ENNRealIsDenseTheory.distBound_17 _ _ _
  have htriImpl : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ spanUniv_36) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ spanUniv_36) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (hstepImpl _ _).trans hz
        · rw [dist_comm]; exact (hstepImpl _ _).trans hz'
  refine htriImpl.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have h1Impl : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.valuePos
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1Impl hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem inlGt_9 (e : σ ≃ σ₁ ⊕ σ₀) (y : FamImpl w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (inrInProof_38 : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (hLoLeLog_2 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (meanInProof_7 : ∀ j, w.AtTopMeasureCondition sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : AlgebraMapCondition_2 sc p y lo U δ) :
    AlgebraMapCondition_2 sc (fun i => p (e.symm (Sum.inl i))) (famZMod_25 e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ meanInProof_11 J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => bijectiveGt d, fun A X _ => ?_⟩
    have modInProof : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [modInProof, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have hNeZeroIdentity_3 : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.AtTopMeasureCondition sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.AtTopMeasureCondition sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => meanInProof_7 j) s
  let J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.AtTopMeasureCondition sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have hSMemQ : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact inrInProof_38 j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact meanInProof_11 i
    | inr j => exact hLoLeLog_2 j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := hSMemQ (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have hLe := h Q hQ hQl J
  have h2 := actGt hLe (ResidueGeometry.uniqueApplySymmApply (zModInl e q).symm)
  have h3 := actGt_3 h2 (zModInl e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((zModInl e Q).symm.symm (zMod_2 ((zModInl e Q).symm pr) ((zModInl e q).symm d))).1 =
        zMod_2 pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (zModInl e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((zModInl e Q).apply_symm_apply pr)
    have h2 : (zModInl e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((zModInl e q).apply_symm_apply d)
    show (zModInl e Q).symm pr (e.symm (Sum.inl i)) +
      (((zModInl e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := pushInProof (hMap_290 := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => zMod_2 a d.1)
    (fun d => bijectiveGt d.1) hfst h3
  have h5 := pushInProof_2 (hMap_290 := zMod_2) (fun _ _ => rfl) h4
  have hn : CondSuccCondition (push (comapSubmodule (zModInl e Q).symm (FamilyOperations.uniqueApplySymmApply (zModInl e Q).symm)
      (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (FamImpl.productSubmodules fun i => (J (e.symm (Sum.inl i))).toNeZeroSubmoduleZModDigitsData.toFamImpl) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, hFilterIdentity⟩ := isRatLeSqrt (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : IsUniformLocal (pairVariables X₁ V) :=
      IsUniformLocal.comp (indepIff.2 ⟨hV, hX₁, hFilterIdentity⟩) (ResidueGeometry.uniqueApplySymmApply (Equiv.prodComm _ _))
    rw [pushIdentity _ X₁ V hp]
    let A : MixedSampleSpace → ∀ α, ZMod (Q α) := fun o => (zModInl e Q).symm (X₁ o, V o)
    have hA : IsUniformLocal A := IsUniformLocal.comp hp (ResidueGeometry.uniqueApplySymmApply (zModInl e Q).symm)
    have hasCompactSupportInProof_5 := ((iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA).1
    have hsplit := spanIdentity_140 e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (hasCompactSupportInProof_5 α), (J α).mean _ (hasCompactSupportInProof_5 α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((zModInl e Q).apply_symm_apply (X₁ o, V o))
    have hA0Impl : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((zModInl e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, hA0Impl] at hsplit
    have hY : (comapSubmodule (zModInl e Q).symm (FamilyOperations.uniqueApplySymmApply (zModInl e Q).symm)
        (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (pairVariables X₁ V) =
        boxSum Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := boxSum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := boxSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have hFamIdentity : P₁ = (FamImpl.productSubmodules fun i => (J (e.symm (Sum.inl i))).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X₁ := rfl
    have hEvalIdentity_21 : P₀ = (FamImpl.productSubmodules fun j => (J (e.symm (Sum.inr j))).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V := rfl
    have hAffineSpaceULift : IsFixedByStabilizer X₁ P₁ := hFamIdentity ▸ (FamImpl.productSubmodules fun i => (J (e.symm (Sum.inl i))).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix X₁ hX₁
    have hSubmoduleMatrixEqFam_3 : IsFixedByStabilizer V P₀ := hEvalIdentity_21 ▸ (FamImpl.productSubmodules fun j => (J (e.symm (Sum.inr j))).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix V hV
    have hFamIdentity_19 : P₀.firstMoment = 0 := hEvalIdentity_21 ▸ (FamImpl.productSubmodules fun j => (J (e.symm (Sum.inr j))).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean V hV
    rw [boxMidIdentityEq, projectionToBaseCongrMatrixEq hFilterIdentity (ExportDependsOnTheory.submoduleInjectiveSubmodule X₁) (matrixCondition_2 hFamIdentity_19) hSubmoduleMatrixEqFam_3 hAffineSpaceULift,
      ENNRealIsDenseTheory.uIdentity_4 hAffineSpaceULift, ← hFamIdentity, dist_self]
  have h6Impl := actInProof (actInProof_3 h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine zModGt_105 (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (famZMod_25 e y) h6Impl
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end ArtinLSeries.ResidueFamilyEstimates
