module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.PairRev
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LocLeMul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Pair

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem addIdentity_838 (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ hNeInProof
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl hNeInProof
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem spanIdentity_136 {K : Type} [Field K] (W : GaussianGeometry K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (hA : IsUniformLocal A) :
    boxSum (Finset.range r) (fun i => entropyFiltration W fun o => zMod_37 i (A o)) ⊞₂ ρ₀ • entropyFiltration W A =
      normLeBoundedContinuousFunction W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : MutuallyIndependent (fun α o => A o α) := ArtinLSeries.TableGenTheory.cardZModGt hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have mulLeAdd : (fun i => entropyFiltration W fun o => zMod_37 i (A o)) = fun i =>
      normLeBoundedContinuousFunction W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact singleIdentity_15 W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have hallImpl : entropyFiltration W A = normLeBoundedContinuousFunction W (fun α o => A o α) 1 := (yIdentity W hI hL).symm
  rw [mulLeAdd, spanEqSum W hK hI hL, hallImpl, ← spanIdentitySmulApplyEq, ← addIdentity_48 W hK hI hL, addIdentity_838]

private theorem measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) : MeasurableCondition n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem existsFinDual {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m} {A : MixedSampleSpace → ∀ α, ZMod (Q α)} (h : IsUniformLocal (pairVariables E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (fun o => E o α) (x α))
    (hy : ∀ α, IsPolarToInvariants (y α) ∧ IsFixedByStabilizer (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, MixedSampleSpace → Γ s := fun s => Sum.rec (motive := fun s => MixedSampleSpace → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : IsUniformLocal fun o s => Z s o := by
    have h' := ExportDependsOnTheory.submoduleIndep h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : MutuallyIndependent Z := ((iffCardSubmoduleIndep (E := Z)).1 hU).2
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => IsPolarToInvariants (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      IsFixedByStabilizer (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, spanInProof_19, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem spanIdentity_131 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, MeasurableCondition n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : MixedSampleSpace → ∀ α, ZMod (Q α))
    (hI : MutuallyIndependent (fun α => pairVariables (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, IsUniformLocal (pairVariables (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    boxSum Finset.univ (fun α => spanRange (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        normLeBoundedContinuousFunction (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      boxSum Finset.univ (fun α => spanRange (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        normLeBoundedContinuousFunction (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : IsUniformLocal fun o α => (F o α, A o α) :=
    (iffCardSubmoduleIndep (E := fun α => pairVariables (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let valuationLtOne_3 : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have analyticAtInProof_74 : IsUniformLocal (pairVariables F A) := ExportDependsOnTheory.submoduleIndep hV valuationLtOne_3
  let starIdentity_2 : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have hEAImpl : IsUniformLocal (pairVariables (fun o α => F o α + κ α (A o α)) A) := ExportDependsOnTheory.submoduleIndep analyticAtInProof_74 starIdentity_2
  have hcoord : ∀ {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, IsUniformLocal (pairVariables E A) → ∀ α, IsUniformLocal fun o => E o α :=
    fun hE α => ((iffCardSubmoduleIndep (E := fun α o => _)).1 (indepIff.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (indepIff.1 (hU α)).2.1.1
  have hparImpl : ∀ α, IsPolarToInvariants (entropyFiltration W fun o => A o α) ∧ IsFixedByStabilizer (fun o => A o α) (entropyFiltration W fun o => A o α) :=
    fun α => ⟨matrixCondition (hL α), submoduleMatrix_3 (hL α)⟩
  have hptImpl : ∀ {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, IsUniformLocal (pairVariables E A) → ∀ α,
      IsPolarToInvariants (spanRange S n (wt ρ₀ α • g α) fun o => E o α) ∧
        IsFixedByStabilizer (fun o => E o α) (spanRange S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.coneMatrixCondition (hcoord hE α)).2 _ (Cone.coneSpanRange S (measurableCondition_2 (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := existsFinDual hEAImpl _ _ (hptImpl hEAImpl) hparImpl
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := existsFinDual analyticAtInProof_74 _ _ (hptImpl analyticAtInProof_74) hparImpl
  have htermImpl : ∀ α, (spanRange S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • entropyFiltration W (fun o => A o α) =
      (spanRange S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • entropyFiltration W (fun o => A o α) := fun α =>
    Cone.spanRangeIdentity_3 S (κ α) (measurableCondition_2 (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (indepIff.1 (hU α)).1 (indepIff.1 (hU α)).2.2
  unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
  rw [spanIdentity_45 hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), spanIdentity_45 hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext htermImpl)

private theorem xEqY {X : Type} [MetricSpace X] [RadialMetricAction X] {y y' : X}
    (h₁ : conePairing y y = conePairing y y') (h₂ : conePairing y' y = conePairing y' y') : y = y' := by
  have key : ∀ a b : X, conePairing a b = (radius a ^ 2 + radius b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def matrixDep_7 (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := zMod_90 (some u)
  map_zero' := by
    funext p
    simp only [zMod_90, aevalIdentity_6, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [zMod_90, aevalIdentity_6, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem zModGt_84 {m : ℕ} [NeZero m] (u : ℤ) {E₁ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m} (hCoeffMemExpBound : IsUniformLocal E₁) :
    IsUniformLocal fun o => zMod_90 (some u) (E₁ o) := by
  refine hCoeffMemExpBound.comp (cardEqFintypeCardCardSubtype (matrixDep_7 m u) fun y => ⟨zMod_90 (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (matrixInProof_53 r (u : ZMod m)) (Matrix.mulVec (matrixInProof_53 r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, matrixIdentity_46, Int.cast_neg, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

theorem coreInProof_71 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, MeasurableCondition n (g α))
    (E₁ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hCoeffMemExpBound : IsUniformLocal E₁) (A : MixedSampleSpace → ∀ α, ZMod (Q α))
    (hA : IsUniformLocal A) :
    coreInProof_24 (w := w) P n (artinLSeriesMatrix ρ₀ g) E₁ v ⊞₂ coreInProof_27 (w := w) P ρ₀ A =
      boxSum Finset.univ (fun α => spanRange (w.sys P h) n (wt ρ₀ α • g α) fun o => zMod_90 v (E₁ o) α) ⊞₂
        normLeBoundedContinuousFunction (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : AlgebraicClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold coreInProof_27
  rw [spanIdentity_136 (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold coreInProof_24
  simp only [h, ↓reduceDIte]
  have hMeasurableConditionIdentity_18 : ∀ α, MeasurableCondition n (wt ρ₀ α • g α) := fun α => measurableCondition_2 (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, coneInProof_45, hmem, -⟩ := S.matrixEqZero_5 (E := fun α o => E₁ o α) hCoeffMemExpBound
    have hptImpl : ∀ α (a : ℕ → ℝ → ℝ≥0), MeasurableCondition n a → spanRange S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.coneSpanRange S ha)
    have hinImpl : ∀ φ, coneRev S n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      ZeroFreeHalfPlane.spanMembership coneInProof_45 _ fun j => hptImpl (φ, j) _ (hMeasurableConditionIdentity_18 (φ, Fin.rev j))
    have hin' : ∀ α, (spanRange S n (wt ρ₀ α • g α) fun o => zMod_90 none (E₁ o) α) ∈ ℒ :=
      fun α => hptImpl (α.1, Fin.rev α.2) _ (hMeasurableConditionIdentity_18 α)
    have hip : ∀ z ∈ ℒ, conePairing z (boxSum Finset.univ fun φ => coneRev S n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        conePairing z (boxSum Finset.univ fun α => spanRange S n (wt ρ₀ α • g α) fun o => zMod_90 none (E₁ o) α) := by
      intro z hz
      rw [ZeroFreeHalfPlane.matrixIdentity_40 coneInProof_45 hz _ hinImpl, ZeroFreeHalfPlane.matrixIdentity_40 coneInProof_45 hz _ hin', Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show coneRev S n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          boxSum Finset.univ (fun j => spanRange S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        ZeroFreeHalfPlane.matrixIdentity_40 coneInProof_45 hz _ fun j => hptImpl (φ, j) _ (hMeasurableConditionIdentity_18 (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [zMod_90, wt]
    exact xEqY (hip _ (ZeroFreeHalfPlane.spanMembership coneInProof_45 _ hinImpl)) (hip _ (ZeroFreeHalfPlane.spanMembership coneInProof_45 _ hin'))
  | some u =>
    have hG := zModGt_84 u hCoeffMemExpBound
    obtain ⟨ℒ, coneInProof_45, hmem, -⟩ := S.matrixEqZero_5 (E := fun α o => zMod_90 (some u) (E₁ o) α) hG
    have hptImpl : ∀ α (a : ℕ → ℝ → ℝ≥0), MeasurableCondition n a → spanRange S n a (fun o => zMod_90 (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.coneSpanRange S ha)
    have hinImpl : ∀ φ, coneRev S n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      ZeroFreeHalfPlane.spanMembership coneInProof_45 _ fun i => hptImpl (φ, i) _ (hMeasurableConditionIdentity_18 (φ, i))
    have hin' : ∀ α, (spanRange S n (wt ρ₀ α • g α) fun o => zMod_90 (some u) (E₁ o) α) ∈ ℒ :=
      fun α => hptImpl α _ (hMeasurableConditionIdentity_18 α)
    have hip : ∀ z ∈ ℒ, conePairing z (boxSum Finset.univ fun φ => coneRev S n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        conePairing z (boxSum Finset.univ fun α => spanRange S n (wt ρ₀ α • g α) fun o => zMod_90 (some u) (E₁ o) α) := by
      intro z hz
      rw [ZeroFreeHalfPlane.matrixIdentity_40 coneInProof_45 hz _ hinImpl, ZeroFreeHalfPlane.matrixIdentity_40 coneInProof_45 hz _ hin', Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show coneRev S n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          boxSum Finset.univ (fun i => spanRange S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => zMod_90 (some u) (E₁ o) (φ, i)) from rfl]
      exact ZeroFreeHalfPlane.matrixIdentity_40 coneInProof_45 hz _ fun i => hptImpl (φ, i) _ (hMeasurableConditionIdentity_18 (φ, i))
    exact xEqY (hip _ (ZeroFreeHalfPlane.spanMembership coneInProof_45 _ hinImpl)) (hip _ (ZeroFreeHalfPlane.spanMembership coneInProof_45 _ hin'))

end ArtinLSeries.Pair
