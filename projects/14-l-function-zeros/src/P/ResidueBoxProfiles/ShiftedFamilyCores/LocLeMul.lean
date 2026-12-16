module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MulBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.LogBound
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.DivLeDivIffLe
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.TableGenTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory
open ArithmeticProofFramework.PrimePowerModules Matrix IsCompleteCAT0

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section Gen
variable {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type}

theorem spanMemS (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : boxSum s u ∈ S := by
  unfold boxSum
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem spanIdentity_163 (g : mixedRenamingGroup) (s : Finset ι) (u : ι → W.M.F) : g • boxSum s u = boxSum s fun i => g • u i := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp [valueEqZero_4]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, isometrySmulLipschitzWithEq, ih]

theorem distBound_44 (s : Finset ι) (u u' : ι → W.M.F) :
    dist (boxSum s u) (boxSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold boxSum
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem aevalIdentityGt {Z : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hZImpl : IsUniformLocal Z) (u : ℤ) :
    IsUniformLocal fun o => aevalIdentity_6 (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine hZImpl.comp (cardEqFintypeCardCardSubtype (matrixInProof_53 r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨matrixInProof_53 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show matrixInProof_53 r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (matrixInProof_53 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

theorem zModGtSys {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (v : SpecAlgebraicClosureCarrier) :
    Eqv fun Z : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => coneRev (w.sys P h7) n a Z v := by
  intro g Z hZImpl
  cases v with
  | none => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z hZImpl
  | some u => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv (w.sys P h7) ha).eqv g _ (aevalIdentityGt P n hZImpl u)

theorem distLeMul_65 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) {ϱ : ℝ≥0} (hLamBound_3 : ∀ i, ∀ μ ∈ windowRange (P : ℕ), a i 0 μ ≤ ϱ)
    (v : SpecAlgebraicClosureCarrier) {Z₁ Z₂ : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : IsUniformLocal Z₁) (h₂ : IsUniformLocal Z₂) :
    dist (coneRev (w.sys P h7) n a Z₁ v) (coneRev (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact ZeroFreeHalfPlane.Cone.distLeMul_19 (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => hLamBound_3 (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (ZeroFreeHalfPlane.Cone.distLeMul_19 (w.sys P h7) ha hLamBound_3 (aevalIdentityGt P n h₁ u) (aevalIdentityGt P n h₂ u)).trans ?_
    gcongr
    refine logIdentityCardBoundLe ((h₁.1.evalEqZero h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [aevalIdentity_6, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section SignTypeValCondition
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem addGt_30 {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (φ : Φ) :
    IsUniformLocal fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem locUnfold_2 (h7 : 7 ≤ (P : ℕ)) (a : Φ → FinSignTypeAttributeData r) (ha : ∀ φ, MeasurableConditionCondition n (a φ)) (v : SpecAlgebraicClosureCarrier)
    {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (g : mixedRenamingGroup) :
    g • coreInProof_24 (w := w) P n a E v = coreInProof_24 (w := w) P n a (moveVar g E) v := by
  unfold coreInProof_24
  simp only [h7, ↓reduceDIte]
  rw [spanIdentity_163]
  refine spanIdentity fun φ _ => ?_
  exact zModGtSys P h7 n (ha φ) v g _ (addGt_30 P n hE φ)

theorem distInProof_5 (h7 : 7 ≤ (P : ℕ)) (a : Φ → FinSignTypeAttributeData r) (ha : ∀ φ, MeasurableConditionCondition n (a φ)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ φ i, ∀ μ ∈ windowRange (P : ℕ), a φ i 0 μ ≤ ϱ) (v : SpecAlgebraicClosureCarrier)
    {E₁ E₂ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂) :
    dist (coreInProof_24 (w := w) P n a E₁ v) (coreInProof_24 (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold coreInProof_24
  simp only [h7, ↓reduceDIte]
  refine (distBound_44 _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (distLeMul_65 P h7 n (ha φ) (hLamBound_3 φ) v (addGt_30 P n h₁ φ) (addGt_30 P n h₂ φ)).trans ?_
  gcongr
  refine logIdentityCardBoundLe ((h₁.1.evalEqZero h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end SignTypeValCondition

section CondSuccCondition
variable {K : Type} [Field K] {W : GaussianGeometry K}

theorem submoduleMatrixLePow {Γ : Type} (Z : MixedSampleSpace → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : mixedRenamingGroup, moveVar g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, IsFixedByStabilizer Z q ∧ dist q u ≤ η := by
  let G : Subgroup mixedRenamingGroup := adjoinLeSubmodule (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : mixedRenamingGroup)⟩
  have hK : IsClosedConvexNonempty (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, hLogBound_46⟩ := distLeR_2 (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (setoidIff_2.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, setoidIff_2.1 hc⟩, hLogBound_46⟩

end CondSuccCondition


section tableInProof_21

theorem cardZModGt {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : MixedSampleSpace → ∀ α, ZMod (q α)} (hA : IsUniformLocal A) : MutuallyIndependent fun α o => A o α := by
  have hU : IsUniformLocal fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (volumeIco hU α).1, fun c => ?_⟩
  have h1 : eventProbability (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, eventProbability (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(volumeIco hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem addMonoidHomEvalAddMonoidHomGt_2 {A : MixedSampleSpace → ∀ α, ZMod (Q α)} (hA : IsUniformLocal A) (i : ℕ) :
    IsUniformLocal fun o => zMod_37 i (A o) := by
  classical
  refine hA.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem matrixCondition_60 (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : MixedSampleSpace → ∀ α, ZMod (Q α)} (hA : IsUniformLocal A) :
    IsPolarToInvariants (coreInProof_27 (w := w) P ρ₀ A) ∧ IsFixedByStabilizer A (coreInProof_27 (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, spanInProof_19, hmem, hN⟩ := matrixConditionMembership (W := W) (cardZModGt hA) (x := fun α => entropyFiltration W fun o => A o α)
    fun α => ⟨matrixCondition (hL α), submoduleMatrix_3 (hL α)⟩
  have mulLeAdd : ∀ i, entropyFiltration W (fun o => zMod_37 i (A o)) ∈ 𝒦 := fun i => by
    have hU := addMonoidHomEvalAddMonoidHomGt_2 hA i
    have isIntegralInProof_182 : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => zMod_37 i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := ZeroFreeHalfPlane.yIdentity W (cardZModGt hU) isIntegralInProof_182
    rw [show (entropyFiltration W fun o => zMod_37 i (A o)) = entropyFiltration W (fun ω j => zMod_37 i (A ω) j) from rfl, ← hm]
    exact spanMemS 𝒦 spanInProof_19.zero spanInProof_19.box _ _ fun p _ => spanInProof_19.smul _ _ (hmem (p.1, p.2.1))
  have hallImpl : entropyFiltration W A ∈ 𝒦 := by
    have hm := ZeroFreeHalfPlane.yIdentity W (cardZModGt hA) hL
    rw [show entropyFiltration W A = entropyFiltration W (fun ω j => A ω j) from rfl, ← hm]
    exact spanMemS 𝒦 spanInProof_19.zero spanInProof_19.box _ _ fun p _ => spanInProof_19.smul _ _ (hmem p)
  have hmemP : coreInProof_27 (w := w) P ρ₀ A ∈ 𝒦 :=
    spanInProof_19.box _ (spanMemS 𝒦 spanInProof_19.zero spanInProof_19.box _ _ fun i _ => mulLeAdd i) _ (spanInProof_19.smul _ _ hallImpl)
  refine ⟨hN _ hmemP, ?_⟩
  have hS0 : IsFixedByStabilizer A (0 : W.M.F) := fun g _ => valueEqZero_4 g
  have hSb : ∀ x : W.M.F, IsFixedByStabilizer A x → ∀ y : W.M.F, IsFixedByStabilizer A y → IsFixedByStabilizer A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]
  have hSMembership_2 : ∀ (c : ℝ≥0) (x : W.M.F), IsFixedByStabilizer A x → IsFixedByStabilizer A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine hSb _ (spanMemS {y | IsFixedByStabilizer A y} hS0 hSb _ _ fun i _ => ?_) _ (hSMembership_2 _ _ (submoduleMatrix_3 hA.1))
  exact (submoduleMatrix_3 (hA.1.comp fun x => zMod_37 i x)).mono fun o o' h => by simp only [Function.comp, h]

end tableInProof_21


section BinEntropyLogCondition
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem locLeMul_2 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (P : Nat.Primes) (errInProof_14 : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : IsUniformLocal E)
    (hEX : ∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : mixedRenamingGroup) (hg : moveVar g X = X) :
    √(H fun o => E o - moveVar g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have hRLeG : moveVar g R = R := by
    show (fun o α => (((moveVar g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have indepInProof_39 : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := eventProbability fun o => E o ≠ R o with hπ₁
  have hMulEqBy_231 : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ eventProbability (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory.measureRealMonoMeasureNeTopLe fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), eventProbability (fun o => E o α ≠ R o α) :=
          ZeroFreeHalfPlane.sumBound_3 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => hEX α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : eventProbability (fun o => moveVar g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.evalEqZero indepInProof_39).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← locIdentity_2 g hloc]
    congr 1
    funext o
    show (moveVar g E o ≠ R o) = (moveVar g E o ≠ moveVar g R o)
    rw [hRLeG]
  set D := fun o => E o - moveVar g E o with hD
  have hderivLift : Loc D := (hLE.evalEqZero (hE.locInProof g).1).comp fun x => x.1 - x.2
  set π := eventProbability fun o => D o ≠ 0 with hπ
  have hIdealIdentity_23 : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ eventProbability (fun o => E o ≠ R o ∨ moveVar g E o ≠ R o) :=
          ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory.measureRealMonoMeasureNeTopLe fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + eventProbability (fun o => moveVar g E o ≠ R o) := ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory.addBound_33 _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := binEntropyBound_2 hderivLift 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have inlInProof_57 := sc.valuePos_2
  have hu := ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory.powBoundInProof_133 hscImpl
  have hc3 := ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory.powBoundInProof_220 (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with starProjectionInProof
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hLogLeS : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have hLogEqLogLeLog_21 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPY
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ u := hscImpl.2.1
  have hnPImpl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left hLogEqLogLeLog_21 (Nat.cast_nonneg _)) logInProof_151
  have hLeq : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have hL0Impl : 0 ≤ L := by rw [hLeq]; positivity
  have hValueNonneg_33 : L ≤ u * u := by
    rw [hLeq]
    exact mul_le_mul hnm hnPImpl (by positivity) hu0
  have hValueNeZero : 0 ≤ π := ExportDependsOnTheory.valueNonneg_6 _
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hVMembership_2 : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := hIdealIdentity_23.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have hBijectiveKerEqSpanEq : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have hMulBound_29 : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right inlInProof_57.le (one_le_pow₀ (by linarith))
    linarith
  have logNumberField_3 : u ≤ sc.T := by linarith
  have primrecSuccPolynomial : π ≤ sc.τ := by
    refine hVMembership_2.trans ?_
    rw [div_le_iff₀ hLtOfLtOfLeIdentity]
    nlinarith
  have hSpanEqBy : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul hVMembership_2 hValueNonneg_33 hL0Impl (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hLtOfLtOfLeIdentity]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul logNumberField_3 logNumberField_3 hu0 (by linarith)
        exact mul_le_mul this logNumberField_3 hu0 (by positivity)
      have hT2Impl : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos hLtOfLtOfLeIdentity 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 inlInProof_57.le]
    linarith
  have hsfImpl := ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory.binEntropyLePow_2 (sc := sc) hValueNeZero (primrecSuccPolynomial.trans hMulBound_29) hSpanEqBy
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans hsfImpl
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.valuePos])

end BinEntropyLogCondition


end ArtinLSeries.TableGenTheory
