module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.ResidueBoxFamilies.CoefficientNets.DifferentialEqAevalAeval
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SubmoduleCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def zMod_233 (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem spanIdentity_162 {𝒦 : Set w.A.M.F} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : boxSum Finset.univ u = u α ⊞₂ boxSum (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [spanIdentity_4 spanInProof_19 (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem submoduleMatrixSpan_3 {𝒦 : Set w.A.M.F} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) {Δ : Type} {Z : MixedSampleSpace → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, IsFixedByStabilizer Z (u β)) : IsFixedByStabilizer Z (boxSum s u) := by
  induction s using Finset.induction_on with
  | empty => rw [spanEqZero]; exact MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z
  | insert a s ha ih =>
    rw [spanIdentity_4 spanInProof_19 ha (fun i _ => hu i)]
    exact ENNRealIsDenseTheory.submoduleMatrixGt (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem matrixConditionSpan_7 {𝒦 : Set w.A.M.F} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) (hN : ∀ y ∈ 𝒦, IsPolarToInvariants y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : IsPolarToInvariants (boxSum s u) :=
  hN _ (SmulBoxMatrixInfixlData.spanMembership spanInProof_19 fun i _ => hu i)

theorem distLeAdd_28 (K : ∀ α, FamImpl w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : MixedSampleSpace → ∀ β, ZMod (q β)} {X : MixedSampleSpace → Γ} (hUX : IsUniformLocal (pairVariables U X)) (actInProof_35 : IsUniformLocal (pairVariables U' X))
    (hValuationIff : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (hcar : eventProbability (fun o => lieLeNorm (fun o => U' o α) o ≠
      lieLeNorm (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (hInrGt_2 : eventProbability (fun o => lieLeNorm (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + lieLeNorm (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((FamImpl.productSubmodules K).Y U ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => c (X o)))
      ((FamImpl.productSubmodules K).Y U' ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : MixedSampleSpace → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with hVdef
  set F : w.A.M.F := entropyFiltration w.A.toGaussianGeometry (fun o => c (X o)) with hArgIdentity
  obtain ⟨hU, hX, hIndepIff_64⟩ := indepIff.1 hUX
  obtain ⟨hU', -, -⟩ := indepIff.1 actInProof_35
  obtain ⟨hUc, hIndepEqAlgebraicIndependent⟩ := (iffCardSubmoduleIndep (E := fun β o => U o β)).1 hU
  obtain ⟨hHUInProof_4, hHUInProof_5⟩ := (iffCardSubmoduleIndep (E := fun β o => U' o β)).1 hU'
  have hAct_3 : IsUniformLocal (pairVariables (fun o => U o α) X) :=
    indepIff.2 ⟨hUc α, hX, hIndepIff_64.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : IsUniformLocal V := IsUniformLocal.computableGt (IsUniformLocal.addGt hAct_3 (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : MixedSampleSpace → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with spaceInProof_38
  set Z' : MixedSampleSpace → ZMod (q α) × Γ := pairVariables (fun o => U o α) X with evalInProof_36
  have indepInProof_43 : Indep Z Z' := by
    have h := IsUniformLocal.comp hUX (uniqueApplySymmApply (zMod_233 (q := q) (Γ := Γ) α))
    exact (indepIff.1 h).2.2
  have hSpaceMembership : Loc fun o => c (X o) := Loc.comp hX.1 c
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer Z' F := IsFixedByStabilizer.mono (submoduleMatrix_3 hSpaceMembership) (fun o o' h => by
    simp only [evalInProof_36, pairVariables, Prod.mk.injEq] at h; simp only [h.2])
  have hJU : IsFixedByStabilizer Z' (J.Y fun o => U o α) := IsFixedByStabilizer.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [evalInProof_36, pairVariables, Prod.mk.injEq] at h; exact h.1)
  have hJV : IsFixedByStabilizer Z' (J.Y V) := IsFixedByStabilizer.mono (J.fix _ hV) (fun o o' h => by
    simp only [evalInProof_36, pairVariables, Prod.mk.injEq] at h; simp only [hVdef, h.1, h.2])
  obtain ⟨𝒦, spanInProof_19, hmem, hN⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hIndepEqAlgebraicIndependent
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨matrixCondition_2 ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨setInProof_5, midInProof_3, hmemImpl, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hHUInProof_5
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨matrixCondition_2 ((K β).mean _ (hHUInProof_4 β)), (K β).fix _ (hHUInProof_4 β)⟩
  set sumMemSubmodule_2 : w.A.M.F := boxSum (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with hrestImpl
  have hSpanIdentity_14 : boxSum (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = sumMemSubmodule_2 := by
    refine spanIdentity fun β hβ => ?_
    have hNeInProof : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [hValuationIff _ β hNeInProof]
  have hMatrixConditionIdentity_18 : IsPolarToInvariants sumMemSubmodule_2 := matrixConditionSpan_7 spanInProof_19 hN _ _ hmem
  have hSubmoduleMatrixIdentity_120 : IsFixedByStabilizer Z sumMemSubmodule_2 := submoduleMatrixSpan_3 spanInProof_19 _ _ hmem fun β hβ =>
    IsFixedByStabilizer.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [spaceInProof_38] using this)
  have hPU : (FamImpl.productSubmodules K).Y U = (J.Y fun o => U o α) ⊞₂ sumMemSubmodule_2 := by
    show boxSum Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [spanIdentity_162 spanInProof_19 α _ hmem, hK]
  have hPU' : (FamImpl.productSubmodules K).Y U' = (J.Y fun o => U' o α) ⊞₂ sumMemSubmodule_2 := by
    show boxSum Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [spanIdentity_162 midInProof_3 α _ hmemImpl, hK, hSpanIdentity_14]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine ArtinLSeries.MatrixDimDimData.distLeMul_10 w J J (submoduleInProof_35 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hSpaceMembership hcard (hUc α) ?_ κ hV ?_
    · exact (hIndepIff_64.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using hInrGt_2
  have hfarImpl : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T :=
    PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w J J (hHUInProof_4 α) hV hp hcar
  have hA := (distIdentity_3 (W := w.A.toGaussianGeometry) indepInProof_43 hMatrixConditionIdentity_18 hSubmoduleMatrixIdentity_120 hJU hSubmoduleMatrixIdentity).2
  have hB := (distIdentity_3 (W := w.A.toGaussianGeometry) indepInProof_43 hMatrixConditionIdentity_18 hSubmoduleMatrixIdentity_120 hJV hSubmoduleMatrixIdentity).2
  have hC := (distIdentity_3 (W := w.A.toGaussianGeometry) indepInProof_43 hMatrixConditionIdentity_18 hSubmoduleMatrixIdentity_120 (ENNRealIsDenseTheory.submoduleMatrixGt hJV hSubmoduleMatrixIdentity)
    (ENNRealIsDenseTheory.submoduleMatrixGt hJU hSubmoduleMatrixIdentity)).1
  rw [hPU, hPU']
  calc dist ((J.Y fun o => U o α) ⊞₂ sumMemSubmodule_2 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ sumMemSubmodule_2 ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ sumMemSubmodule_2 ⊞₂ F) (J.Y V ⊞₂ sumMemSubmodule_2 ⊞₂ F) +
        dist (J.Y V ⊞₂ sumMemSubmodule_2 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ sumMemSubmodule_2 ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [boxMidIdentityEq (J.Y fun o => U o α), boxMidIdentityEq (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (distBound _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (distBound _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact hfarImpl

end Step

section actInProof_43

variable {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ carrierInProof : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def zMod_121 (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem actComapSubmodule_4 (f : Γ₀ → ∀ α, ZMod (q' α)) (hbal_2 : SubmoduleCondition_3 f) (hCardIdentity_30 : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, FamImpl w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = FamilyOperations.aevalIff)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.AtTopMeasureCondition sc (q' α) (a α)) (hMulNonneg_4 : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → carrierInProof) (c : Γ → Θ) (hgcImpl : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => zMod_121 f act S a x)
    (hcar : ∀ (A : MixedSampleSpace → Γ₀) (X : MixedSampleSpace → Γ), IsUniformLocal (pairVariables A X) → ∀ α ∈ L,
      eventProbability (fun o => lieLeNorm (fun o => f (act (A o) (X o)) α) o ≠
        lieLeNorm (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (hInrGt_2 : ∀ (A : MixedSampleSpace → Γ₀) (X : MixedSampleSpace → Γ), IsUniformLocal (pairVariables A X) → ∀ α ∈ L,
      eventProbability (fun o => lieLeNorm (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + lieLeNorm (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (FamilyOperations.comapSubmodule f hbal_2 (FamImpl.productSubmodules K)) (famInProof_11 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X modInProof => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have hFeqImpl : entropyFiltration w.A.toGaussianGeometry (fun o => g (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => c (X o)) :=
    leAntisymmSetoidBoundEq (fun o o' h => (hgcImpl _ _).2 h) (fun o o' h => (hgcImpl _ _).1 h)
  have hSubLeMul : (famInProof_11 (w := w) 1 g).Y X = entropyFiltration w.A.toGaussianGeometry (fun o => c (X o)) := by
    rw [famInProof_13, one_smul, hFeqImpl]
  have hZModEqBy_15 : ∀ S : Finset σ, IsUniformLocal (pairVariables (fun o => zMod_121 f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (zMod_121 f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (zMod_121 f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, hCardIdentity_30]
    exact IsUniformLocal.comp modInProof (uniqueApplySymmApply (Equiv.ofBijective _ hb))
  have hstepImpl : ∀ S ⊆ L, dist ((FamImpl.productSubmodules K).Y (fun o => zMod_121 f act ∅ (A o) (X o)) ⊞₂
      entropyFiltration w.A.toGaussianGeometry (fun o => c (X o)))
      ((FamImpl.productSubmodules K).Y (fun o => zMod_121 f act S (A o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro hSLImpl
      have eNNRealOfReal_10 : α ∈ L := hSLImpl (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => hSLImpl (Finset.mem_insert_of_mem hβ))
      have h2 := distLeAdd_28 (sc := sc) K α (J α) (hMulNonneg_4 α eNNRealOfReal_10) c hcard (κ α) (hZModEqBy_15 S) (hZModEqBy_15 (insert α S))
        (fun o β hβ => by simp [zMod_121, Finset.mem_insert, hβ]) hp
        (by
          have := hcar A X modInProof α eNNRealOfReal_10
          simpa [zMod_121, hα] using this)
        (by
          have := hInrGt_2 A X modInProof α eNNRealOfReal_10
          simpa [zMod_121, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => zMod_121 f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [zMod_121]
  have hL : (FamImpl.productSubmodules K).Y (fun o => zMod_121 f act L (A o) (X o)) = (FamImpl.productSubmodules K).Y (fun o => f (act (A o) (X o))) := by
    show boxSum Finset.univ _ = boxSum Finset.univ _
    refine spanIdentity fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [zMod_121, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have hmainImpl := hstepImpl L le_rfl
  rw [h0, hL] at hmainImpl
  show dist ((FamImpl.productSubmodules K).Y (fun o => f (A o)) ⊞₂ (famInProof_11 (w := w) 1 g).Y X)
    ((FamImpl.productSubmodules K).Y (fun o => f (act (A o) (X o))) ⊞₂ (famInProof_11 (w := w) 1 g).Y X) ≤ _
  rw [hSubLeMul]
  exact hmainImpl

end actInProof_43

section RangeCondition_2

theorem uEqV_19 {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (hvImpl : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, conePairing z u = conePairing z v) : u = v := by
  have h1 := h u hu
  have h2 := h v hvImpl
  have hd := integrableOnEqIoi u v
  rw [← matrixEqPow, ← matrixEqPow] at hd
  have hc : conePairing v u = conePairing u v := matrixIdentity v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def famZMod_21 (K : ∀ α : Fin κ × Fin (m + 1), FamImpl w (ZMod (q α))) (i' : ℕ) : FamImpl w (∀ α, ZMod (q α)) :=
  FamImpl.productSubmodules fun α => if (α.2 : ℕ) ≤ i' then K α else FamilyOperations.aevalIff

theorem spanIdentity_164 {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) (t : ℕ → FamImpl w Γ)
    (X : MixedSampleSpace → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (differentialEqAevalAeval t n).Y X = boxSum (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, spanEqZero]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, spanIdentity_4 spanInProof_19 (by simp) hmem]
    show (differentialEqAevalAeval t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), boxMidIdentityEq]

theorem famGt_10 (K : ∀ α : Fin κ × Fin (m + 1), FamImpl w (ZMod (q α))) :
    FamilyOperations.CondSuccCondition (FamImpl.productSubmodules fun α => FamImpl.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (differentialEqAevalAeval (famZMod_21 K) m) 0 := by
  classical
  intro X hX
  obtain ⟨hXc, singleInProof_50⟩ := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) singleInProof_50
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨matrixCondition_2 ((K α).mean _ (hXc α)), (K α).fix _ (hXc α)⟩
  have hlowImpl : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else FamilyOperations.aevalIff).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have hByIdentity_522 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact spanInProof_19.zero
  have hpi : ∀ i', (famZMod_21 K i').Y X =
      boxSum Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show boxSum Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else FamilyOperations.aevalIff).Y fun o => X o α) = _
    exact spanIdentity fun α _ => hlowImpl i' α
  have hFamZModIdentity_2 : ∀ i', (famZMod_21 K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact SmulBoxMatrixInfixlData.spanMembership spanInProof_19 fun α _ => hByIdentity_522 i' α
  rw [spanIdentity_164 spanInProof_19 _ X m fun i _ => hFamZModIdentity_2 i]
  have hL : (FamImpl.productSubmodules fun α => FamImpl.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      boxSum Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have hLLeM : (boxSum Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    SmulBoxMatrixInfixlData.spanMembership spanInProof_19 fun α _ => spanInProof_19.smul _ _ (hmem α)
  have isLtInProof_6 : (boxSum (Finset.range m) fun i => (famZMod_21 K i).Y X) ∈ 𝒦 :=
    SmulBoxMatrixInfixlData.spanMembership spanInProof_19 fun i _ => hFamZModIdentity_2 i
  rw [uEqV_19 hLLeM isLtInProof_6 ?_, dist_self]
  intro z hz
  rw [IndepIsDenseTheory.matrixIdentity_40 spanInProof_19 hz (fun α _ => spanInProof_19.smul _ _ (hmem α)),
    IndepIsDenseTheory.matrixIdentity_40 spanInProof_19 hz (fun i _ => hFamZModIdentity_2 i)]
  simp_rw [hpi, IndepIsDenseTheory.matrixIdentity_40 spanInProof_19 hz (fun α _ => hByIdentity_522 _ α), matrixIdentity_2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hcnt : ∑ i ∈ Finset.range m, conePairing z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * conePairing z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hcnt]
  have hfil : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [hfil, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end RangeCondition_2

end ArtinLSeries.SubmoduleCondition_2
