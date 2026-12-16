module

public import P.PrimeDigitModels.DigitModelConstruction.FlatForallIff

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (oneIdentity_10)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (monoSubsetUnionLeft)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.IsPolarToInvariants (matrixEqZero_10)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
export _root_.ArithmeticProofFramework.ResidueGeometry.Loc (productSubmodules)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (rangeIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (distBound_7 asymptoticDist distMeasureNonneg zModIdentity_55 smulBoxIdentityGe isClosedMatrixCondition)
export _root_.ArithmeticProofFramework.ResidueGeometry (addIdentity_10 spanIdentity_3 tendstoGeDist_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

section Products

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} {x y V : σ → W.M.F}

theorem spanIdentity_41 (h : MutuallyIndependent Z) (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α))
    (hV : ∀ α, IsPolarToInvariants (V α) ∧ IsFixedByStabilizer (Z α) (V α)) (hs : ∀ α, IsPolarToInvariants (x α ⊞₂ V α)) (t : ℝ≥0) :
    boxSum Finset.univ x ⊞₂ t • boxSum Finset.univ V = boxSum Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), IsRenamingInvariant q → conePairing (x α) q = 0 ∧ conePairing (V α) q = 0 := fun α q hq =>
    ⟨IsPolarToInvariants.matrixEqZero_10 (hx α).1 (IsFixedByStabilizer.monoSubsetUnionLeft (hx α).2 (h.1 α)) hq,
      IsPolarToInvariants.matrixEqZero_10 (hV α).1 (IsFixedByStabilizer.monoSubsetUnionLeft (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : MixedSampleSpace => ()) := by
    refine ⟨Loc.productSubmodules h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [ExportDependsOnTheory.oneIdentity_10 (fun _ => trivial : ∀ _ : MixedSampleSpace, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, IsPolarToInvariants y ∧ IsFixedByStabilizer (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨isClosedMatrixCondition (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (submoduleMatrixIsClosed _).1.box _ ((submoduleMatrixIsClosed _).1.smul a _ (hx α).2) _ ((submoduleMatrixIsClosed _).1.smul b _ (hV α).2)⟩
  rw [spanIdentity_3]
  exact (matrixConditionEqDist h hind (fun α => let hf := smulBoxIdentityGe (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, RadialMetricAction.zero_smul', boxEqTop]⟩)
    (fun α => ⟨0, t, by rw [RadialMetricAction.zero_smul', xIdentity]⟩) (submoduleMatrixIsClosed _).1.zero
    (submoduleMatrixIsClosed _).1.zero).2.2.2

theorem spanUniv_16 (h : MutuallyIndependent Z) (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α))
    (hy : ∀ α, IsPolarToInvariants (y α) ∧ IsFixedByStabilizer (Z α) (y α)) (hV : ∀ α, IsPolarToInvariants (V α) ∧ IsFixedByStabilizer (Z α) (V α))
    (mvPolynomialBound_2 : ∀ α, IsPolarToInvariants (x α ⊞₂ V α)) (subIsSymm : ∀ α, IsPolarToInvariants (y α ⊞₂ V α)) (isOpenMemTarget : ∀ α, IsAsymptotic (V α) (x α) (y α)) :
    IsAsymptotic (boxSum Finset.univ V) (boxSum Finset.univ x) (boxSum Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => isOpenMemTarget α]
    exact tendsto_finsetSum Finset.univ fun α _ => tendstoGeDist_2 (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendstoGeDist_2 _ _ _) hsum fun t => ?_)
    (distMeasureNonneg _ _ _)
  rw [spanIdentity_41 h hx hV mvPolynomialBound_2 t, spanIdentity_41 h hy hV subIsSymm t]
  exact distBound_7 _ _ _

theorem iInfCongrConeEq {Δ Θ : Type} {Y : MixedSampleSpace → Δ} {Y' : MixedSampleSpace → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : IsPolarToInvariants V) (hV : IsFixedByStabilizer Y V) (powerSeriesCoeff_13 : IsFixedByStabilizer Y' Ξ) (hx : IsFixedByStabilizer Y' x) (hy : IsFixedByStabilizer Y' y) :
    asymptoticDist (V ⊞₂ Ξ) x y = asymptoticDist Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : IsFixedByStabilizer Y' a) (hb : IsFixedByStabilizer Y' b) =>
    distIdentity_3 h (hN.smul t) ((submoduleMatrixIsClosed Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, IsFixedByStabilizer Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [boxIdentity, boxMidIdentityEq z, ← (hc t ((submoduleMatrixIsClosed Y').1.smul t _ powerSeriesCoeff_13) hz).2, boxMidIdentityEq (t • Ξ)]
  unfold asymptoticDist
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((submoduleMatrixIsClosed Y').1.box _ hx _ ((submoduleMatrixIsClosed Y').1.smul t _ powerSeriesCoeff_13))
    ((submoduleMatrixIsClosed Y').1.box _ hy _ ((submoduleMatrixIsClosed Y').1.smul t _ powerSeriesCoeff_13))).1

end Products

private theorem spanIdentity_130 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : SmulBoxMatrixInfixlData 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((boxSum Finset.univ fun α => boxSum s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • boxSum s F)) =
      boxSum Finset.univ fun α => boxSum s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.spanMembership hF)
  simp only [h.spanIdentity_5 (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← spanIdentity_3]
  rw [h.spanIdentity_5 (fun α _ => h.spanMembership (ha α)) fun _ _ => hS, spanEqCard, Finset.card_univ,
    mul_smul]

private theorem indicatorIdentityIdentity_12 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {ϱ : ℝ≥0} (hLamBound_3 : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : IsUniformLocal (submoduleZMod_14 i a E)) :
    D.weightedFiltration γ (digitAt p i ∘ natDegreeNeEval a E) ⊞₂ ϱ • entropyFiltration W (zModQ i E) =
      D.weightedFiltration γ (submoduleZMod_14 i a E) ⊞₂ ϱ • entropyFiltration W (zModQ i E) := by
  obtain ⟨κ, hκ⟩ := zModIdentity_55 hi a
  have e : digitAt p i ∘ natDegreeNeEval a E = fun ω => submoduleZMod_14 i a E ω + κ (zModQ i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (submoduleZMod_14 i a E) (zModQ i E) :=
    indepGt_3 (zModGt hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (polynomialIdentityIffZMod_2 hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact addIdentity_10 (D.eqv γ hγ) (PrimeDigitModel.succHG D hγ hLamBound_3) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem matrixConditionMatrix_2 {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : IsPolarToInvariants (truncEntropySum W n E) ∧ IsFixedByStabilizer E (truncEntropySum W n E) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hE (indepInProof (Z' := fun _ : MixedSampleSpace => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (matrixSpanRange (D := D) hE hB).2.1

theorem spanUnivIdentity_3 {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : IsFixedByStabilizer (fun ω β => E (i β) ω) x)
    (hy : IsFixedByStabilizer (fun ω β => E (i β) ω) y) :
    asymptoticDist (spanUniv_4 W n E) x y = asymptoticDist (spanUniv_4 W n (E ∘ i)) x y := by
  classical
  have hu := (iffCardSubmoduleIndep.1 hE).1
  obtain ⟨𝒦, spanInProof_19, hm, hN⟩ := matrixConditionMembership (W := W) (iffCardSubmoduleIndep.1 hE).2 fun α => matrixConditionMatrix_2 (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := boxSum s fun α => truncEntropySum W n (E α)
  have hV : V ∈ 𝒦 := spanInProof_19.spanMembership fun α _ => hm α
  have powerSeriesCoeff_13 : spanUniv_4 W n (E ∘ i) ∈ 𝒦 := spanInProof_19.spanMembership fun β _ => hm (i β)
  have hsplit : spanUniv_4 W n E = V ⊞₂ spanUniv_4 W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [spanUniv_4, spanUniv_4, hu, spanInProof_19.spanIdentity_29 (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, spanInProof_19.spanIdentity_7 i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, iInfCongrConeEq (Y := Y) (indepGt_3 hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (submoduleMatrixIsClosed _).1.spanInProof fun α hα =>
      IsFixedByStabilizer.mono (matrixConditionMatrix_2 (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (submoduleMatrixIsClosed _).1.spanInProof fun β _ => IsFixedByStabilizer.mono (matrixConditionMatrix_2 (hu (i β))).2 fun _ _ e => congrFun e β

theorem spanUnivGtSpan {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, IsBoundedWeight p (γ α i)) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E))
      (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (submoduleZMod_33 (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have hLamBound_3 : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → MixedSampleSpace → ZMod (p ^ (n + 1)), PolynomialIdentityCondition_2 E L →
      ((boxSum Finset.univ fun α => boxSum (Finset.range (n + 1)) fun i =>
          D.weightedFiltration (γ α i) (digitAt p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • boxSum (Finset.range (n + 1)) fun i => entropyFiltration W (zModQ i E))) =
      boxSum Finset.univ fun α => boxSum (Finset.range (n + 1)) fun i =>
        D.weightedFiltration (γ α i) (digitAt p i ∘ L α) ⊞₂ ϱ • entropyFiltration W (zModQ i E) := fun L hL => by
    obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D (PolynomialIdentityCondition_2.valuationIdentity_2 hL hE)
    exact spanIdentity_130 spanInProof_19.flat _ (F := fun i => entropyFiltration W (zModQ i E))
      (fun α i hi => spanInProof_19.indicatorIdentity (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.flatEq (Finset.mem_range.1 hi).le]; exact spanInProof_19.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := zModGt (PolynomialIdentityCondition_2.valuationIdentity_2 (submoduleZModGt_4 E hg) hE)
  refine leAntisymmTransEq_2 (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [spanUnivEqSpan hE]
  refine (mk _ (mapSumMapMulGt E hg)).trans ((spanIdentity fun α _ => spanIdentity fun i hi => ?_).trans
    (mk _ (submoduleZModGt_4 E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : IsUniformLocal (submoduleZMod_14 i (g α) E) := by
    rw [← zModEqSubmoduleZMod (g α) E hi']; exact (iffCardSubmoduleIndep.1 hu').1 (α, ⟨i, hi'⟩)
  rw [zModEqSubmoduleZMod (g α) E hi']
  exact indicatorIdentityIdentity_12 hE (g α) hi' (hγ α i) (hLamBound_3 α i hi) hu

theorem spanUnivGtAdd {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, IsBoundedWeight p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, IsFixedByStabilizer (natDegreeNeEval (g α) E) (x α))
    (h : ∀ α, IsAsymptotic (truncEntropySum W (n + 1) (natDegreeNeEval (g α) E)) (x α) (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E)))
    (hp : 3 ≤ p) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ x)
      (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (submoduleZMod_33 (g α) E)) := by
  have hL : IsUniformLocal fun ω α => natDegreeNeEval (g α) E ω := PolynomialIdentityCondition_2.valuationIdentity_2 (mapSumMapMulGt E hg) hE
  have hPosIdentity_3 := (iffCardSubmoduleIndep.1 hL).1
  have hcongInProof_3 := fun α => IsAsymptotic.zMod_3 (hPosIdentity_3 α) hp (hγ α) (h α)
  have hself := fun α => IsAsymptotic.zMod_3 (D := D) (hPosIdentity_3 α) hp (hγ α) (leAntisymmTransEq_2 (t := 0) rfl)
  have hy : ∀ α, IsPolarToInvariants (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E)) ∧
      IsFixedByStabilizer (natDegreeNeEval (g α) E) (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E)) := fun α => by
    obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D (E := fun (_ : Unit) => natDegreeNeEval (g α) E)
      (ExportDependsOnTheory.submoduleIndep (hPosIdentity_3 α) (Equiv.funUnique Unit _).symm)
    have hm := SubmoduleZModFlatFlatData.spanRange_2 spanInProof_19 (hγ α) ()
    exact ⟨spanInProof_19.topInProof_2 _ hm, IsFixedByStabilizer.mono (spanInProof_19.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := spanUniv_16 (Z := fun α => natDegreeNeEval (g α) E) (x := x)
    (y := fun α => digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E))
    (V := fun α => truncEntropySum W (n + 1) (natDegreeNeEval (g α) E)) (iffCardSubmoduleIndep.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', boxEqTop] using (hcongInProof_3 α).1 0, hx α⟩) hy
    (fun α => matrixConditionMatrix_2 (hPosIdentity_3 α)) (fun α => by simpa only [one_smul] using (hcongInProof_3 α).1 1)
    (fun α => by simpa only [one_smul] using (hself α).1 1) h
  rw [show (boxSum Finset.univ fun α => truncEntropySum W (n + 1) (natDegreeNeEval (g α) E)) = spanUniv_4 W (n + 1) E from
    PolynomialIdentityCondition_2.subgroupInProof_22 (mapSumMapMulGt E hg) hE] at hA
  exact hA.trans (spanUnivGtSpan hE hg hγ)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
