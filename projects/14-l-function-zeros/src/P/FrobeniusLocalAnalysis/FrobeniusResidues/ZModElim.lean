module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SpanIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.RightInvLeftInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def submoduleExpIdentity_21 {D : Type} {n n' : ℕ} (h : n = n') (X : MixedSampleSpace → expIdentity D n) : MixedSampleSpace → expIdentity D n' :=
  fun ω => cast (congrArg (expIdentity D) h) (X ω)

theorem artinLSeriesLocalResolutionDataEq_2 (E : LocalResolutionData L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : MeasurableBddAboveCarrier L)
    (X : MixedSampleSpace → expIdentity E.w.D n) : E.ℛ.fractionRingAlgebraMap a n X = E.ℛ.fractionRingAlgebraMap a n' (submoduleExpIdentity_21 h X) := by
  subst h
  rfl

theorem artinLSeriesLocalResolutionDataEq_3 (E : LocalResolutionData L) {n n' : ℕ} (h : n = n') (X : MixedSampleSpace → expIdentity E.w.D n) :
    E.S.repEqZero X = E.S.repEqZero (submoduleExpIdentity_21 h X) := by
  subst h
  rfl

theorem coeffIdentityIdentity_3 (E : LocalResolutionData L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : MixedSampleSpace → expIdentity E.w.D n)
    (Y : MixedSampleSpace → expIdentity E.w.D k) : E.coeffIdentity (submoduleExpIdentity_21 h X) (submoduleExpIdentity_21 h' Y) = submoduleExpIdentity_21 h (E.coeffIdentity X Y) := by
  subst h
  subst h'
  rfl

theorem submoduleEqCoeffIdentity (E : LocalResolutionData L) {q q' : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (Y : MixedSampleSpace → expIdentity E.w.D q') :
    E.w.submoduleSubfieldZMod 1 X (fun o => (1 : 𝓞 L) * E.w.submoduleInProof_5 1 Y o) = E.coeffIdentity X Y := by
  funext o j
  simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleSubfieldZMod, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, LocalResolutionData.coeffIdentity, expIdentity_3, expIdentity_2, ZeroFreeHalfPlane.Field.lieLeNorm, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def famZMod_8 {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (ArtinLSeriesLocalResolutionData x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def zModElim (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, expIdentity D (q i)) ≃ expIdentity D n₁ × expIdentity D n₂ × (ArtinLSeriesLocalResolutionData x y → expIdentity D n₂) where
  toFun c := (cast (congrArg (expIdentity D) hx) (c x), cast (congrArg (expIdentity D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (expIdentity D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (expIdentity D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (expIdentity D) (hz i h)).symm p.2.1
    else cast (congrArg (expIdentity D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem zModGt_3 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (hJImpl : E.LocalResolutionDataCondition X) :
    IsUniformLocal fun ω => (submoduleExpIdentity_21 hx (X x) ω, submoduleExpIdentity_21 (hz y hxy.symm) (X y) ω,
      fun z : ArtinLSeriesLocalResolutionData x y => submoduleExpIdentity_21 (hz z.1 z.2.1) (X z.1) ω) :=
  ExportDependsOnTheory.submoduleIndep hJImpl (zModElim E.w.D q hxy hx hz)

theorem coeffIdentityGt_5 (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : MixedSampleSpace → expIdentity E.w.D n) (Y : MixedSampleSpace → expIdentity E.w.D n') (T : ν → MixedSampleSpace → expIdentity E.w.D n')
    (h : IsUniformLocal fun ω => (X ω, Y ω, fun z => T z ω)) : IsUniformLocal fun ω => (E.coeffIdentity X Y ω, Y ω, fun z => T z ω) :=
  ExportDependsOnTheory.submoduleIndep h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem monotoneIdealInclusion (E : LocalResolutionData L) {f f' : LocalResolutionData.MvPolynomialSubringCondition L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.idealInclusion f τ k μ ≤ E.idealInclusion f' τ k μ := by
  unfold LocalResolutionData.idealInclusion
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem lamMatrixGt (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → MeasurableBddAboveCarrier L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (hJImpl : E.LocalResolutionDataCondition X)
    (hF : ∀ z, E.MatrixPosCardBitsData m (a z) (q z)) (hCoeffIdentityIdentity : X' x = E.coeffIdentity (X x) (X y)) (hNeInProof_17 : ∀ z, z ≠ x → X' z = X z) :
    E.spanUniv a q X' = E.ℛ.fractionRingAlgebraMap (a x) n₁ (E.coeffIdentity (submoduleExpIdentity_21 hx (X x)) (submoduleExpIdentity_21 (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.fractionRingAlgebraMap (a y) n₂ (submoduleExpIdentity_21 (hz y hxy.symm) (X y)) ⊞₂
      E.spanUniv (fun z : ArtinLSeriesLocalResolutionData x y => a z.1) (fun _ => n₂) (fun z => submoduleExpIdentity_21 (hz z.1 z.2.1) (X z.1)) := by
  let U := E.coeffIdentity (submoduleExpIdentity_21 hx (X x)) (submoduleExpIdentity_21 (hz y hxy.symm) (X y))
  let Y₀ := submoduleExpIdentity_21 (hz y hxy.symm) (X y)
  let T₀ : ArtinLSeriesLocalResolutionData x y → MixedSampleSpace → expIdentity E.w.D n₂ := fun z => submoduleExpIdentity_21 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (ArtinLSeriesLocalResolutionData x y)) → MeasurableBddAboveCarrier L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := NatCastZmodValPropTheory.powBoundInProof_281 (ι := ArtinLSeriesLocalResolutionData x y) n₁ n₂ n₂
  let XXImpl : ∀ o, MixedSampleSpace → expIdentity E.w.D (qq o) := NatCastZmodValPropTheory.submoduleExpIdentity_20 U Y₀ T₀
  have idealCondition : IsUniformLocal fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := coeffIdentityGt_5 E _ _ _ (zModGt_3 E hxy q X hx hz hJImpl)
  have hJX : E.LocalResolutionDataCondition XXImpl := NatCastZmodValPropTheory.submoduleIndepExpIdentityGt_2 _ _ _ idealCondition
  have elimSym_2 : ∀ o, E.MatrixPosCardBitsData m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.MatrixPosCardBitsData m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.MatrixPosCardBitsData m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.MatrixPosCardBitsData m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := iffCardSubmoduleIndep.1 hJX
  have hxo : ∀ o, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o)) ∧ IsFixedByStabilizer (XXImpl o) (E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o)) := by
    intro o
    have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B m (a' o) :=
      ⟨(elimSym_2 o).1, (elimSym_2 o).2.1, E.g, E.logBound, E.hMulLeB, (elimSym_2 o).2.2.2.1⟩
    exact ⟨E.ℛ.topInProof_2 (XXImpl o) hT (elimSym_2 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (XXImpl o) hT (elimSym_2 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toSubmoduleMaskElimMaskData.isDense
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hX'.2 hxo
  let e : Option (Option (ArtinLSeriesLocalResolutionData x y)) ≃ ι := famZMod_8 hxy
  have hptImpl : ∀ o, E.ℛ.fractionRingAlgebraMap (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.fractionRingAlgebraMap (a x) (q x) (X' x) = E.ℛ.fractionRingAlgebraMap (a x) n₁ (E.coeffIdentity (submoduleExpIdentity_21 hx (X x)) (submoduleExpIdentity_21 (hz y hxy.symm) (X y)))
      rw [hCoeffIdentityIdentity, coeffIdentityIdentity_3]
      exact artinLSeriesLocalResolutionDataEq_2 E hx (a x) _
    · show E.ℛ.fractionRingAlgebraMap (a y) (q y) (X' y) = E.ℛ.fractionRingAlgebraMap (a y) n₂ Y₀
      rw [hNeInProof_17 y hxy.symm]
      exact artinLSeriesLocalResolutionDataEq_2 E _ (a y) _
    · show E.ℛ.fractionRingAlgebraMap (a z.1) (q z.1) (X' z.1) = E.ℛ.fractionRingAlgebraMap (a z.1) n₂ (T₀ z)
      rw [hNeInProof_17 z.1 z.2.1]
      exact artinLSeriesLocalResolutionDataEq_2 E _ (a z.1) _
  calc E.spanUniv a q X' = boxSum Finset.univ (fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X' i)) := rfl
    _ = boxSum (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = boxSum Finset.univ (fun o => E.ℛ.fractionRingAlgebraMap (a (e o)) (q (e o)) (X' (e o))) :=
      IndepIsDenseTheory.spanIdentity_7 spanInProof_19 e.toEmbedding (fun o _ => by
        show E.ℛ.fractionRingAlgebraMap (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [hptImpl o]
        exact hmem o)
    _ = boxSum Finset.univ (fun o => E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o)) := by
      congr 1
      funext o
      exact hptImpl o
    _ = _ := NatCastZmodValPropTheory.spanIdentity_82 spanInProof_19 _ hmem

end ArtinLSeries.LocalResolutionData.RightInvLeftInvTheory

end
