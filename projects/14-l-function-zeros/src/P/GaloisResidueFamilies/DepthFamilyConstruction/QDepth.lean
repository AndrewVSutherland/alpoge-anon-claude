module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.PowLeMatrix
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.GaloisResidueFamilies.DepthFamilyConstruction.DepthGtSubmodule
public import P.GaloisResidueFamilies.DepthFamilyConstruction.UnfoldQuantitative
public import P.GaloisResidueFamilies.DepthFamilyConstruction.SubmoduleZMod
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
import P.ResidueConePoints.CoordinateUpdates.RealUpdateOfNe
import P.ResidueConePoints.CoordinateUpdates.UpdateHconv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SmulOneHqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

def zMod_259 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def submoduleZMod_109 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m :=
  fun j o => zMod_259 σ (fun j' => E j' o) j

theorem zModEqE_3 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    zMod_259 (-σ) (zMod_259 σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [zMod_259, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [zMod_259, Sum.elim_inr]

def zMod_209 {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := zMod_259 σ
  invFun := zMod_259 (-σ)
  left_inv := zModEqE_3 σ
  right_inv e := by simpa using zModEqE_3 (-σ) e

def topBound_3 {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance instNeZeroTopBound {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (topBound_3 q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def liftInProof_4 {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, MixedSampleSpace → expIdentity D (q i)) (Y : ∀ i, MixedSampleSpace → expIdentity D (q' i)) :
    ∀ j, MixedSampleSpace → expIdentity D (topBound_3 q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem spanIdentity_153 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, MeasurableCondition n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (boxSum Finset.univ fun j => w.derivationInProof.coneImpl P n (A j) (submoduleZMod_109 σ E j)) =
      boxSum Finset.univ fun j => w.derivationInProof.coneImpl P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [PairMemDomUpperData.coneImpl, dif_neg h7]
  change w.derivationInProof.lNeCard P n A (submoduleZMod_109 σ E) = w.derivationInProof.lNeCard P n A E
  rw [PairMemDomUpperData.coreIdentity_2 _ P h7, PairMemDomUpperData.coreIdentity_2 _ P h7]
  congr 1
  have hNeInProof : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = submoduleZMod_3 (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, submoduleZMod_3, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, submoduleZMod_3, Function.update_apply, h', h]
    · simp [H, submoduleZMod_3, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (IsUniformLocal fun o j => H T j o) ∧
      Cone.lNeCard (w.derivationInProof.sys P h7) n A (fun o j => H T j o) = Cone.lNeCard (w.derivationInProof.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory.updateGt ih.1 (hNeInProof p) (σ p.1), ?_⟩
      rw [← ih.2]
      have hcondImpl : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have hsh := Cone.updateIdentity (w.derivationInProof.sys P h7) hA (hNeInProof p) (0 : Fin 2) hcondImpl 1 (σ p.1) ih.1
      rw [← hsh]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [submoduleZMod_3]
      · simp [submoduleZMod_3, Function.update_apply, hj]
  have hallImpl : submoduleZMod_109 σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, submoduleZMod_109, zMod_259]
  rw [hallImpl]
  exact (key Finset.univ).2

theorem submoduleZModGtElim (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → MixedSampleSpace → 𝓞 L} (hE : w.ScCondition P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, eventProbability (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.ScCondition P n (δ + 2 * ε) (submoduleZMod_109 (fun i => w.fractionRingAlgebraMap P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.ScCondition at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : IsUniformLocal (fun o j => E j o) := by convert hU
    convert ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep      hU' (zMod_209 fun i => w.fractionRingAlgebraMap P n (s i)) <;> rfl
  · rcases α with i | i
    · have tendstoAtTop_25 : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | submoduleZMod_109 (fun i => w.fractionRingAlgebraMap P n (s i)) E (Sum.inl i, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, eVImpl⟩ := hn
        simp only [submoduleZMod_109, zMod_259, Sum.elim_inl]
        rw [e0, e1, eVImpl, smul_add, smul_mul', tendstoAtTop_25, map_add, w.mulIdentity_25 hP]
      calc eventProbability (fun o => submoduleZMod_109 (fun i => w.fractionRingAlgebraMap P n (s i)) E (Sum.inl i, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V' i o))
          ≤ productUniformMeasure.real (({o | E (Sum.inl i, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have hsh : ∀ o, submoduleZMod_109 (fun i => w.fractionRingAlgebraMap P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [submoduleZMod_109, zMod_259, Sum.elim_inr]
      simp only [hsh]
      linarith

theorem liftGt_5 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, MixedSampleSpace → expIdentity D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity D (q' i)}
    (h : IsUniformLocal (pairVariables (fun o i => X i o) (fun o i => Y i o))) : IsUniformLocal fun o j => liftInProof_4 X Y j o := by
  have h' := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep h
    (Equiv.sumPiEquivProdPi fun j => expIdentity D (topBound_3 q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem liftInProof_24 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, MixedSampleSpace → expIdentity D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity D (q' i)}
    (h : IsUniformLocal fun o j => liftInProof_4 X Y j o) (j : ν ⊕ ν) : IsUniformLocal (liftInProof_4 X Y j) :=
  ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E := liftInProof_4 X Y j) (E' := fun o (k : {k // k ≠ j}) => liftInProof_4 X Y k o)
    (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep h (Equiv.piSplitAt j _))

theorem depthGtElim {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → MeasurableBddAboveCarrier L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, lamInProof w sc c B m (a i)) (ha' : ∀ i, lamInProof w sc c B m (a' i)) (hq : ∀ i, IntegralIdentityLogCondition w sc m (q i))
    (hq' : ∀ i, IntegralIdentityLogCondition w sc m (q' i)) {X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity w.D (q' i)}
    (hXY : IsUniformLocal (pairVariables (fun o i => X i o) (fun o i => Y i o))) :
    w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.submoduleInProof_5 1 (X i)) fun i => w.submoduleInProof_5 1 (Y i))
      ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂ boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a' i) (q' i) (Y i)) := by
  classical
  have hU := liftGt_5 hXY
  have hPullEqCover : ∀ j, IsUniformLocal (liftInProof_4 X Y j) := liftInProof_24 hU
  have haS : ∀ j, lamInProof w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have hqS : ∀ j, IntegralIdentityLogCondition w sc m (topBound_3 q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.submoduleZMod_16 (ν := ν ⊕ ν) m (Sum.elim a a') (topBound_3 q q') (liftInProof_4 X Y) (fun _ => 1) hT haS hqS hPullEqCover
    (fun _ => le_rfl)
  have hMulBound_31 : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have hvar : (fun j => w.submoduleInProof_5 1 (liftInProof_4 X Y j)) = Sum.elim (fun i => w.submoduleInProof_5 1 (X i)) fun i => w.submoduleInProof_5 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have prodMulDistribHprod : (boxSum Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.fractionRingAlgebraMap (Sum.elim a a' j) (topBound_3 q q' j) (liftInProof_4 X Y j)) =
      (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂ boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_75 hU _ (fun j => R.topInProof_2 _ (haS j) (hqS j) (hPullEqCover j))
      (fun j => R.fix _ (haS j) (hqS j) (hPullEqCover j))
  rw [hMulBound_31, hvar, prodMulDistribHprod] at h
  exact h

theorem distLePow_24 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → MeasurableBddAboveCarrier L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, lamInProof w sc c B m (a i)) (ha' : ∀ i, lamInProof w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, IntegralIdentityLogCondition w sc m (q i)) (hq' : ∀ i, IntegralIdentityLogCondition w sc m (q' i))
    (hq'' : ∀ i, IntegralIdentityLogCondition w sc m (q'' i)) {X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity w.D (q' i)}
    {X' : ∀ i, MixedSampleSpace → expIdentity w.D (q'' i)} (hXY : IsUniformLocal (pairVariables (fun o i => X i o) (fun o i => Y i o)))
    (hGt_35 : IsUniformLocal (pairVariables (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, eventProbability (fun o => w.submoduleInProof_5 1 (X' i) o ≠ w.submoduleInProof_5 1 (X i) o + s i * w.submoduleInProof_5 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q'' i) (X' i)) ⊞₂ boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a' i) (q' i) (Y i))
      ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂ boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with realInProof_32 | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, boxSum Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold boxSum
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.valuePos) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, hAddLeFoldl, -, -⟩ := ha i₀
  have hDepthIdentity_3 : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn
  have hx := depthGtElim R hν ha ha' hq'' hq' hGt_35
  have hx' := depthGtElim R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hLoBound_3, -⟩, -, consValFinOne, hAlgebraMapLeT⟩ := hAddLeFoldl
  have hinImpl : w.subalgebraInProof sc.ω := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 w consValFinOne
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have algebraMapInProof_150 : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := hd1Impl.trans algebraMapInProof_150
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hcLT : w.algebraMapInProof ≤ sc.T := (le_self_pow₀ hOneLeC_2 (by norm_num : (10 : ℕ) ≠ 0)).trans hAlgebraMapLeT
  have h32 : 32 * w.algebraMapInProof ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 2 with h2 | h2
    · linarith
    · have h9Impl : (2 : ℝ) ^ 9 ≤ w.algebraMapInProof ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have h10Impl : w.algebraMapInProof ^ 10 = w.algebraMapInProof * w.algebraMapInProof ^ 9 := by ring
      nlinarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ coefficientNormInProof hc0).trans hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hBaseIdentity_4 hc0).trans hLoBound_3
  have hOneLeLo : 1 ≤ sc.lo := hBaseIdentity_4.trans hlo
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hAlgebraMapIdentity_9 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule filterInProof_54.le
    rwa [inv_mul_cancel₀ filterInProof_54.ne'] at this
  have hCardEqBy_45 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.algebraMapInProof) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have e3Impl : w.algebraMapInProof ≤ sc.τ * g.β * w.algebraMapInProof := le_mul_of_one_le_left (by linarith) hAlgebraMapIdentity_9
    linarith
  have hLoc : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hH0 : H (fun _ : MixedSampleSpace => ()) ≤ (UltrafilterTendstoAtTopRepData.depth sc m).T ^ 2 := by
    have : H (fun _ : MixedSampleSpace => ()) = 0 := by simp [H, eventProbability]
    rw [this]
    positivity
  have key := distLePow_12 (sd := UltrafilterTendstoAtTopRepData.depth sc m) hcLT hinImpl hx hx' hLoc hLoc hH0 hH0
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at key
    calc _ ≤ 0 + (UltrafilterTendstoAtTopRepData.depth sc m).e * (UltrafilterTendstoAtTopRepData.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hY0Impl : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans hPY
  have hSubringGtMvPolynomial : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY m
  have hPowEqLeTrans_37 : 0 ≤ sc.Y ^ m := pow_nonneg hY0Impl m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with hQEqAdd
  have hMaxIdentity_11 : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have hleInProof : ∀ j, Q ≤ topBound_3 q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have hPowEqLeMulOfOneLeRight_7 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := hSubringGtMvPolynomial.trans (le_mul_of_one_le_right hPowEqLeTrans_37 hOneLeLo)
  have hPQ : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ Q := by
    rw [hDepthIdentity_3]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact hPowEqLeMulOfOneLeRight_7.trans hMaxIdentity_11
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have hQPos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ hQPos, hDepthIdentity_3]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right hCardEqBy_45 hPowEqLeTrans_37
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left hMaxIdentity_11 (by positivity)
  obtain ⟨E', hEImpl⟩ := w.zModGt_4 hSp (UltrafilterTendstoAtTopRepData.depth sc m).n (ν := ν ⊕ ν) (q := topBound_3 q q') Q hPQ hleInProof
    (liftInProof_4 X Y) (liftGt_5 hXY)
  have hvar : (fun j => w.submoduleInProof_5 1 (liftInProof_4 X Y j)) = Sum.elim (fun i => w.submoduleInProof_5 1 (X i)) fun i => w.submoduleInProof_5 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [hvar] at hEImpl
  have hE := submoduleZModGtElim w hSp hEImpl s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [hDepthIdentity_3]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨submoduleZMod_109 (fun i => w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨hEImpl.1, fun α τ => (hEImpl.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := spanIdentity_153 w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert hEImpl.1) (fun i => w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SmulOneHqTheory
