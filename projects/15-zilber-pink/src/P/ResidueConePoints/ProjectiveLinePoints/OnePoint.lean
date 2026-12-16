module

public import P.ResidueConePoints.ProjectiveLinePoints.Matrix
public import P.ResidueConePoints.ProjectiveLinePoints.InrZMOD
public import P.ResidueConePoints.CoordinateUpdates.InrOnePoint2
public import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
namespace WiExistsFinSuccTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem valueEqZero_38 {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (PrimeFieldClosure p)) :
    frobeniusLimit p (N.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p)) (fun _ => (0 : M.F)) s = 0 := by
  have h1 := powIdentity_16 (M := M) (p := p) (z := fun _ => (0 : M.F)) (s := s) N 1
  have h2 := sqEqSqValueNonnegEq (M := M) p (N.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p)) (fun _ => (0 : M.F)) (pNeNatDegree p 1 s) s
  simp only [RadialMetricAction.valueEqZero_10] at h1
  rw [h1, valuationIdentity_3] at h2
  have hp : (1 : ℝ) < ((p : ℝ≥0) ^ 1 : ℝ≥0) := by
    have := (Fact.out : p.Prime).one_lt
    simp only [pow_one, NNReal.coe_natCast]
    exact_mod_cast this
  have h0 : radius (frobeniusLimit p (N.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p)) (fun _ => (0 : M.F)) s) = 0 := by
    have hn := valueNonneg (frobeniusLimit p (N.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p)) (fun _ => (0 : M.F)) s)
    nlinarith
  exact dist_eq_zero.mp h0

theorem sumBound_15 {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : radius (fibZMod p N z s) ≤ ∑ v ∈ N, radius (z v) := by
  unfold fibZMod
  have hl := distBound_8 (M := M) p (N.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p)) (fun v => z (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p) v))
    (fun _ => 0) (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p s)
  rw [valueEqZero_38] at hl
  refine hl.trans (le_of_eq ?_)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding p).injective v]
  rfl

theorem powBoundInProof_107 {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (hIntegrableGtMul_2 : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  rcases le_or_gt δ A' with h | h
  · nlinarith
  · nlinarith

theorem powBoundInProof_34 {B B' δ M : ℝ} (hB : 0 ≤ B) (htargetInProof : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

def onePoint_8 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (AlgebraicClosureZMod P) :=
  fun v => ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

def onePoint_16 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) → OnePoint (AlgebraicClosureZMod P) :=
  fun v => Fin.lastCases OnePoint.infty (onePoint_8 P c) v

theorem coreIdentity_6 (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    radius (fibZMod (P : ℕ) C Z r) = radius (frobeniusLimit (P : ℕ) (C.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)))
      (fun s => (w.core P).evalEqZero_2 (Z (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))) (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) r)) := by
  rw [← ((w.core P).isometryDistEqEq_2 (fibZMod (P : ℕ) C Z r) 0).2]
  unfold fibZMod Core.evalEqZero_2
  rw [appRangeCondition]

theorem zModOnePoint (P : Nat.Primes) [Fact (P : ℕ).Prime] (u : ℤ) :
    ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P) ((u : ZMod P) : OnePoint (ZMod P)) = ((u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
  simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding]

open Classical in
theorem inrBound_3 (P : Nat.Primes) (errInProof_14 : P ∈ ω.S) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, MeasurableCondition n (b α))
    (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (he₁ : e₁ ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hτ : 0 ≤ τ) (hLe_10 : τ ≤ matrixInProof_981) (hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * matrixInProof_981 ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (hlab : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T) (hEqInProof_39 : V none = lieLeNorm X)
    (locInl : ∀ a, IsDeterminedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsDeterminedBy (V (some (.inr b'))) T₁)
    (y : w.A.M.F) (hy : dist (w.A.reduceFiltration P y) (hi.toNNReal • entropyFiltration (w.A.res P) T₁) ≤ 3)
    (supportMonomialData_12 : BinaryForms.Data w.A.M (k + 1)) (h2 : ∀ v : Fin k, supportMonomialData_12.z v.castSucc = D.z v) (h5 : supportMonomialData_12.z (Fin.last k) = y)
    (hlowImpl : ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_16 P c v) = w.A.reduceFiltration P (supportMonomialData_12.z v)) →
      radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) z OnePoint.infty) ^ 2 ≤ radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2 + 1)
    (hupImpl : ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P c v) = w.A.reduceFiltration P (D.z v)) →
      radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ≤ radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) z OnePoint.infty) ^ 2) :
    2 * k * (hi * rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) +
        rangeIoi_7 n (b none) (b (some (.inr j)))) - matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P errInProof_14
  obtain ⟨E, hE⟩ := submoduleZMod_7
  have hIndepGt_3 : SubmoduleCondition_2 matrixInProof_981 E V := ⟨hE.1, fun α => (hE.2 α).trans hLe_10⟩
  set S := w.sys P h7 with hS
  set x := coneSubmoduleZMod S n b E none (some (.inr j)) with hx
  set argInProof_2 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hNdImpl
  have hinjImpl : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : argInProof_2.card = k := by
    rw [hNdImpl, Finset.card_image_of_injective _ hinjImpl]; simp
  have hOnePointNotMemN : (OnePoint.infty : OnePoint (ZMod P)) ∉ argInProof_2 := by simp [hNdImpl]
  have hk' : 3 ≤ argInProof_2.card := hNcard ▸ hk
  have hSupport : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (realInProof_4 P errInProof_14)⟩
  have hInr : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / argInProof_2.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact hMatrixBound
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have wbImpl := inrZMOD S j b argInProof_2 w.fueterPolyaConjectureStatement coefficientNormInProof hn hcard hb hMatrixBound_2 hSupport hint hOnePointNotMemN hk' hInr (by linarith) hlh hhi
    E hE.1
  have wi := inrOnePoint S j b argInProof_2 w.fueterPolyaConjectureStatement coefficientNormInProof hn hcard hb hMatrixBound_2 hSupport hint hOnePointNotMemN hk' hInr (by linarith) hlh hhi
    (le_trans hτ hLe_10) hCardBound_5 X T₀ T₁ hNormLeT hN cardInProof_129 cardInProof_131 V hEqInProof_39 (fun a => ⟨hV _, locInl a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E hIndepGt_3
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    wbImpl.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have hCoreEqDerivation : ∀ v, (w.core P).evalEqZero_2 (x (c v)) =
      w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.coreIdentity P h7]; rfl
  have hx0 : ∀ s, radius (x s) ≤ matrixInProof_20 * T := by
    intro s
    have h1 := wbImpl.2.1 s
    have h2 := wbImpl.2.1 0
    have hValueNonneg_37 : x 0 = Cone.lNeCard S n b fun o α => E α o := by
      simp [hx, coneSubmoduleZMod, submoduleZMod_3]
    have h3 : radius (x 0) ≤ matrixInProof_20.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [hValueNonneg_37]
      refine Cone.sqrtBound_2 S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (hMatrixBound_2 α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : radius (x s) = radius (x 0) := by
      have := valueNonneg (x s); have := valueNonneg (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have hOnePointIdentity_2 : ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding]
  have hOnePointEqZMod : ∀ v, onePoint_8 P c v = ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (zModOnePoint P (c v)).symm
  have hInjectiveIdentity_7 : Function.Injective (onePoint_8 P c) := fun a a' h => by
    rw [hOnePointEqZMod, hOnePointEqZMod] at h
    exact hinjImpl ((ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective h)
  have hInvFunIdentity : ∀ v, Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P)) (onePoint_8 P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [hOnePointEqZMod]; exact Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective _
  have hInvFunEqOnePoint : Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P)) OnePoint.infty = OnePoint.infty := by
    rw [← hOnePointIdentity_2]; exact Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective _
  have hUnivIdentity_7 : argInProof_2.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) = Finset.univ.image (onePoint_8 P c) := by
    rw [hNdImpl, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hOnePointEqZMod v).symm
  have hInsertEqUniv : (insert OnePoint.infty argInProof_2).map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) = Finset.univ.image (onePoint_16 P c) := by
    rw [Finset.map_insert, hUnivIdentity_7]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', onePoint_16,
      Fin.lastCases_castSucc, Fin.lastCases_last, hOnePointIdentity_2]
    tauto
  set z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := Function.extend (onePoint_8 P c) (fun v => w.A.reduceFiltration P (D.z v)) 0
    with ratFunc_83
  have hz : ∀ v, z (onePoint_8 P c v) = w.A.reduceFiltration P (D.z v) := fun v => hInjectiveIdentity_7.extend_apply _ _ v
  set zeroMembership_2 := Function.update z OnePoint.infty (w.A.reduceFiltration P y) with zeroMembershipUpdate
  have hOnePointDistinct_4 : ∀ v, onePoint_8 P c v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, zeroMembership_2 (onePoint_16 P c v) = w.A.reduceFiltration P (supportMonomialData_12.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [zeroMembershipUpdate, onePoint_16, h5]
    | cast u => simp [zeroMembershipUpdate, onePoint_16, Function.update_of_ne (hOnePointDistinct_4 u), hz, h2]
  set F₁ := hi.toNNReal • entropyFiltration (w.core P).W' T₁ with intermediateFieldAdjoin_61
  set submoduleInProof_37 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).evalEqZero_2 (onePoint_5 x (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s)) with hfw
  set onePointRes_2 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).evalEqZero_2 (Function.update (onePoint_5 x) OnePoint.infty F₁ (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))
    with wiInProof
  have hSubmoduleEqInr : ∀ v, submoduleInProof_37 (onePoint_8 P c v) = w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, hInvFunIdentity]
    rw [← hCoreEqDerivation, ← hcong]
    rfl
  have hCastSuccEqSubmodule : ∀ v, onePointRes_2 (onePoint_16 P c v.castSucc) = submoduleInProof_37 (onePoint_8 P c v) := by
    intro v
    simp only [wiInProof, hfw, onePoint_16, Fin.lastCases_castSucc, hInvFunIdentity]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have hLocIdentity_36 : Loc T₁ := hNormLeT.1.comp (fun t => t.2.2)
  have hInjectiveEqBy_5 : Function.Injective (onePoint_16 P c) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [onePoint_16] at h; exact absurd h.symm (hOnePointDistinct_4 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [onePoint_16] at h; exact absurd h (hOnePointDistinct_4 u)
      | cast u' => simp only [onePoint_16, Fin.lastCases_castSucc] at h; rw [hInjectiveIdentity_7 h]
  have hdB : dist (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) z OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) submoduleInProof_37 OnePoint.infty) ≤ k * e₁ := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjectiveIdentity_7 h]
    calc ∑ v, dist (z (onePoint_8 P c v)) (submoduleInProof_37 (onePoint_8 P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, hSubmoduleEqInr]; exact hlab v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).evalEqZero_2 F₁ = hi.toNNReal • entropyFiltration (w.A.res P) T₁ := by
    rw [intermediateFieldAdjoin_61, Core.isometryDistEqEq, Core.rangeStepEq _ hLocIdentity_36]
  have hdA : dist (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) zeroMembership_2 OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) onePointRes_2 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjectiveEqBy_5 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (zeroMembership_2 (onePoint_16 P c v.castSucc)) (onePointRes_2 (onePoint_16 P c v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, hCastSuccEqSubmodule, h2, hSubmoduleEqInr]; exact hlab v E hE
        _ = k * e₁ := by simp
    · rw [hzI, h5]
      simp only [wiInProof, onePoint_16, Fin.lastCases_last, hInvFunEqOnePoint, Function.update_self]
      rw [hF₁]; exact hy
  have hOnePointEqBy : ∀ u, radius (onePoint_5 x u) ≤ matrixInProof_20 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [onePoint_5, OnePoint.elim_infty]; rw [radius, dist_self]; positivity
    | coe a => exact hx0 _
  have hHT : ArithmeticProofFramework.ResidueGeometry.H T₁ ≤ T := by
    refine (logBound_3 hLocIdentity_36).trans ?_
    rcases eq_or_ne (Fintype.card carrierInProof_14 : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) cardInProof_131).trans (by rw [Real.log_exp])
  have hMulEqBy_3 : radius F₁ ≤ hi * √T := by
    rw [intermediateFieldAdjoin_61, valuationIdentity_3, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc radius (entropyFiltration (w.core P).W' T₁) = √(radius (entropyFiltration (w.core P).W' T₁) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
      _ = √(ArithmeticProofFramework.ResidueGeometry.H T₁) := by rw [radius_sq_entropyFiltration_eq_entropy hLocIdentity_36]
      _ ≤ √T := Real.sqrt_le_sqrt hHT
  have hLeTransIdentity_30 : radius (fibZMod (P : ℕ) argInProof_2 (onePoint_5 x) OnePoint.infty) ≤ k * (matrixInProof_20 * T) := by
    refine (sumBound_15 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hOnePointEqBy u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hInsertOnePoint_2 : radius (fibZMod (P : ℕ) (insert OnePoint.infty argInProof_2) (Function.update (onePoint_5 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (matrixInProof_20 * T) + hi * √T := by
    refine (sumBound_15 _ _ _).trans ?_
    rw [Finset.sum_insert hOnePointNotMemN, Function.update_self, add_comm]
    refine add_le_add ?_ hMulEqBy_3
    refine (Finset.sum_le_card_nsmul argInProof_2 _ (matrixInProof_20 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hOnePointNotMemN hu)]; exact hOnePointEqBy u
    · rw [hNcard, nsmul_eq_mul]
  have hMatrixIdentity_7 : radius (fibZMod (P : ℕ) argInProof_2 (onePoint_5 x) OnePoint.infty) =
      radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) submoduleInProof_37 OnePoint.infty) := by
    rw [coreIdentity_6, hUnivIdentity_7, hOnePointIdentity_2]
  have hInsertOnePoint : radius (fibZMod (P : ℕ) (insert OnePoint.infty argInProof_2) (Function.update (onePoint_5 x) OnePoint.infty F₁)
      OnePoint.infty) = radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) onePointRes_2 OnePoint.infty) := by
    rw [coreIdentity_6, hInsertEqUniv, hOnePointIdentity_2]
  have hENNRealGt := (rangeIoiIdentity w.fueterPolyaConjectureStatement (σ := σ₁) (fun b' => b (some (.inr b'))) (fun _ => hb _)
    (fun _ => hSupport _)).2
  have hInrIdentity_31 := rangeEqRangeIoi w.fueterPolyaConjectureStatement (b none) (b (some (.inr j))) (hb _) (hb _) (hSupport _) (hSupport _)
  have wi' := wi OnePoint.infty
  rw [hENNRealGt, hInrIdentity_31, hNcard, hMatrixIdentity_7, hInsertOnePoint] at wi'
  rw [hMatrixIdentity_7] at hLeTransIdentity_30
  rw [hInsertOnePoint] at hInsertOnePoint_2
  have hOnePointIdentity := hlowImpl zeroMembership_2 hzI
  have hUnivIdentity_6 := hupImpl z hz
  set A := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) zeroMembership_2 OnePoint.infty) with hA
  set A' := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) onePointRes_2 OnePoint.infty) with hA'
  set B₀ := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) z OnePoint.infty) with hB₀
  set B' := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) submoduleInProof_37 OnePoint.infty) with hB'
  have hIntegrableGtMul_2 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) onePointRes_2 OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_16 P c)) zeroMembership_2 OnePoint.infty) 0
    rw [dist_comm] at hdA
    simp only [hA, hA', radius] at this ⊢
    linarith
  have htargetInProof : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) z OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P c)) submoduleInProof_37 OnePoint.infty) 0
    simp only [hB₀, hB', radius] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ matrixInProof_20 * T := by positivity
  have hsTImpl : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have hCoeffEqMulPos : (k : ℝ) * (matrixInProof_20 * T) + hi * √T ≤ 2 * k * (matrixInProof_20 * T) := by
    have : hi * √T ≤ matrixInProof_20 * T := mul_le_mul hhi hsTImpl (Real.sqrt_nonneg _) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hValueNonnegIdentity_3 := powBoundInProof_107 (valueNonneg _) (valueNonneg _) (by positivity) hIntegrableGtMul_2 hInsertOnePoint_2
  have hValueNonnegIdentity_2 := powBoundInProof_34 (valueNonneg _) htargetInProof hLeTransIdentity_30 (by positivity)
  have h1 : 2 * ((k : ℝ) * (matrixInProof_20 * T) + hi * √T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
    have := mul_le_mul hCoeffEqMulPos hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
    have hMulLeT_2 : matrixInProof_20 ≤ matrixInProof_20 * T := by nlinarith only [hT, hMatrixBound_4]
    have : e₁ * e₁ ≤ (e₁ + 3) * (matrixInProof_20 * T) := mul_le_mul (by linarith) (he₁.trans hMulLeT_2) he₀ (by linarith)
    have hk2Impl : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hk2Impl]
  have h3 : 2 * ((k : ℝ) * (matrixInProof_20 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (matrixInProof_20 * T) ≤ k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (matrixInProof_20 * T))
      linarith only [this]
    linarith only [this]
  have hMatrixIdentity_16 : 0 ≤ 10 * matrixInProof_20 ^ 2 * T := by positivity
  have hMulLeMulOfNonnegLeftIdentity : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by positivity
  unfold matrixCard_2
  linarith only [hOnePointIdentity, hUnivIdentity_6, hValueNonnegIdentity_3, hValueNonnegIdentity_2, wi', h1, h2', h3, hMatrixIdentity_16, hMulLeMulOfNonnegLeftIdentity]


end WiExistsFinSuccTheory
end ZeroFreeHalfPlane
