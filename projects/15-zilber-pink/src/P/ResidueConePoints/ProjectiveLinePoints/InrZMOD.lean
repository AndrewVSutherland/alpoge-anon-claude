module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.DigitShiftInvariance.UpdateIdentity
import P.ResidueConePoints.CoordinateUpdates.ConeLeLog
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition
import P.PrimeDigitModels.GoodRuleTowers.GramEqDet

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms IntegralsIooSubsetIcoSelfTheory

section General

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}

private theorem onePointIdentity_18 {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    coneSubmoduleZMod S n b E i j s =
      Cone.lNeCard S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold coneSubmoduleZMod submoduleZMod_3
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem updateGt {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    IsUniformLocal fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory.updateGt_2 hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem updateEqSum_5 {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end General

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem inrZMOD (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) :
    let x := coneSubmoduleZMod S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radius (x s) ^ 2 = normFinrank_2 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * normFinrank_2 p n b - 2 * N.card * rangeInProof_6 p n (b none) (b (some (.inr j))) ≤
      radius (fibZMod p N (onePoint_5 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (fibZMod p N (onePoint_5 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * matrixInProof_20 * T := by
  intro x
  have hNeInProof : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.lNeCard S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => onePointIdentity_18 S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), IsUniformLocal fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := updateGt hE hNeInProof
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.updateIdentity S hb hNeInProof 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne hNeInProof.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have hk0Impl : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := hNeInProof.symm
  have hac : ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (hMatrixBound m μ h0).2
  have eNNRealOfReal_11 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v hvImpl h => hOnePointNotMemN (h ▸ hvImpl)
  have hZImpl : Indep (fun ω α => E α ω) (fun _ : MixedSampleSpace => ()) := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1
  have hy : ∀ v ∈ N, IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _
  have hL : ∀ r, fibZMod p N (onePoint_5 x) r = fibZMod p N (fun v => Cone.lNeCard S n b (fun ω => Function.update
      (fun α => E α ω) none (onePointZMod (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.memMapInvFunEq N r fun v hvImpl => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd hvImpl hOnePointNotMemN
    | coe w =>
      rw [ArithmeticProofFramework.RadialMetricAction.boxEqTop]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.toNNRealInProof_6 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have hPolynomialMembership : ∀ w : ZMod p, fibZMod p N (onePoint_5 x) w = (N.card : ℝ≥0) • Cone.lNeCard S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.updateEqCard S hW hb hNeInProof hac hk hd eNNRealOfReal_11 hE hZImpl hy w).trans ?_
    rw [ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.valueEqZero_38, ArithmeticProofFramework.RadialMetricAction.boxEqTop]
    simp only [Int.cast_natCast]
    rfl
  have hkInProof : (0 : ℝ) < N.card := by exact_mod_cast hk0Impl
  have differentiableOnEqExp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← ArithmeticProofFramework.RadialMetricAction.matrixEqPow, Cone.matrixEqSum S hb hb (hU _)]
    rfl
  · rw [ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.forallMemMapCardIdentityEq N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.updateEqCard_2 S hW hb hNeInProof hac hk hd eNNRealOfReal_11 hE hZImpl hy 0).symm
    rw [ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.valueEqZero_38]
    have h0 : radius (0 : W.M.F) = 0 := by simp [radius]
    have hs := updateEqSum_5 b hNeInProof (b none - t) (b (some (.inr j)) + t) (fun a => Cone.cardEqT p n a a)
    rw [h0, hs]
    have hg := coneBound (p := p) (n := n) hW hk0Impl hlo (hb none) (hb _) (fun m μ => hint m μ) hMatrixBound
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * rangeInProof_6 p n (b none) (b (some (.inr j)))) =
        2 * N.card * rangeInProof_6 p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold normFinrank_2
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have hvalImpl : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ hvalImpl, hPolynomialMembership, hxs, ArithmeticProofFramework.RadialMetricAction.distIdentity, NNReal.coe_natCast]
    have hst := coneBound_2 hk0Impl hlo hlh (hb none) (hb _) (fun m μ => hint m μ) hMatrixBound
    have hA : ∀ β, MeasurableCondition n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne hNeInProof] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have hptImpl : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := coneEqMul (a := b none) (c := b (some (.inr j))) hk0Impl hlo hlh hMatrixBound m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have ht0Impl := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg ht0Impl]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne hNeInProof, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg ht0Impl]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) hkInProof.le
    have hsum : ∑ β, Cone.finrankZMod p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.finrankZMod p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => coneLeLog (hptImpl β)
        _ = _ := by simp
    have key := (Cone.distEqCone S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.lNeCard S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.lNeCard S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have hClosedBallMembership : 0 ≤ X := dist_nonneg
    have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have hExpIdentity_18 : hi ^ 2 ≤ matrixInProof_20 ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * matrixInProof_20) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * matrixInProof_20 ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) hExpIdentity_18 (sq_nonneg _) (by positivity)
        _ = (T * matrixInProof_20) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end ZeroFreeHalfPlane
