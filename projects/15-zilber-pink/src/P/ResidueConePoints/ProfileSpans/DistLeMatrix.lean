module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.ResidueConePoints.ProjectiveLinePoints.Isomorphic
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.CoordinateUpdates.RealUpdateOfNe
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HNcardDiteCondEqTrueTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem univIdentity_32 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    frobeniusLimit p (Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (fun s => if h : ∃ v, ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = s then x (c h.choose) else 0) OnePoint.infty =
      fibZMod p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (onePoint_5 x) OnePoint.infty := by
  have hInjectiveEqAlgebraMap : Function.Injective (algebraMap (ZMod p) (PrimeFieldClosure p)) := (algebraMap (ZMod p) (PrimeFieldClosure p)).injective
  have hcast : ∀ n : ℤ, onePointEmbedding (K := PrimeFieldClosure p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    intro n
    simp [onePointEmbedding, map_intCast]
  have hinf : onePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold fibZMod
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (onePointEmbedding (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply rangeConditionOnePointEq
  intro v hvImpl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
  have hex : ∃ i', ((c i' : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : PrimeFieldClosure p)) = (c i : PrimeFieldClosure p) := OnePoint.coe_injective hex.choose_spec
    apply hInjectiveEqAlgebraMap
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective _
  simp only [hinv, onePoint_5, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem coneIdentity_38 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, MeasurableCondition n (a k)) {F : MixedSampleSpace → κ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    Cone.lNeCard S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.lNeCard S n a F := by
  have hU := (iffCardSubmoduleIndep (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hU.2 (x := fun k => spanRange S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.spanRange_4 S (ha k)).isCentered _ (hU.1 k), (Cone.spanRange_4 S (ha k)).eqv.aevalEqU (hU.1 k)⟩
  have h := spanInProof_19.spanIdentity_7 e.toEmbedding (t := Finset.univ) (u := fun k => spanRange S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem distLeMatrix_4 (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T matrixInProof_20 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, MeasurableCondition n (b i)) (hOneLeMatrix : 1 ≤ matrixInProof_20)
    (hMatrixBound_2 : ∀ i m μ, (b i m μ : ℝ) ≤ matrixInProof_20) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), lab) m μ ≤ b (none, lab) m μ ∧
      b (none, lab) (m + 1) μ ≤ b (some (.inr j), lab) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
      2 * μ / k ≤ (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ∧
      (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (hlab : ∀ v, dist (w.polynomialIdentity P (z v))
      (w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (x : w.W.M.F)
    (hx : dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P n (b ∘ Equiv.swap (none, lab) (some (.inr j), lab)) E) ≤ e) :
    dist (frobeniusLimit (P : ℕ) (Finset.univ.image fun v => ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
        (fun s => if h : ∃ v, ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = s then w.polynomialIdentity P (z h.choose) else 0)
        OnePoint.infty)
      (w.polynomialIdentity P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * matrixInProof_20 * T + k * e := by
  classical
  have := (w.core P).dense
  have hk0Impl : 0 < k := by omega
  have hij : ((none, lab) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), lab) := by simp
  set x' : ℤ → (w.core P).W'.M.F := coneSubmoduleZMod (w.sys P h7) n b E (none, lab) (some (.inr j), lab) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hOnePointNotMemN : OnePoint.infty ∉ N := by
    simp [hN]
  have hk3 : 3 ≤ N.card := hNcard ▸ hk
  have hMatrixBound_10 : ∀ m μ, (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
      2 * μ / N.card ≤ (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ∧
      (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact hMatrixBound m μ hd
  have hMatrixNonneg_2 : 0 < matrixInProof_20 := by linarith
  have hw := zMODCard (w.sys P h7) b N w.fueterPolyaConjectureStatement hT hn hij hcard hb hMatrixBound_2 hsupp hint hOnePointNotMemN hk3 hMatrixBound_10 hMatrixNonneg_2 E hE
  have hinf := distLeMatrix_5 (w.sys P h7) b N w.fueterPolyaConjectureStatement hT hn hij hcard hb hMatrixBound_2 hsupp hint hOnePointNotMemN hk3 hMatrixBound_10
    hMatrixNonneg_2 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have mkRep : ∀ s : ℤ, w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).evalEqZero_2 (x' s) := by
    intro s
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity_2 w.derivationInProof P h7]
    rfl
  set N' : Finset (OnePoint (AlgebraicClosureZMod P)) := Finset.univ.image fun v => ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hN'
  set y : OnePoint (AlgebraicClosureZMod P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.lNeCard (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, lab) (some (.inr j), lab) α) ω) with hOneBound_23
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (hlab ⟨0, hk0Impl⟩)
  have e1 : dist (frobeniusLimit (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = s then w.polynomialIdentity P (z h.choose) else 0)
      OnePoint.infty) (frobeniusLimit (P : ℕ) N' (fun s => (w.core P).evalEqZero_2 (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v hvImpl
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
          have hex : ∃ i', ((c i' : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ((c i : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← mkRep]
          exact hlab _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (frobeniusLimit (P : ℕ) N' (fun s => (w.core P).evalEqZero_2 (y s)) OnePoint.infty)
      ((w.core P).evalEqZero_2 ((k : ℝ≥0) • M₀)) ≤ 2 * matrixInProof_20 * T := by
    have hh : frobeniusLimit (P : ℕ) N' (fun s => (w.core P).evalEqZero_2 (y s)) OnePoint.infty =
        (w.core P).evalEqZero_2 (frobeniusLimit (P : ℕ) N' y OnePoint.infty) :=
      appRangeCondition (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).logLeNatAbs Unit)
    have hR' : frobeniusLimit (P : ℕ) N' y OnePoint.infty = fibZMod (P : ℕ) N (onePoint_5 x') OnePoint.infty :=
      univIdentity_32 c hc x' hcong
    rw [hh, (w.core P).isometryInProof.dist_eq, hR']
    exact hinf
  have e3Impl : dist ((w.core P).evalEqZero_2 ((k : ℝ≥0) • M₀)) (w.polynomialIdentity P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).evalEqZero_2 ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).evalEqZero_2 M₀ := by
      simp only [Core.evalEqZero_2]
      exact FiniteMassSubmoduleSystem.coneIdentity_2 _ _ _ _
    have hreImpl := coneIdentity_38 (w.sys P h7) (Equiv.swap (none, lab) (some (.inr j), lab))
      (a := b ∘ Equiv.swap (none, lab) (some (.inr j), lab)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hreImpl
    have hM : (w.core P).evalEqZero_2 M₀ = w.derivationInProof.lNeCard P n (b ∘ Equiv.swap (none, lab) (some (.inr j), lab)) E := by
      rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity_2 w.derivationInProof P h7, hOneBound_23, hreImpl]
      rfl
    rw [hi, w.polynomialIdentityEqResidue P, RadialMetricAction.distIdentity, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (frobeniusLimit (P : ℕ) N' (fun s => (w.core P).evalEqZero_2 (y s)) OnePoint.infty)
        ((w.core P).evalEqZero_2 ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * matrixInProof_20 * T + k * e := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HNcardDiteCondEqTrueTheory
