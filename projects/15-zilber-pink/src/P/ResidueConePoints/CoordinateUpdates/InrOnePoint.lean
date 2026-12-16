module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.CoordinateUpdates.OnePointLeInsert
public import P.ResidueConePoints.CoordinateUpdates.ZModGtIndep
public import P.ResidueConePoints.CoordinateUpdates.PowLeDist
public import P.ResidueConePoints.CoordinateUpdates.UpdateHconv
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.ResidueConePoints.CoordinateUpdates.CardLeToNNReal2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem mulIdentityLeMatrix_2 {k matrixInProof_20 T φ endInProof_3 mulIdentity nu EqvCenCondition lo : ℝ} (hk : 3 ≤ k) (hMatrixBound_2 : 0 ≤ matrixInProof_20) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (hDl : endInProof_3 ≤ 4 * matrixInProof_20 * T * φ) (hMulIdentityNonneg : 0 ≤ mulIdentity) (hMulIdentityEqSqrt : mulIdentity ≤ matrixInProof_20 * T) (hDerivativeLeMul : 0 ≤ nu)
    (hnuImpl : nu ≤ 2 * matrixInProof_20 * T) (hLoNonneg_2 : 0 ≤ lo) (hlo : lo ≤ matrixInProof_20) (hH0 : 0 ≤ EqvCenCondition) (hH : EqvCenCondition ≤ T ^ 2) :
    (k * endInProof_3) * (k * (2 * mulIdentity)) + ((k + 1) * endInProof_3) * ((k + 1) * (2 * (mulIdentity + nu))) + lo ^ 2 * EqvCenCondition + 20 * matrixInProof_20 ^ 2 * T ≤
      10 ^ 4 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have hk0Impl : 0 ≤ k := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  have hT2Impl : T ≤ T ^ 2 := by nlinarith
  have hPowEqLeTrans_35 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * endInProof_3) * (k * (2 * mulIdentity)) ≤ (k * (4 * matrixInProof_20 * T * φ)) * (k * (2 * (matrixInProof_20 * T))) := by gcongr
  have e2 : ((k + 1) * endInProof_3) * ((k + 1) * (2 * (mulIdentity + nu))) ≤
      ((k + 1) * (4 * matrixInProof_20 * T * φ)) * ((k + 1) * (2 * (matrixInProof_20 * T + 2 * matrixInProof_20 * T))) := by gcongr
  have e3Impl : lo ^ 2 * EqvCenCondition ≤ matrixInProof_20 ^ 2 * T ^ 2 := by gcongr
  have hk1Impl : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 * φ := by positivity
  have e4 : ((k + 1) * (4 * matrixInProof_20 * T * φ)) * ((k + 1) * (2 * (matrixInProof_20 * T + 2 * matrixInProof_20 * T))) =
      24 * (k + 1) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) := by ring
  have e5 : (k * (4 * matrixInProof_20 * T * φ)) * (k * (2 * (matrixInProof_20 * T))) = 8 * k ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) := by ring
  have e6 : 24 * (k + 1) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) := by nlinarith
  have e7Impl : matrixInProof_20 ^ 2 * T ^ 2 * φ ≤ matrixInProof_20 ^ 2 * T ^ 4 * φ := by
    have : matrixInProof_20 ^ 2 * φ * T ^ 2 ≤ matrixInProof_20 ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left hPowEqLeTrans_35 (by positivity)
    linarith
  have e8 : matrixInProof_20 ^ 2 * T ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (hT2Impl.trans hPowEqLeTrans_35) (by positivity)
  have intermediateFieldIndepConditionMap : matrixInProof_20 ^ 2 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hPowEqLeTrans_35 (by positivity)
  have hk2Impl : 0 ≤ k ^ 2 := by positivity
  have subNeZero : k ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left e7Impl hk2Impl
  nlinarith

private theorem logBound_35 {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have hT0Impl : 0 ≤ T := by linarith
  have hLogEqBy_5 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact hT0Impl
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hMDivisibility_2 := hLogEqBy_5 M hM0Impl.le hM
  have hlq := hLogEqBy_5 _ (Nat.cast_nonneg _) hq
  have hLogEqLogNonneg_2 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have naturalInProof_40 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_2
  have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn naturalInProof_40 hT0Impl
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have hq0Impl : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos hM0Impl (mul_pos (pow_pos (pow_pos hp0 _) _) hq0Impl)).ne',
      Real.log_mul hM0Impl.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) hq0Impl).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' hq0Impl.ne']
    simp only [Real.log_pow]
    linarith only [hc, hMDivisibility_2, hlq, hn, hT2Impl, hT]

open Classical in
theorem inrOnePoint_2 (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod M) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (hV : V none = lieLeNorm X)
    (locInl : ∀ a, Loc (V (some (.inl a))) ∧ IsDeterminedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsDeterminedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : SubmoduleCondition_2 τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (hInrGt_2 : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lieLeNorm X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := coneSubmoduleZMod S n b E none (some (.inr j))
    ∀ r, radius (fibZMod p N (onePoint_5 x) r) ^ 2 + 2 * N.card * lo * (Cone.eNNRealLeMetric p n (b none) +
        coneInProof_15 p n (fun a : σ₀ => b (some (.inl a)))) - matrixCard_3 matrixInProof_20 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      radius (fibZMod p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (onePoint_5 x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • entropyFiltration W fun ω => (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, aevalInProof_82, hCastSuccIdentity_2, hEIdentity_3, containsSpecialLinearLog, homogeneousComponentMemMove, -, -, hf1, hf2⟩ :=
    zModGtIndep j X T₀ T₁ hNormLeT V hV locInl hV₁ E hE v' hInrGt_2
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with hvdef
  set L : MixedSampleSpace → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have hNeInProof : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have hNMembership : v ∉ N := hv'
  have hF : ZeroFreeHalfPlane.Cone.MatrixCondition_2 (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, L]
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (onePointZMod (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [zModIdentity_12, zModIdentity_12, Units.val_one, one_mul]
        simp [L, onePointZMod, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have hIndepEqBy_3 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × carrierInProof_13) × ((σ₁ → ZMod (p ^ n)) × carrierInProof_14)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × carrierInProof_13) × (σ₁ → ZMod (p ^ n)) × carrierInProof_14)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := ExportDependsOnTheory.submoduleIndep containsSpecialLinearLog e
    have h2 : IsUniformLocal (pairVariables L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (indepIff.1 h2).2.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (submoduleInProof_685 : MixedSampleSpace → Δ), Indep (E'' α) submoduleInProof_685 ∧ IsDeterminedBy (pairVariables L Z') (pairVariables (E'' α) submoduleInProof_685) ∧
        IsDeterminedBy (pairVariables (E'' α) submoduleInProof_685) (pairVariables L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × carrierInProof_13) × ((σ₁ → ZMod (p ^ n)) × carrierInProof_14)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × carrierInProof_13 × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × carrierInProof_14)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := ExportDependsOnTheory.submoduleIndep containsSpecialLinearLog e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : IsUniformLocal (pairVariables (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (indepIff.1 h2).2.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have hz0Impl : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) hz0Impl))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have hE0 : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have hz0Impl : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun hE0 a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext hz0Impl (funext fun a' => congrFun hE0 a'.1))))
  have hexact := onePointLeInsert S none (some (.inr j)) b N hW hNeInProof hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (hMatrixBound m μ hd).2) hOnePointNotMemN hk E'' hEIdentity_3 hNMembership hF hIndepEqBy_3
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := coneSubmoduleZMod S n b E'' none (some (.inr j)) with hx''
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := le_trans (NNReal.coe_nonneg _) (hMatrixBound_2 none 0 0)
  have hT0Impl : 0 ≤ T := by linarith
  have hLogEqLogNonneg_2 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have naturalInProof_40 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_2
  have hMatrixIdentity_77 : ((matrixInProof_20.toNNReal : ℝ≥0) : ℝ) = matrixInProof_20 := Real.coe_toNNReal _ hMatrixNonneg_2
  have hLamBound_3 : ∀ α, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b α 0 μ ≤ matrixInProof_20.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, hMatrixIdentity_77]; exact hMatrixBound_2 α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set endInProof_3 : ℝ := 4 * (matrixInProof_20.toNNReal : ℝ) * (√(c : ℝ) * binEntropyBound (8 * c * τ) (n * Real.log p)) with hDl
  set mulIdentity : ℝ := (matrixInProof_20.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with hMulIdentityEqSqrt
  have hMulEqSubNonneg : 0 ≤ endInProof_3 := by rw [hDl, binEntropyBound]; positivity
  have hMulIdentityNonneg : 0 ≤ mulIdentity := by rw [hMulIdentityEqSqrt]; positivity
  have hdist : ∀ w, dist (onePoint_5 x w) (onePoint_5 x'' w) ≤ endInProof_3 := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ endInProof_3
      simpa using hMulEqSubNonneg
    · exact distLeCard_2 S b hb hLamBound_3 hNeInProof hE.1 hEIdentity_3 hε0 hCardLeG homogeneousComponentMemMove (s.val : ℤ)
  have sqrtLog_7 : ∀ {F : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)}, (IsUniformLocal fun ω α => F α ω) →
      ∀ w, radius (onePoint_5 (coneSubmoduleZMod S n b F none (some (.inr j))) w) ≤ mulIdentity := by
    intro F hF w
    rcases w with _ | s
    · show radius (0 : W.M.F) ≤ mulIdentity
      simpa [radius] using hMulIdentityNonneg
    · exact ZeroFreeHalfPlane.Cone.sqrtBound_2 S hb hLamBound_3 (zModToFunGt hNeInProof hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : radius (fibZMod p N (onePoint_5 x) r) ^ 2 ≤
      radius (fibZMod p N (onePoint_5 x'') r) ^ 2 + ((N.card : ℝ) * endInProof_3) * ((N.card : ℝ) * (2 * mulIdentity)) := by
    have e := powLeDist_3 N (onePoint_5 x) (onePoint_5 x'') r
    have s1 := hsum N _ endInProof_3 hdist
    have s2 := hsum N (fun w => radius (onePoint_5 x w) + radius (onePoint_5 x'' w)) (2 * mulIdentity) fun w => by
      have := sqrtLog_7 hE.1 w; have := sqrtLog_7 hEIdentity_3 w; linarith
    have s3Impl : (∑ w ∈ N, dist (onePoint_5 x w) (onePoint_5 x'' w)) * ∑ w ∈ N, (radius (onePoint_5 x w) + radius (onePoint_5 x'' w))
        ≤ ((N.card : ℝ) * endInProof_3) * ((N.card : ℝ) * (2 * mulIdentity)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • entropyFiltration W (pairVariables L Z') with hu
  have h2 : radius (fibZMod p (insert v N) (Function.update (onePoint_5 x'') v u) r) ^ 2 ≤
      radius (fibZMod p (insert v N) (Function.update (onePoint_5 x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * endInProof_3) * (((N.card : ℝ) + 1) * (2 * (mulIdentity + radius u))) := by
    have e := powLeDist_3 (insert v N) (Function.update (onePoint_5 x'') v u)
      (Function.update (onePoint_5 x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem hNMembership]; push_cast; ring
    have hu0 : 0 ≤ radius u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (onePoint_5 x'') v u w)
      (Function.update (onePoint_5 x) v u w)) endInProof_3 fun w => by
        by_cases hw : w = v
        · subst hw; simp [hMulEqSubNonneg]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => radius (Function.update (onePoint_5 x'') v u w) +
      radius (Function.update (onePoint_5 x) v u w)) (2 * (mulIdentity + radius u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := sqrtLog_7 hE.1 w; have := sqrtLog_7 hEIdentity_3 w; linarith
    rw [hcard] at s1 s2
    have s3Impl := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have hExpLeMul_4 : Loc X := by
    have := hNormLeT.1.comp fun q : ZMod M × carrierInProof_13 × carrierInProof_14 => q.1
    exact this
  have hLocEqZMod : Loc T₀ := hNormLeT.1.comp fun q : ZMod M × carrierInProof_13 × carrierInProof_14 => q.2.1
  have hLocEqBy_8 : Loc (pairVariables (mvPolynomialPolynomial_2 X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.evalEqZero (Loc.evalEqZero hExpLeMul_4 (hV₁ j).1) hLocEqZMod).comp
      fun q : (ZMod M × ℤ) × carrierInProof_13 => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [pairVariables, mvPolynomialPolynomial_2, Function.comp]
  set subringInProof_16 := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with insertOnePoint
  have sqrtCard_3 : IsUniformLocal (fun ω => (R₂ ω, R₀ ω)) := by
    have h := ExportDependsOnTheory.submoduleIndep aevalInProof_82 (Equiv.prodAssoc _ _ _).symm
    exact (indepIff.1 (show IsUniformLocal (pairVariables (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have hSMembership_4 : Indep subringInProof_16 (fun ω => (R₂ ω, R₀ ω)) := hCastSuccIdentity_2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have hEZ : IsDeterminedBy (fun ω α => E α ω) subringInProof_16 := fun ω ω' h => congrArg Prod.fst h
  have updateInProof_20 : IsDeterminedBy (pairVariables (mvPolynomialPolynomial_2 X fun ω => v' * V (some (.inr j)) ω) T₀) subringInProof_16 := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have hVjImpl : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [pairVariables, mvPolynomialPolynomial_2, hX, h0, hVjImpl]
  have logHeightInProof_10 : entropyFiltration W (pairVariables L Z') = entropyFiltration W (pairVariables (pairVariables (mvPolynomialPolynomial_2 X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine MeasurableIndicatorConstIffMemMapTheory.updateEq (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have a4Impl := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 a4Impl))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have a4Impl := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 a4Impl)
  have hcomp : radius (fibZMod p (insert v N) (Function.update (onePoint_5 x) v u) r) ^ 2 =
      radius (fibZMod p (insert v N) (Function.update (onePoint_5 x) v
        (lo.toNNReal • entropyFiltration W fun ω => (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, logHeightInProof_10]
    exact MeasurableIndicatorConstIffMemMapTheory.insertIdentity_3 S j b N hNMembership hb hE.1 hLocEqBy_8 sqrtCard_3 hSMembership_4 hEZ updateInProof_20 lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have hbnd := MeasurableIndicatorConstIffMemMapTheory.cardLeToNNReal_2 (N := N) (hb none) (hb (some (.inr j))) hT hn (hMatrixBound_2 none) hint hk
    hMatrixBound hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.eNNRealLeMetric p n (b α) =
      coneInProof_15 p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at hexact
  have hLogEqBy_5 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact hT0Impl
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hCardIdentity_9 : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have hValuationGt : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have computableInProof_142 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [IsUniformLocal.H sqrtCard_3, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (hCardIdentity_9.trans hcard) hn naturalInProof_40 hT0Impl
    rw [e, _root_.sq]
    exact this
  have hByIdentity_197 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [IsUniformLocal.H sqrtCard_3]; exact Real.log_natCast_nonneg _
  have hByIdentity_292 : IsUniformLocal (pairVariables L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × carrierInProof_13) × ((σ₁ → ZMod (p ^ n)) × carrierInProof_14)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × carrierInProof_13) × ((σ₁ → ZMod (p ^ n)) × carrierInProof_14)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := ExportDependsOnTheory.submoduleIndep containsSpecialLinearLog e
    exact (indepIff.1 (show IsUniformLocal (pairVariables (pairVariables L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have hunitInProof_7 : radius (entropyFiltration W (pairVariables L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [radius_sq_entropyFiltration_eq_entropy hByIdentity_292.1, IsUniformLocal.H hByIdentity_292, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact logBound_35 hT hn hValuationGt hM cardInProof_129
  have hnuImpl : radius u ≤ 2 * matrixInProof_20 * T := by
    have hF0 : 0 ≤ radius (entropyFiltration W (pairVariables L Z')) := dist_nonneg
    have hF1Impl : radius (entropyFiltration W (pairVariables L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 hunitInProof_7
    rw [hu, RadialMetricAction.valuationIdentity_3, ht]
    have := mul_le_mul (hlh.trans hhi) hF1Impl hF0 hMatrixNonneg_2
    linarith only [this]
  have hConstantCoeffEqZero : 0 ≤ binEntropyBound (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have hscImpl : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq hT0Impl
  have hCardEqBy : binEntropyBound (8 * c * τ) (n * Real.log p) ≤ binEntropyBound (8 * c * τ) (3 * T ^ 2) := by
    unfold binEntropyBound
    have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have hLogBound_39 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, hT2Impl, hT]
    have h8Impl := mul_le_mul_of_nonneg_left hLogBound_39 hε0
    exact Real.sqrt_le_sqrt (by linarith only [h8Impl])
  have hMatrixEqBy_21 : endInProof_3 ≤ 4 * matrixInProof_20 * T * binEntropyBound (8 * c * τ) (3 * T ^ 2) := by
    rw [hDl, hMatrixIdentity_77]
    have : √(c : ℝ) * binEntropyBound (8 * c * τ) (n * Real.log p) ≤ T * binEntropyBound (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul hscImpl hCardEqBy (Real.sqrt_nonneg _) hT0Impl
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * matrixInProof_20)
    linarith only [h4]
  have hMulIdentityEqBy : mulIdentity ≤ matrixInProof_20 * T := by
    rw [hMulIdentityEqSqrt, hMatrixIdentity_77]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn naturalInProof_40 hT0Impl
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq hT0Impl
    exact mul_le_mul_of_nonneg_left hs hMatrixNonneg_2
  have hcountImpl := mulIdentityLeMatrix_2 (k := (N.card : ℝ)) (nu := radius u) (by exact_mod_cast hk) hMatrixNonneg_2 hT hConstantCoeffEqZero hMatrixEqBy_21 hMulIdentityNonneg hMulIdentityEqBy dist_nonneg hnuImpl
    hlo.le (hlh.trans hhi) hByIdentity_197 computableInProof_142
  rw [ht] at hexact hbnd hcomp
  unfold matrixCard_3
  clear * - hexact hbnd h1 h2 hcomp hcountImpl
  linarith only [hexact, hbnd, h1, h2, hcomp, hcountImpl]

end ZeroFreeHalfPlane
