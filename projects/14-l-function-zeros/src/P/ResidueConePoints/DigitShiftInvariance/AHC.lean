module
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.ResidueBoxFamilies.OrderReduction.ZModEqSpanRange
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixBound
public import P.ResidueConePoints.TransvectionCones.MatrixBound
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.GaloisPrimeEstimates.ParameterInequalities.CardGtInjOn
public import P.ResidueConePoints.DigitShiftInvariance.UpdateIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MemFlat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.HCATheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ZeroFreeHalfPlane.Cone ArtinLSeries.BoxTileEstimates

def coreInProof_14 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : InjectiveElimCondition Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  labSpanRange (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def resInProof_15 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : InjectiveElimCondition Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (x : OnePoint (AlgebraicClosureZMod P)) :
    (w.A.res P).M.F :=
  (w.core P).evalEqZero_2 (coreInProof_14 w P h7 n e st σ' E (Function.invFun (onePointEmbedding (P : ℕ)) x))

theorem univIdentity_38 {σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem spanRangeIdentity_38 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (h : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (v : ℤ) :
    labSpanRange S n a c E₁ E₂ (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial p v) =
      spanRange S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂ := by
  rw [spanRangeIdentity_14 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem matrixBound_193 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} (hW : IooCondition) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, MeasurableCondition n (st α)) (hplImpl : ArtinLSeriesCondition_5 e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (hInjectiveGtZMod : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (realInProof_65 : (σ' : ℝ) ≤ lo) (hMulLeCard : 4 * hi ≤ k * σ') (s : ℤ)
    {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (((k : ℝ≥0) * σ')⁻¹ • fibZMod p (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound p ν) (fun v => labSpanRange S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
             (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s)) (entropyFiltration W V) ≤
      conePairing (lNeCard S n (fun _ => b) E) (entropyFiltration W V) := by
  classical
  obtain ⟨huniv, hNeInProof⟩ := univIdentity_38 e
  set a := st (e.up ()) with mvPowerSeriesSlice
  set c := st (e.lo ()) with submoduleInProof_696
  set E₁ : MixedSampleSpace → ZMod (p ^ n) := fun ω => E ω (e.up ()) with hCoeffMemExpBound
  set E₂ : MixedSampleSpace → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with monicInProof_35
  set N := ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound p ν with hN
  have hSqrt : IsUniformLocal (pairVariables E₁ E₂) := ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGt_2 (E := fun α ω => E ω α) hE hNeInProof
  have integerInProof_15 : N.card = k := ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.onePointIdentity hInjectiveGtZMod
  have hk3 : 3 ≤ N.card := integerInProof_15 ▸ hk
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have algebraMapInProof_146 : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : MeasurableCondition n a := hst _
  have hc : MeasurableCondition n c := hst _
  have hac : ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(hplImpl () i μ).1, (hplImpl () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := hplImpl () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have ha1Impl : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [integerInProof_15]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ hk0Impl]
        nlinarith
      · nlinarith
  have hZImpl : Indep (pairVariables E₁ E₂) (fun _ : MixedSampleSpace => ()) := AbsSubLeExpectEqSumDivCardTheory.indepGt hSqrt.1
  have hy : ∀ v ∈ N, IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _
  have hs := ArtinLSeries.BoxShearEstimates.cardIdentity_107 S hW ha hc hac σ' hk3 hd hSqrt hZImpl hy (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s)
  simp only [RadialMetricAction.boxEqTop, OnePointMeasurableRealToNNRealTheory.valueEqZero_38] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [integerInProof_15]]
  have hMatrixIdentity_3 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hNegNeZeroDistinct : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have hscImpl : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hMatrixIdentity_3, one_mul]
  rw [hscImpl]
  set sh := toNNRealInProof_6 N.card (σ' • a) (σ' • c) with hsh
  have hAddLeA : ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨hAEqLeTrans, hC'', hIsIntegralAlgHomIffIdentity⟩ := measurableConditionLeToNNReal (N := N) hW (ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 ha σ') (ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 hc σ')
    hAddLeA hk3 hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => ZeroFreeHalfPlane.aevalEqRange p ((σ' • a) m - sh m) with aInProof_15
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => ZeroFreeHalfPlane.aevalEqRange p ((σ' • c) m + sh m) with cInProof_8
  have hL1Impl : labSpanRange S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s) =
      labSpanRange S n A'' C'' E₁ E₂ (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s) :=
    MvPolynomialPolynomialConstBallData.unfoldEqInProof_8 S (fun i μ hμ => by simp [aInProof_15, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [cInProof_8, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]) _
  have hX : IsUniformLocal (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (IsDenseHjTheory.addGt_4 hSqrt (s : ZMod (p ^ n))).computableGt
  rw [hL1Impl, spanRangeIdentity_38 S hAEqLeTrans hC'' (fun m μ hμ => (hIsIntegralAlgHomIffIdentity m μ hμ).2) hSqrt s, RadialMetricAction.boxIdentity,
    ← matrixMatrixMembershipMem S hAEqLeTrans _ hX, ← matrixMatrixMembershipMem S hC'' _ hSqrt.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with hbImpl
  have algebraMapInProof_147 : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair hNeInProof, hNeInProof, hNeInProof.symm,
      Matrix.one_apply]
  have mkRep : lNeCard S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      spanRange S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n (σ'⁻¹ • C'') E₂ := by
    rw [lNeCard, huniv, LevelLift.spanIdentity_14 hNeInProof]
    congr 1
    · simp only [hbImpl, ite_true]
      congr 1
      funext ω
      exact (algebraMapInProof_147 ω).1
    · simp only [hbImpl, hNeInProof.symm, ite_false]
      congr 1
      funext ω
      exact (algebraMapInProof_147 ω).2
  have valuationCondition_99 : ∀ α, MeasurableCondition n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [hbImpl, h, ite_true]; exact ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 hAEqLeTrans _
    · simp only [hbImpl, h, ite_false]; exact ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 hC'' _
  have hCutEqMin : ∀ (f : ℝ → ℝ≥0) μ, ZeroFreeHalfPlane.aevalEqRange p f μ ≤ f μ := fun f μ => by
    unfold ZeroFreeHalfPlane.aevalEqRange
    exact Set.indicator_le_self _ _ μ
  have hSpaceMvPolynomial : 0 < σ' := pos_iff_ne_zero.2 hNegNeZeroDistinct
  have hAEqBy : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have hupImpl : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ hSpaceMvPolynomial]
      refine (hCutEqMin _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [hbImpl, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact hupImpl.trans (hle _ m μ)
    · simp only [hbImpl, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
      · exact le_trans (mul_le_mul_of_nonneg_left (hIsIntegralAlgHomIffIdentity m μ hμ).1 (by positivity)) hupImpl
      · simp [cInProof_8, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hdetImpl : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ hNeInProof]
    simp
  rw [← mkRep]
  exact ArtinLSeries.MatrixDimDimData.zModLeMatrix_6 S valuationCondition_99 hb hAEqBy g hdetImpl hE hV

theorem evalAddMonoidHomZModGt_5 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) {α γ : σ} (hαγ : α ≠ γ) :
    IsUniformLocal (pairVariables (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem measurableCondition_59 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem addMonoidHomZMod_3 {p n : ℕ} [Fact p.Prime] {A B : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables A B)) : IsUniformLocal A :=
  h.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem addMonoidHomZMod_2 {p n : ℕ} [Fact p.Prime] {A B : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables A B)) : IsUniformLocal B :=
  h.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem injectiveNe_2 {σ : Type} (e : InjectiveElimCondition Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem spanRangeIdentity_41 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (h : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : ℤ) :
    labSpanRange S n a c E₁ E₂ (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial p v) =
      spanRange S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂ := by
  rw [spanRangeIdentity_14 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem placeDistinct (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, MeasurableCondition n (st α))
    (hplImpl : ArtinLSeriesCondition_5 e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun ω α => E α ω) :
    (∀ v, resInProof_15 w P h7 n e st σ' E (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      σ' • (w.coneImpl P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.coneImpl P n (st (e.lo ())) (E (e.lo ())))) ∧
    frobeniusLimit (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) (resInProof_15 w P h7 n e st σ' E)
        (((s : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      (w.core P).evalEqZero_2 (fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν) (coreInProof_14 w P h7 n e st σ' E) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s)) := by
  have hMaxEqBy : IsUniformLocal (pairVariables (E (e.up ())) (E (e.lo ()))) := evalAddMonoidHomZModGt_5 hE (injectiveNe_2 e)
  have hsa : MeasurableCondition n (σ' • st (e.up ())) := measurableCondition_59 (hst _) σ'
  have hscImpl : MeasurableCondition n (σ' • st (e.lo ())) := measurableCondition_59 (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hplImpl () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = onePointEmbedding (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P (ν v)) :=
      (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.subfieldOnePoint (ν v)).symm
    simp only [resInProof_15]
    rw [hr, Function.leftInverse_invFun (onePointEmbedding (P : ℕ)).injective]
    simp only [coreInProof_14]
    rw [spanRangeIdentity_41 (w.sys P h7) hsa hscImpl hint hMaxEqBy (ν v)]
    have hu1 : IsUniformLocal (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      addMonoidHomZMod_3 (ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory.addGt_4 hMaxEqBy _)
    have hu2 : IsUniformLocal (E (e.lo ())) := addMonoidHomZMod_2 hMaxEqBy
    rw [matrixMatrixMembershipMem (w.sys P h7) (hst _) σ' hu1, matrixMatrixMembershipMem (w.sys P h7) (hst _) σ' hu2, ← RadialMetricAction.boxIdentity,
      Core.isometryDistEqEq, Core.coneIdentityMatrixEq]
    simp only [PairMemDomUpperData.coneImpl, h7, dite_true]
  · simp only [ArithmeticProofFramework.ResidueGeometry.fibZMod, Core.evalEqZero_2]
    rw [← appRangeCondition]
    congr 1
    rw [ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem injectiveNeZMod_2 (c : ℕ) (hc : 1 ≤ c) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (hR : ParWidthFactorialBoundTestData c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (hkT : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (logInProof_157 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (realInProof_57 : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : FamilyOperations.GcdCondition ν (s, 1)) (realInProof_43 : (|s| : ℝ) ≤ H) :
    sc.ω.EvalGtNcardCondition (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, hPowBound_72, hLoBound_3, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have logInProof_149 : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) hLoBound_3)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.existsComputableEffectiveCase P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have hTr : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hExpEqBy_9 : (k : ℝ) ≤ sc.T := hkT.trans hTr
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, hvImpl⟩
    exact hs.2 v (by rw [hvImpl]; ring)
  have hNsubH : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v hvImpl
    rw [hN, Finset.mem_image] at hvImpl
    obtain ⟨u, _, rfl⟩ := hvImpl
    exact_mod_cast realInProof_57 u
  have hM := cardGtInjOn sc.ω hH hNsubH hsN (by exact_mod_cast realInProof_43)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.valuePos
  have hPowEqLeRfl_9 : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.maxBound
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.hPowBound
  have hValueNonneg_23 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have differentiableOnEqExp : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hLogNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ hValueNonneg_23]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 differentiableOnEqExp hLogNonneg (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v hsvImpl => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) hsvImpl
    exact hs.2 v (by rw [this]; ring)


end ArtinLSeries.HCATheory
