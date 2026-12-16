module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MinLeRfl
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.AlgebraMapEqTop
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem reprIdentity_13 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : expIdentity D q)
    (j : D) : b.repr (lieLeNorm b x) j = ((x j).val : ℤ) := by
  rw [ZeroFreeHalfPlane.Field.lieLeNorm, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tIdentity_34 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : lieLeNorm b (expIdentity_2 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [reprIdentity_13 b]
  simp only [expIdentity_2]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem addIdentity_889 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : expIdentity D Q) (y : expIdentity D M') :
    lieLeNorm b (expIdentity_2 b (Q * M') (lieLeNorm b x + (Q : 𝓞 L) * lieLeNorm b y)) = lieLeNorm b x + (Q : 𝓞 L) * lieLeNorm b y := by
  apply tIdentity_34 b
  intro j
  have hQ : (Q : 𝓞 L) * lieLeNorm b y = (Q : ℤ) • lieLeNorm b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, reprIdentity_13 b, reprIdentity_13 b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem expIdentityBound_14 (E : LocalResolutionData L) (r : ℕ) (G : BasisPrimesNeZeroData (E.w.linearIndependentMemSubmodule 1) E.w.algebraMapInProof) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (hRLePow : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → mixedRenamingGroup) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H : Fin 2 → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (∀ j : Fin 2, ∀ k < G.n,
        moveVar (g j) (G.X k) = E.w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * E.w.submoduleInProof_5 1 (G.unpairPair j.1) o) ∧
      IsUniformLocal (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, eventProbability (fun ω => E.w.submoduleInProof_5 1 (moveVar (g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 ω)) ω ≠
        E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.localResolutionData r →
      ∃ (g : Fin 2 → mixedRenamingGroup) (Ê : MixedSampleSpace → expIdentity E.w.D Q) (H : Fin 2 → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
        (∀ j : Fin 2, ∀ k < G.n,
          moveVar (g j) (G.X k) = E.w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * E.w.submoduleInProof_5 1 (G.unpairPair j.1) o) ∧
        IsUniformLocal (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, eventProbability (fun ω => E.w.submoduleInProof_5 1 (moveVar (g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 ω)) ω ≠
          E.w.submoduleInProof_5 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ logInProof_165
    subst hQ
    obtain ⟨g, Ê, H, algebraMapInProof_147, hunif, hSubmoduleDistinct_7⟩ :=
      MulDvdMulRightIndexNonemptyTheory.expIdentityIdentity_4 G hπ hN (by omega) (E.localResolutionData r) logInProof_165
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (algebraMapInProof_147 j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (unfoldMeasureRealMonoLe_3 fun ω hA => ?_) ((hSubmoduleDistinct_7 j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.localResolutionData r) := ⟨by rw [← logInProof_165]; exact NeZero.ne _⟩
    show lieLeNorm (E.w.linearIndependentMemSubmodule 1) (moveVar (g j.1) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 ω)) ω) = _
    rw [hB, logInProof_165]
    have h := addIdentity_889 (E.w.linearIndependentMemSubmodule 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.localResolutionData r := by
    rw [hM]
    unfold LocalResolutionData.top LocalResolutionData.localResolutionData
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem localResolutionData_5 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c' →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.SubmoduleLenCondition m r F → Nonempty (NEqAdmTheory.LocalResolutionDataLabAlgebraMapData E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := algebraMapEqTop_2 (L := L) c
  refine ⟨c', fun E hE m r F hm1 realInProof_34 hmn hr1 realInProof_42 hF => ?_⟩
  obtain ⟨lab, hlab⟩ := labEqIdealInclusion E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, elimSym_2, hadm⟩ := hc' E hE m r lab hm1 realInProof_34 hmn hr1 realInProof_42
  obtain ⟨C, hC⟩ := hlab G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hRLePow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := realInProof_42.trans (pow_le_pow_right₀ hZ1 (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have h8Impl := elimSym_2.hCardBound_4
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at h8Impl ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at h8Impl
    nlinarith
  obtain ⟨g, Ê, H, algebraMapInProof_147, hunif, hagreeImpl⟩ := expIdentityBound_14 E r G hq hn hN hπ hM hr1 hRLePow hu
  have primeFactorsInProof_6 : ∀ i ≤ G.n, lamInProof E.w E.sc E.matrixInProof_11 E.B m (C.coneAckMembershipNe i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.SubmoduleLenCondition m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨lab, G, C, hq, hn, hN, hπ, hM, hC, elimSym_2, primeFactorsInProof_6, hadm, g, algebraMapInProof_147, Ê, H, hunif, hagreeImpl⟩⟩

end ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory

namespace ArtinLSeries.NEqAdmTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionData_5 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c' →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.SubmoduleLenCondition m r F → Nonempty (LocalResolutionDataLabAlgebraMapData E m r F c) :=
  ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory.localResolutionData_5

end ArtinLSeries.NEqAdmTheory

end
