import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.NatDegreeNeEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.SetOfForallIsOpenIInterOfFiniteTheory

open Metric Set Module FderivProdMkDivImTheory ContDiffFstContinuousInvFunTheory OfIsUnitDetFinrankEqOneIffTheory CompContDiffOnImCLMTheory

theorem normLePow (r x L : ℝ) (A : ℕ) (hr : 0 < r) (hx : 0 ≤ x) (hL : x ≤ L) (hA : L / r < A) :
    ∃ i : Fin A, (i : ℝ) * r ≤ x ∧ x < i * r + r := by
  have h0 : 0 ≤ x / r := by positivity
  have h1 : ⌊x / r⌋₊ < A := (Nat.floor_lt h0).2 (lt_of_le_of_lt (by gcongr) hA)
  refine ⟨⟨_, h1⟩, (le_div_iff₀ hr).1 (Nat.floor_le h0), ?_⟩
  have := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one (x / r))
  show x < (⌊x / r⌋₊ : ℝ) * r + r
  linarith

theorem measurableSetLeVolume (h2 : NumberFieldIsCMCondition) (h3 : IdealCondition) : ∃ (n : ℕ) (D : Fin n → HasDerivAtCondition ℂ), n ≤ 65536 ^ 100 ∧ (∀ i, idealInProof_3 (D i)) ∧
    ∀ z : ℂ, |z.re| < 1 → 3 / 4 < z.im → ∃ i, z ∈ (D i).U := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 10 ^ 226 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 10 ^ 224 / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hAr : 20 / r < A := by rw [hA, hr]; norm_num
  have hd : ∀ p : Fin A × Fin A, ∃ D, idealInProof_3 D ∧ (3 / 4 + (p.2 : ℝ) * r ≤ 20 →
      ball (⟨-1 + (p.1 : ℝ) * r, 3 / 4 + (p.2 : ℝ) * r⟩ : ℂ) (2 * r) ⊆ D.U) := by
    intro p
    by_cases h : 3 / 4 + (p.2 : ℝ) * r ≤ 20
    · obtain ⟨D, hD, hb⟩ := h2 ⟨-1 + (p.1 : ℝ) * r, 3 / 4 + (p.2 : ℝ) * r⟩
        (le_add_of_nonneg_right (by positivity)) h
      exact ⟨D, hD, fun _ => by rw [show 2 * r = 1 / 10 ^ 224 by rw [hr]; ring]; exact hb⟩
    · obtain ⟨D, hD, -⟩ := h3 0
      exact ⟨D, hD, fun h' => absurd h' h⟩
  choose D₁ hPowBound_73 hb₁ using hd
  choose D₂ hPowBound_75 hb₂ using fun k : Fin 17 => h3 (-1 + (k : ℝ) * (1 / 8))
  let e := Fintype.equivFin ((Fin A × Fin A) ⊕ Fin 17)
  refine ⟨_, fun i => Sum.elim D₁ D₂ (e.symm i), ?_, fun i => ?_, fun z hz1Impl hz2 => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hA]; norm_num
  · show idealInProof_3 (Sum.elim D₁ D₂ (e.symm i))
    rcases e.symm i with p | k
    · exact hPowBound_73 p
    · exact hPowBound_75 k
  · obtain ⟨a1, a2⟩ := abs_lt.1 hz1Impl
    by_cases h : 20 ≤ z.im
    · obtain ⟨k, k1Impl, k2Impl⟩ := normLePow (1 / 8) (z.re + 1) 2 17 (by norm_num) (by linarith) (by linarith)
        (by norm_num)
      refine ⟨e (.inr k), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact hb₂ k ⟨by rw [abs_le]; constructor <;> linarith, h⟩
    · obtain ⟨i, i1Impl, i2Impl⟩ := normLePow r (z.re + 1) 20 A hr0 (by linarith) (by linarith) hAr
      obtain ⟨k, k1Impl, k2Impl⟩ := normLePow r (z.im - 3 / 4) 20 A hr0 (by linarith) (by linarith) hAr
      refine ⟨e (.inl (i, k)), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      refine hb₁ (i, k) (by show 3 / 4 + (k : ℝ) * r ≤ 20; linarith) ?_
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp only [Complex.sub_re, Complex.sub_im]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

def bbImpl (c : ℕ) : ℕ → ℕ → ℕ
  | 0, M => (M + 2) ^ (4 * (M + 1) ^ 2)
  | N + 1, M => (M + 100) ^ c * bbImpl c N ((M + 100) ^ c)

theorem monotoneInProof_74 (c N : ℕ) : Monotone (bbImpl c N) := by
  induction N with
  | zero =>
    intro a b h
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by gcongr))
  | succ N ih =>
    intro a b h
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (ih (Nat.pow_le_pow_left (by omega) _))

theorem powBoundInProof_1691 (c : ℕ) (hc : 1 ≤ c) (N : ℕ) : ∀ M y, (M + 100) ^ (c + 1) ^ N ≤ y →
    bbImpl c N M ≤ y ^ N * bbImpl c 0 y := by
  induction N with
  | zero =>
    intro M y h
    rw [pow_zero, pow_one] at h
    rw [pow_zero, one_mul]
    exact monotoneInProof_74 c 0 (by omega)
  | succ N ih =>
    intro M y h
    have h1 : M + 100 ≤ (M + 100) ^ c := Nat.le_self_pow (by omega) _
    have h2 : (M + 100) ^ c + 100 ≤ (M + 100) ^ (c + 1) := by rw [pow_succ]; nlinarith
    have h3 : ((M + 100) ^ c + 100) ^ (c + 1) ^ N ≤ y := by
      refine (Nat.pow_le_pow_left h2 _).trans ?_
      rwa [← pow_mul, ← pow_succ']
    have h4 : (M + 100) ^ c ≤ y :=
      le_trans (le_trans (by omega) (Nat.le_self_pow (by positivity) _)) h3
    calc bbImpl c (N + 1) M = (M + 100) ^ c * bbImpl c N ((M + 100) ^ c) := rfl
      _ ≤ y * (y ^ N * bbImpl c 0 y) := Nat.mul_le_mul h4 (ih _ y h3)
      _ = _ := by rw [pow_succ' y N, mul_assoc]

theorem valDual (c n N M : ℕ) (hc : 1 ≤ c) (hc' : c + 1 ≤ 2 ^ 11) (hn : n ≤ 65536 ^ 100) (hN : N ≤ M) :
    n ^ N * bbImpl c N (6 * M) ≤ iteratedTower 6 (M + 16) := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = 2 ^ (M + 16) := ⟨_, rfl⟩
  have hMulEqOne_2 : M < 2 ^ M := Nat.lt_two_pow_self
  have e1 : M' = 2 ^ M * 65536 := by rw [hM', pow_add]; norm_num
  have hB : ContainsSpecialLinearImpl M' := by show 65536 ≤ M'; omega
  have e6 : iteratedTower 6 (M + 16) = iteratedTower 5 M' := by rw [hM']; exact (addIdentity_19 5 1 _).symm
  have hNM : N ≤ M' := by omega
  have hy : (6 * M + 100) ^ (c + 1) ^ N ≤ iteratedTower 2 M' := by
    refine powLeAdd_3 (k := 0) (c := 11) hB (by norm_num) (le_trans (by omega) (xBound 1 M')) ?_
    calc (c + 1) ^ N ≤ (2 ^ 11) ^ N := Nat.pow_le_pow_left hc' _
      _ = (2 ^ N) ^ 11 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ M' ^ 11 := Nat.pow_le_pow_left (by
          have : 2 ^ N ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hN
          omega) _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = iteratedTower 2 M' := ⟨_, rfl⟩
  have hYbEqLam : 65536 ≤ Y := by rw [hY]; exact hB.mapDomainEqDegree 2
  have a1 : n ^ N ≤ iteratedTower 4 M' := by
    refine le_trans (powLeAdd_3 (k := 0) (c := 1) hB (by norm_num) (up (k := 0) (c := 100) hB (by norm_num)
      (hn.trans (Nat.pow_le_pow_left hB _))) (by rw [pow_one]; exact hNM)) (monotoneNatOfLeSuccAddBoundLe (by omega) _)
  have a2 : Y ^ N ≤ iteratedTower 4 M' := powLeAdd_3 (k := 2) (c := 1) hB (by norm_num)
    (by rw [hY]; exact addBound_253 2 _) (by rw [pow_one]; exact hNM.trans (xBound 2 _))
  have a3 : bbImpl c 0 Y ≤ iteratedTower 4 M' := powLeAdd_3 (k := 2) (c := 3) hB (by norm_num)
    (up (k := 2) (c := 2) hB (by norm_num) (by rw [← hY]; nlinarith)) (by
      rw [← hY]
      have : Y ^ 3 = Y * Y ^ 2 := by ring
      nlinarith)
  rw [e6]
  refine up (k := 4) (c := 3) hB (by norm_num) ?_
  calc n ^ N * bbImpl c N (6 * M) ≤ iteratedTower 4 M' * (iteratedTower 4 M' * iteratedTower 4 M') :=
        Nat.mul_le_mul a1 ((powBoundInProof_1691 c hc N _ Y (hY ▸ hy)).trans (Nat.mul_le_mul a2 a3))
    _ = _ := by ring

def MatrixTranslateIsSymmPhaseCases (c : ℕ) (D : HasDerivAtCondition ℂ) : Prop :=
  SmoothSmoothBijContDiffOnData D 30 continuousLinearMapUnivIdentity_2 ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C : HasDerivAtCondition X) (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → SmoothSmoothBijContDiffOnData C 30 ξ → NormedAddCommGroupNormedSpace_4 C b →
      NormedAddCommGroupNormedSpace_4 (C.inlMemInr D) (fun M => (M + 100) ^ c * b ((M + 100) ^ c))

theorem towerImpl (h3 : subgroupInProof_7) (c N : ℕ) : ∀ D : Fin N → HasDerivAtCondition ℂ, (∀ i, MatrixTranslateIsSymmPhaseCases c (D i)) →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (C : HasDerivAtCondition X) (ξ : X → X →L[ℝ] X) (φ : (Fin N → ℂ) →L[ℝ] X), SmoothSmoothBijContDiffOnData C 30 ξ ∧ NormedAddCommGroupNormedSpace_4 C (bbImpl c N) ∧
      Function.Bijective φ ∧ (∀ z, (∀ i, z i ∈ (D i).U) → φ z ∈ C.U) ∧
      ∀ i d g, addSubmonoidInProof (D i) d g → ∃ f, addSubmonoidInProof C d f ∧ ∀ z, g (z i) = f (φ z) := by
  induction N with
  | zero =>
    intro D _
    refine ⟨Fin 0 → ℂ, inferInstance, inferInstance, inferInstance, ⟨univ, ∅⟩, fun _ => .id ℝ _,
      .id ℝ _, ⟨⟨isOpen_univ, fun _ h => h.elim⟩, fun _ _ => Function.bijective_id, fun _ h => h.elim,
        ⟨_, .mono (Nat.zero_le _) (.const 0), fun _ _ => le_rfl, fun _ => (toFinite _).isCompact⟩,
        fun _ _ ζ hζ => absurd (Subsingleton.elim _ _) hζ⟩, h3, Function.bijective_id,
      fun _ _ => mem_univ _, fun i => i.elim0⟩
  | succ N ih =>
    intro D hD
    obtain ⟨X, i1Impl, i2Impl, i3Impl, C, ξ, φ, hN, hK, hφ, hU, hG⟩ := ih (fun i => D i.succ) fun i => hD i.succ
    refine ⟨X × ℂ, inferInstance, inferInstance, inferInstance, C.inlMemInr (D 0), _,
      (φ.comp (ContinuousLinearMap.pi fun i : Fin N =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ)).prod (.proj 0),
      prodMapGt hN (hD 0).1, (hD 0).2 X C ξ _ (monotoneInProof_74 c N) hN hK, ⟨fun z w h => ?_, fun p => ?_⟩,
      fun z hz => ⟨hU (fun i => z i.succ) fun i => hz i.succ, hz 0⟩, fun i => ?_⟩
    · funext i
      refine Fin.cases (Prod.ext_iff.1 h).2 (fun j => ?_) i
      exact congrFun (hφ.1 (Prod.ext_iff.1 h).1) j
    · obtain ⟨w, hw⟩ := hφ.2 p.1
      exact ⟨Fin.cons p.2 w, Prod.ext hw rfl⟩
    · refine Fin.cases (fun d g hg => ⟨_, addSubmonoidGt_4 hg, fun _ => rfl⟩) (fun j d g hg => ?_) i
      obtain ⟨f, hf, he⟩ := hG j d g hg
      exact ⟨_, addSubmonoidGt_6 hf, fun z => he fun i => z i.succ⟩

end ModularRelationBounds.K.SetOfForallIsOpenIInterOfFiniteTheory

namespace ModularRelationBounds.K

open Set Module FderivProdMkDivImTheory ContDiffFstContinuousInvFunTheory OfIsUnitDetFinrankEqOneIffTheory CompContDiffOnImCLMTheory SetOfForallIsOpenIInterOfFiniteTheory

theorem primrecGtIsOpen (h3 : subgroupInProof_7) (j1Impl : LamAlgebraicNumbersCondition) (j2Impl : NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : IdealCondition) : ContDiffOnCondition_2 := by
  intro N
  obtain ⟨n, D, hn, hD, hcov⟩ := measurableSetLeVolume j2Impl hValuationSubringGtPowerSeries
  choose D' hU hN p1 p2 p3Impl primrecGtPair primrecGt hst using fun i => j1Impl (D i) (hD i)
  have hJImpl : IsOpen (contDiffOnInProof_3 N).U := by
    show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
        (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
  have key : NormedAddCommGroupNormedSpace_4 (contDiffOnInProof_3 N) (fun M => n ^ N * bbImpl 2000 N (6 * M)) := by
    refine mulGt_70 (b := fun M => bbImpl 2000 N (6 * M)) (n ^ N)
      (fun k => {z | ∀ i, z i ∈ (D' (finFunctionFinEquiv.symm k i)).U}) (fun z hz => ?_) fun k => ?_
    · choose f hf using fun i => hcov (z i) (hz i).1 (hz i).2
      refine mem_iUnion.2 ⟨finFunctionFinEquiv f, fun i => ?_⟩
      rw [Equiv.symm_apply_apply, hU]; exact hf i
    · obtain ⟨X, i1Impl, i2Impl, i3Impl, C, ξ, φ, hC, hK, hφ, hm, hG⟩ := towerImpl h3 2000 N
        (fun i => D' (finFunctionFinEquiv.symm k i)) fun i => ⟨hN _, hst _⟩
      refine mulGt_32 φ 6 (by norm_num) hC.smooth (hJImpl.inter ?_) (fun z hz => hm z hz.2) hφ.1.injOn
        (fun z _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hφ⟩) ?_ hK
      · rw [setOf_forall]
        exact isOpen_iInter_of_finite fun i => (hN _).smooth.1.preimage (continuous_apply i)
      · rintro h ⟨i, f, hf, hh⟩
        have hP : AddSubmonoidNormedAddCommGroup (D' (finFunctionFinEquiv.symm k i)) 6 f := by
          rcases hf with rfl | rfl | rfl | rfl | rfl
          exacts [p1 _, p2 _, p3Impl _, primrecGtPair _, primrecGt _]
        rcases hh with rfl | rfl
        · obtain ⟨g, hg, he⟩ := hG i 6 _ ((addSubmonoidIff _ _).1 hP).1
          exact ⟨g, hg, fun z _ => he z⟩
        · obtain ⟨g, hg, he⟩ := hG i 6 _ ((addSubmonoidIff _ _).1 hP).2
          exact ⟨g, hg, fun z _ => he z⟩
  intro M W _ _ _ hM V _ _ _ F hF Z hZImpl
  refine (key M W hM V F hF Z hZImpl).trans (valDual 2000 n N M (by norm_num) (by norm_num) hn ?_)
  have : finrank ℝ (Fin N → ℂ) = N * 2 := by
    rw [Module.finrank_pi_fintype]; simp
  omega

end ModularRelationBounds.K
