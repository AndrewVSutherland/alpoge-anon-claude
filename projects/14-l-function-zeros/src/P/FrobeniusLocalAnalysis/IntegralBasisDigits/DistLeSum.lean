module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ValuationPrimesBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.HIIndep
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.ToExtSuffixConsTheory.IsGaloisSuffixConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

theorem foldrEqFilter_2 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ν : Type} (D : ν → Prop)
    [DecidablePred D] (y : ν → X) (l : List ν) :
    (l.map fun i => (if D i then (1 : ℝ≥0) else 0) • y i).foldr (· ⊞₂ ·) 0 =
      ((l.filter fun i => decide (D i)).map y).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_pos (by simpa using hi), List.map_cons,
        List.foldr_cons, if_pos hi, one_smul, ih]
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_neg (by simpa using hi), if_neg hi,
        RadialMetricAction.valueEqZero_3, RadialMetricAction.xIdentity, ih]

theorem filterEqM {ν : Type} [DecidableEq ν] {l m : List ν} (hl : l.Nodup) (hm : m <:+ l) :
    (l.filter fun i => decide (i ∈ m)) = m := by
  obtain ⟨pre, rfl⟩ := hm
  have hd := List.disjoint_of_nodup_append hl
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun a ha => by simpa using fun h' => hd ha h'),
    List.filter_eq_self.2 (fun a ha => by simpa using ha), List.nil_append]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem univStrictBound_4 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      E.LocalResolutionDataCondition X → ∀ (i : ν) (l : List ν), (i :: l) <:+ (Finset.univ : Finset ν).toList →
      (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i), E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ∈ neZeroSubmodule E.ℛ E.g ∧
      E.valuationPrimes ((l.map fun j => E.ℛ.fractionRingAlgebraMap (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) ∧
      OrderDualCondition E.w.toExt {E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)} {(l.map fun j => E.ℛ.fractionRingAlgebraMap (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0} ∧
      conePairing (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ((l.map fun j => E.ℛ.fractionRingAlgebraMap (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) = 0 := by
  intro κ
  obtain ⟨c, hc⟩ := valuationPrimesBound (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard elimSym_2 hJImpl i l hsuf => ?_⟩
  set y : ν → E.w.W.M.F := fun j => E.ℛ.fractionRingAlgebraMap (a j) (q j) (X j) with hy
  have hU : ∀ j, IsUniformLocal (X j) := (iffCardSubmoduleIndep (E := X)).1 hJImpl |>.1
  have primeFactorsInProof_6 : ∀ j, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a j) := fun j =>
    ⟨(elimSym_2 j).1, (elimSym_2 j).2.1, E.g, E.logBound, E.hMulLeB, (elimSym_2 j).2.2.2.1⟩
  have hfix : ∀ j, IsFixedByStabilizer (X j) (y j) := fun j => E.ℛ.fix (X j) (primeFactorsInProof_6 j) (elimSym_2 j).2.2.2.2 (hU j)
  have hRootEqBy : (i :: l).Nodup := (Finset.nodup_toList _).sublist hsuf.sublist
  have hilImpl : i ∉ l := (List.nodup_cons.1 hRootEqBy).1
  have hl : l <:+ (Finset.univ : Finset ν).toList := (List.suffix_cons i l).trans hsuf
  have hFilterIdentity_2 : (l.map y).foldr (· ⊞₂ ·) 0 = boxSum Finset.univ fun j => (if j ∈ l then (1 : ℝ≥0) else 0) • y j := by
    unfold boxSum
    refine Eq.symm ((foldrEqFilter_2 (fun j => j ∈ l) y _).trans ?_)
    beta_reduce
    rw [filterEqM (Finset.nodup_toList _) hl]
  have hE0 : ∀ f : Empty → E.w.W.M.F, boxSum Finset.univ f = 0 := fun f => by
    simp [boxSum]
  have ht := hc E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim)
    (fun j => if j ∈ l then 1 else 0) (fun _ => 0) hcard
    (by simpa using pow_nonneg (by linarith [E.hZBound] : (0 : ℝ) ≤ E.Z) κ) elimSym_2 hU (fun j => j.elim)
    (fun j => j.elim) (fun j => by split_ifs <;> simp) (fun j => j.elim)
  rw [hE0, boxEqTop, ← hFilterIdentity_2] at ht
  let T' : MixedSampleSpace → ∀ z : {z // z ≠ i}, expIdentity E.w.D (q z.1) := fun ω z => X z.1 ω
  have sigmaInProof_5 : IsUniformLocal (pairVariables (X i) T') :=
    ExportDependsOnTheory.submoduleIndep hJImpl (Equiv.piSplitAt i (fun z => expIdentity E.w.D (q z)))
  have hSubmoduleMatrixEqBy_8 : ∀ l' : List ν, (∀ j ∈ l', j ≠ i) → IsFixedByStabilizer T' ((l'.map y).foldr (· ⊞₂ ·) 0) := by
    intro l' hl'
    induction l' with
    | nil => exact (submoduleMatrixIsClosed T').1.zero
    | cons j l' ih =>
      have hj : j ≠ i := hl' j (by simp)
      exact (submoduleMatrixIsClosed T').1.box _ (IsFixedByStabilizer.mono (hfix j) (fun ω ω' h => congrFun h ⟨j, hj⟩)) _
        (ih fun k hk => hl' k (by simp [hk]))
  have hap : OrderDualCondition E.w.toExt {y i} {(l.map y).foldr (· ⊞₂ ·) 0} :=
    LamDenseIsDenseLamData.hIIndep sigmaInProof_5 (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfix i)
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        exact hSubmoduleMatrixEqBy_8 l fun j hj hji => hilImpl (hji ▸ hj))
  refine ⟨⟨m, q i, inferInstance, a i, a i, X i, (elimSym_2 i).1, (elimSym_2 i).2.1, (elimSym_2 i).2.2.2.1, (elimSym_2 i).2.2.2.1,
    (elimSym_2 i).2.2.2.2, hU i, rfl⟩, ht, hap, ?_⟩
  obtain ⟨g, I, I', hd, hA, hB⟩ := hap
  have h1 := LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory.matrixEqZero_41 (h := E.w.toExt) hd (g • y i)
    ⟨(E.ℛ.topInProof_2 (X i) (primeFactorsInProof_6 i) (elimSym_2 i).2.2.2.2 (hU i)).g g, hA _ (Set.mem_singleton _)⟩
    (g • (l.map y).foldr (· ⊞₂ ·) 0) (hB _ (Set.mem_singleton _))
  rwa [matrixIdentity_11] at h1

end ArtinLSeries.ToExtSuffixConsTheory.IsGaloisSuffixConsTheory

namespace ArtinLSeries.ToExtSuffixConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLePow_13 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      E.LocalResolutionDataCondition X →
      dist (E.S.polynomialIdentity (E.spanUniv a q X)) (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := IsGaloisSuffixConsTheory.univStrictBound_4 (L := L) κ
  refine ⟨max c₁ (2 * (κ + k + 1)), fun E hE ν _ _ m a q _ X hcard elimSym_2 hJImpl => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, hTendstoIdentity_7⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.fractionRingAlgebraMap (a j) (q j) (X j) with hy
  set e : ℝ := 2 * (E.Z ^ (κ + k + 1))⁻¹ with he
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ e := by positivity
  have hstepImpl : 2 * (E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹) ≤ e ^ 2 := by
    have hc0 : max c₁ (2 * (κ + k + 1)) ≠ 0 := by
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hγ : E.γ ≤ E.sc.T⁻¹ := hTendstoIdentity_7.trans (inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof hc0))
    have updateInProof_20 : E.Z ^ ((κ + k + 1) * 2) ≤ E.sc.T := by
      refine le_trans (pow_le_pow_right₀ hZ1 ?_) hZT
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hTT : E.sc.T * (E.sc.T ^ 2)⁻¹ = E.sc.T⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hT0Impl.ne', one_mul]
    have hTi : E.sc.T⁻¹ ≤ (E.Z ^ ((κ + k + 1) * 2))⁻¹ := inv_anti₀ (by positivity) updateInProof_20
    rw [hTT, he, mul_pow, inv_pow, ← pow_mul]
    linarith
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      dist (E.S.polynomialIdentity ((l.map y).foldr (· ⊞₂ ·) 0)) ((l.map fun j => E.S.polynomialIdentity (y j)).foldr (· ⊞₂ ·) 0) ≤
        l.length * e := by
    intro l hl
    induction l with
    | nil =>
      have h0 := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S 0
      simp only [List.map_nil, List.foldr_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
      unfold radius at h0
      rw [h0, dist_self]
    | cons i l ih =>
      obtain ⟨pairInProof_27, depCondition_7, hap, hip⟩ := hc₁ E hCoeffMemExpBound m a q X hcard elimSym_2 hJImpl i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      set S := (l.map y).foldr (· ⊞₂ ·) 0 with hS
      set R := (l.map fun j => E.S.polynomialIdentity (y j)).foldr (· ⊞₂ ·) 0 with hR
      have hYIdentity_2 : conePairing (E.S.polynomialIdentity (y i)) (E.S.polynomialIdentity S) ≤ E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹ :=
        E.indep.supportIdentity (y i) (y i) pairInProof_27 S depCondition_7.1 hap ((E.sc.T ^ 2)⁻¹) (by positivity) depCondition_7.2
      have hsq := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S (y i) S
      rw [hip, sub_zero] at hsq
      have hd1Impl : dist (E.S.polynomialIdentity (y i ⊞₂ S)) (E.S.polynomialIdentity (y i) ⊞₂ E.S.polynomialIdentity S) ≤ e :=
        (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1 (by linarith)
      have hd2Impl := distBound (E.S.polynomialIdentity (y i)) (E.S.polynomialIdentity S) (E.S.polynomialIdentity (y i)) R
      rw [dist_self, zero_add] at hd2Impl
      show dist (E.S.polynomialIdentity (y i ⊞₂ S)) (E.S.polynomialIdentity (y i) ⊞₂ R) ≤ ((i :: l).length : ℝ) * e
      calc dist (E.S.polynomialIdentity (y i ⊞₂ S)) (E.S.polynomialIdentity (y i) ⊞₂ R)
          ≤ dist (E.S.polynomialIdentity (y i ⊞₂ S)) (E.S.polynomialIdentity (y i) ⊞₂ E.S.polynomialIdentity S) +
            dist (E.S.polynomialIdentity (y i) ⊞₂ E.S.polynomialIdentity S) (E.S.polynomialIdentity (y i) ⊞₂ R) := dist_triangle _ _ _
        _ ≤ e + l.length * e := by linarith
        _ = ((i :: l).length : ℝ) * e := by rw [List.length_cons]; push_cast; ring
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at hfin
  refine hfin.trans ?_
  have hPowEqPowAdd : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := by positivity
  have h2 : 2 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZ0]; linarith [E.hZBound]
  calc (Fintype.card ν : ℝ) * e ≤ E.Z ^ κ * e := mul_le_mul_of_nonneg_right hcard he0
    _ = (E.Z ^ k)⁻¹ * (2 * E.Z⁻¹) := by
        rw [he, show κ + k + 1 = κ + k + 1 from rfl, pow_succ, pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := by nlinarith

theorem distLeSum_3 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      E.LocalResolutionDataCondition X → ∀ n : E.S.X, E.S.integralIdentity n = 0 → dist n L2Point.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.spanUniv a q X) n := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := IsGaloisSuffixConsTheory.univStrictBound_4 (L := L) κ
  refine ⟨max c₁ (κ + k + 1), fun E hE ν _ _ m a q _ X hcard elimSym_2 hJImpl n hn hno => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, hTendstoIdentity_7⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.fractionRingAlgebraMap (a j) (q j) (X j) with hy
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      (l.map fun j => E.S.b (y j) n).sum - l.length * ((E.A : ℝ) * E.γ) ≤
        E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n := by
    intro l hl
    induction l with
    | nil =>
      have h0 := E.S.surjectiveIffValuation.natAbsEqMul 0 0 (0 : E.w.W.M.F) n
      rw [RadialMetricAction.valueEqZero_10, L2Filtration.natAbsEqX, NNReal.coe_zero, zero_mul] at h0
      simp only [List.map_nil, List.sum_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, sub_zero,
        List.foldr_nil]
      exact h0.ge
    | cons i l ih =>
      obtain ⟨pairInProof_27, depCondition_7, hap, -⟩ := hc₁ E hCoeffMemExpBound m a q X hcard elimSym_2 hJImpl i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      have hsup : E.S.b (y i) n + E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n - (E.A : ℝ) * E.γ ≤
          E.S.b (y i ⊞₂ (l.map y).foldr (· ⊞₂ ·) 0) n :=
        E.indep.sup (y i) (y i) pairInProof_27 _ depCondition_7.1 hap n hn hno
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  have hsum : ((Finset.univ : Finset ν).toList.map fun j => E.S.b (y j) n).sum = ∑ i, E.S.b (y i) n :=
    Finset.sum_map_toList _ _
  rw [hlen, hsum] at hfin
  have hγ : E.γ ≤ (E.Z ^ (κ + k))⁻¹ := by
    refine hTendstoIdentity_7.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (κ + k) ≤ E.Z ^ max c₁ (κ + k + 1) :=
          pow_le_pow_right₀ hZ1 (by have := le_max_right c₁ (κ + k + 1); omega)
      _ ≤ E.sc.T := hZT
      _ ≤ E.sc.T ^ max c₁ (κ + k + 1) :=
          le_self_pow₀ coefficientNormInProof (by have := le_max_right c₁ (κ + k + 1); omega)
  have hcg : (Fintype.card ν : ℝ) * E.γ ≤ (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * E.γ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
          mul_le_mul hcard hγ E.hValuePos_13.le (by positivity)
      _ = (E.Z ^ k)⁻¹ := by rw [pow_add]; field_simp
  have hA0Impl : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have hErrBound : (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.A * (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) = E.A * ((Fintype.card ν : ℝ) * E.γ) := by ring
      _ ≤ E.A * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hcg hA0Impl
  refine le_trans ?_ hfin
  linarith

end ArtinLSeries.ToExtSuffixConsTheory

end
