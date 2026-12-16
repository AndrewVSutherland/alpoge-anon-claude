module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace MatrixAlgCondition

theorem measurableCondition_3 {n : ℕ} : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem measurableConditionGtAdd {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨k1Impl, ⟨C, hC⟩, k3, k4⟩ := hb
  refine ⟨fun m => (h1 m).add (k1Impl m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (k3 m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, k4 m hm]

theorem measurableConditionSum {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, MeasurableCondition n (a α)) (α : σ) :
    MeasurableCondition n (l.sum α) := by
  induction l with
  | nil => exact measurableCondition_3
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact measurableConditionGtAdd (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

theorem sumEqFoldr (w : PairMemDomUpperData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, MeasurableCondition n (a α)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n l.sum E = (l.map fun a => w.lNeCard P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.valueEqZero_58 P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, MeasurableCondition n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.addIdentity_18 P hP (hl a (by simp)) (measurableConditionSum l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

theorem sumEqSpan_3 (w : PairMemDomUpperData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, MeasurableCondition n (a i α)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal fun o α => E α o) : w.lNeCard P n (∑ i ∈ s, a i) E = boxSum s fun i => w.lNeCard P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, MeasurableCondition n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, sumEqFoldr w P hP _ hl hE, List.map_map]
  rfl

theorem powBoundInProof_25 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (injRingHom : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel injRingHom]

theorem logBound_129 {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, hSLeSubmoduleCompletion, differentiableOnEqExp, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSPos : (0 : ℝ) < S := by linarith
  have hpowImpl : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans hSLeSubmoduleCompletion
  have hG : 100 ≤ G := by
    have := hpowImpl 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have hDivPosIdentity : 0 ≤ S⁻¹ := inv_nonneg.2 hSPos.le
  refine ⟨hG, ?_, pow_le_one₀ hDivPosIdentity hinv, hpowImpl 3 (by norm_num), pow_le_pow_of_le_one hDivPosIdentity hinv (by norm_num),
    (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hΛ, (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hΛ,
    Real.log_nonneg hG1Impl, differentiableOnEqExp⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hSPos 9) (hpowImpl 9 (by norm_num))

theorem submoduleCondition_15 {m : ℕ} [NeZero m] {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → MixedSampleSpace → ZMod m} {V : σ → MixedSampleSpace → ℤ}
    (h : SubmoduleCondition_2 τ E V) : SubmoduleCondition_2 (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

theorem valueNonneg_29 {S : ℝ} (hS : 0 ≤ S) : 0 ≤ rankLeMinpoly S := pow_nonneg (inv_nonneg.2 hS) _

end MatrixAlgCondition

open MatrixAlgCondition

theorem PairMemDomUpperData.FamilyCondition.add {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ} (ha : lamInProof ω S n a V) (hb : lamInProof ω S n b V)
    (hab : lamInProof ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (heImpl : e' ≤ 1)
    (h : w.FamilyCondition ω S n a V B e) (h' : w.FamilyCondition ω S n b V B' e') :
    w.FamilyCondition ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, hPowEqInvMulCancel, hδ1, hPowEqPowLePowRight_5, hδ2, hMatrix, -, hLogNonneg, hLogBound_40⟩ := logBound_129 hreg
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h
  obtain ⟨y', f', hy', hValueEqZero_26, hFormallyEtaleEqHfe, hf'⟩ := h'
  obtain ⟨z, hz, -, hzmImpl⟩ := isRatLeDist w.bGt ω hG hPowEqInvMulCancel hδ1 hPowEqPowLePowRight_5 hPowEqPowLePowRight_5 hB hB' hMatrix hy hy'
  classical
  have hEx : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hEx P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, SubmoduleCondition_2 (rankLeMinpoly S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hEx P hP).choose_spec
  have frameInProof_2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := powBoundInProof_25 (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P =>
      dist (w.A.reduceFiltration P z) (w.lNeCard P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hzmImpl le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    have hsum : w.lNeCard P n ((a + b) P) (E P) = w.lNeCard P n (a P) (E P) ⊞₂ w.lNeCard P n (b P) (E P) :=
      w.addIdentity_18 P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.A.reduceFiltration P z) (w.lNeCard P n (a P) (E P) ⊞₂ w.lNeCard P n (b P) (E P))
        ≤ dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P y') +
            dist (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P y') (w.lNeCard P n (a P) (E P) ⊞₂ w.lNeCard P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((RadialMetricAction.distBound _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, hAlgebraMapEqNotLt, hg⟩ := w.oneDivLeOneDivOfLeSqrtLog hreg hab hz hR E
    (fun P hP => submoduleCondition_15 (valueNonneg_29 hS0) (hE P hP)) (fun P => add_nonneg (rEqZero P) (hValueEqZero_26 P))
    (by linarith) hgeImpl aevalInProof_80
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, hAlgebraMapEqNotLt, hg⟩
  have hPowBound_74 := powBoundInProof_25 (C := 3 * 10 ^ 4) hS (k := 4) (m := 30) (by norm_num) (by norm_num)
  have hmul : 10 ^ 4 * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 ^ 4 * (3 * S ^ 3) * S :=
    mul_le_mul (by linarith) hLogBound_40 hLogNonneg (by positivity)
  have hring : 10 ^ 4 * (3 * S ^ 3) * S = 3 * 10 ^ 4 * S ^ 4 := by ring
  linarith

theorem PairMemDomUpperData.FamilyCondition.smul {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ} (ha : lamInProof ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : lamInProof ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.FamilyCondition ω S n a V B e) :
    w.FamilyCondition ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h
  classical
  have hEx : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hEx P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, SubmoduleCondition_2 (rankLeMinpoly S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hEx P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := powBoundInProof_25 (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have hring : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P =>
      dist (w.A.reduceFiltration P (c • y)) (w.lNeCard P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.arithmeticInProof_4 ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    rw [ArithmeticGaussianGeometry.resIdentity, show (c • a) P = c • a P from rfl,
      w.coreIdentityConeEq P h7 (ha.2.2 P hP).1 c (hE P hP).1, RadialMetricAction.distIdentity]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.oneDivLeOneDivOfLeSqrtLog hreg hca (hy.smul w.bGt c) hR E (fun P hP => submoduleCondition_15 (valueNonneg_29 hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (rEqZero P)) (by linarith) hgeImpl aevalInProof_80

theorem PairMemDomUpperData.FamilyCondition.smulMono_2 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 0 ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, MeasurableCondition n (a P α)) {V : σ → MixedSampleSpace → ℤ} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.FamilyCondition ω S n a V B e) :
    w.FamilyCondition ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul w.bGt c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (rEqZero P), ?_,
    fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [ArithmeticGaussianGeometry.resIdentity, show (c • a) P = c • a P from rfl, w.coreIdentityConeEq P (ω.naturalInProof P hP) (ha P hP) c hE.1,
      RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem PairMemDomUpperData.FamilyCondition.mprInProof {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ}
    (ha : ∀ i ∈ s, lamInProof ω S n (a i) V) (hsum : lamInProof ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.FamilyCondition ω S n (a i) V (B i) (e i)) :
    w.FamilyCondition ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, hPowEqInvMulCancel, hδ1, hPowEqPowLePowRight_5, hδ2, -, hLogBound_117, hLogNonneg, hLogBound_40⟩ := logBound_129 hreg
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hSLeSubmoduleCompletion : S ≤ G := by
    have := hPowEqPowLePowRight_5
    have h1 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  classical
  simp only [PairMemDomUpperData.FamilyCondition, PairMemDomUpperData.PrimesIsRatCondition] at h
  choose! y f hy rEqZero hfe hf using h
  obtain ⟨z, hz, -, hzmImpl⟩ := isRatLeDist_2 w.bGt ω hG hPowEqInvMulCancel hδ1 s (hs.trans hSLeSubmoduleCompletion) (R := fun _ => S ^ 3) hy
    (fun _ _ => hPowEqPowLePowRight_5) hB hLogBound_117
  have hEx : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hEx P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, SubmoduleCondition_2 (rankLeMinpoly S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hEx P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hCardEqStabilizer : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have mvPolynomialInProof_11 : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have hring : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have hPowEqOneLePow_29 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := powBoundInProof_25 (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [hCardEqStabilizer]
    linarith
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P =>
      dist (w.A.reduceFiltration P z) (w.lNeCard P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hzmImpl le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    rw [Finset.sum_apply, sumEqSpan_3 w P h7 s (fun i => a i P) (fun i hi => ((ha i hi).2.2 P hP).1)
      (hE P hP).1]
    calc dist (w.A.reduceFiltration P z) (boxSum s fun i => w.lNeCard P n (a i P) (E P))
        ≤ dist (w.A.reduceFiltration P z) (boxSum s fun i => w.A.reduceFiltration P (y i)) +
            dist (boxSum s fun i => w.A.reduceFiltration P (y i)) (boxSum s fun i => w.lNeCard P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((distBound_7 s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have uniformPoints : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, hAlgebraMapEqNotLt, hg⟩ := w.oneDivLeOneDivOfLeSqrtLog hreg hsum hz hR E
    (fun P hP => submoduleCondition_15 (valueNonneg_29 hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => rEqZero i hi P)
    uniformPoints hgeImpl aevalInProof_80
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, hAlgebraMapEqNotLt, hg⟩
  have hPowBound_74 := powBoundInProof_25 (C := 4 * 10 ^ 5) hS (k := 6) (m := 30) (by norm_num) (by norm_num)
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [hCardEqStabilizer]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have hmul : 2 * 10 ^ 5 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤ 2 * 10 ^ 5 * (S * (2 * S ^ 4)) * S := by
    have : 2 * 10 ^ 5 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) = 2 * 10 ^ 5 * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by
      ring
    rw [this]
    exact mul_le_mul (by linarith) hLogBound_40 hLogNonneg (by positivity)
  have hring : 2 * 10 ^ 5 * (S * (2 * S ^ 4)) * S = 4 * 10 ^ 5 * S ^ 6 := by ring
  linarith
end ZeroFreeHalfPlane
