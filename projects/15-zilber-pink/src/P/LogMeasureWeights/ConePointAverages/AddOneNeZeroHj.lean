module
public import P.ResidueConePoints.TransvectionCones.SubmoduleGtSpan

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.Order
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ResidueGeometry.LevelLift

variable {p : ℕ} [Fact p.Prime]

def maxInProof_29 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (ZeroFreeHalfPlane.aevalEqRange p (a 0) μ) (ZeroFreeHalfPlane.aevalEqRange p (c 0) μ) else ZeroFreeHalfPlane.aevalEqRange p (a (j - 1)) μ

def maxInProof_34 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  MinDefCoeMaxTheory.minMax_4 (maxInProof_29 p a c (j + 1) μ) (maxInProof_29 p a c j μ) (maxInProof_29 p c a (j' + 1) μ) (maxInProof_29 p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem mulIdentity_65 (f : ℝ → ℝ≥0) (μ : ℝ) : ZeroFreeHalfPlane.aevalEqRange p f μ = if μ ∈ windowRange p then f μ else 0 := by
  simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply]

theorem antitoneGt_4 (ha : MeasurableCondition n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem antitoneGtMax (ha : MeasurableCondition n a) (μ : ℝ) : Antitone fun j => maxInProof_29 p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [maxInProof_29, le_max_left]
  · simp only [maxInProof_29, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mulIdentity_65]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem maxEqZero (ha : MeasurableCondition n a) (μ : ℝ) : maxInProof_29 p a c (n + 1) μ = 0 := by
  simp [maxInProof_29, ha.2.2.2 n le_rfl, mulIdentity_65]

theorem maxIdentity_19 (μ : ℝ) : maxInProof_29 p a c 0 μ = maxInProof_29 p c a 0 μ := by
  simp [maxInProof_29, max_comm]

theorem addEqRange_4 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (m : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), maxInProof_34 p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [maxInProof_34]
  rw [MinDefCoeMaxTheory.rangeEqAdd_5 (antitoneGtMax ha μ) (antitoneGtMax hc μ) (maxIdentity_19 μ) (maxEqZero hc μ)]
  simp only [maxInProof_29, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mulIdentity_65, Pi.sub_apply]
  split_ifs <;> simp

theorem addEqRange_6 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (m' : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), maxInProof_34 p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [maxInProof_34]
  rw [MinDefCoeMaxTheory.rangeEqAdd_7 (antitoneGtMax ha μ) (antitoneGtMax hc μ) (maxIdentity_19 μ) (maxEqZero ha μ)]
  simp only [maxInProof_29, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mulIdentity_65, Pi.sub_apply]
  split_ifs <;> simp

theorem maxEqZero_4 (ha : MeasurableCondition n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ windowRange p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (hjj : j' + i < j) : maxInProof_34 p a c j j' = 0 := by
  funext μ
  apply MinDefCoeMaxTheory.minMaxEqZero
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [maxInProof_29, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mulIdentity_65]
  split_ifs with hμ
  · exact (antitoneGt_4 ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem measurableGt {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (ZeroFreeHalfPlane.aevalEqRange p f) :=
  hf.indicator (by unfold windowRange; exact measurableSet_Ioo)

theorem leRflZeroMulLe (f : ℝ → ℝ≥0) (μ : ℝ) : ZeroFreeHalfPlane.aevalEqRange p f μ ≤ f μ := by
  rw [mulIdentity_65]; split_ifs <;> simp

theorem measurableMax (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (j : ℕ) :
    Measurable (maxInProof_29 p a c j) := by
  rcases j with _ | j
  · unfold maxInProof_29
    simp only [↓reduceIte]
    exact (measurableGt (ha.1 0)).max (measurableGt (hc.1 0))
  · unfold maxInProof_29
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact measurableGt (ha.1 _)

theorem filterMax (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (j j' : ℕ) : IsWindowRangeWeight p (maxInProof_34 p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((measurableMax ha hc j).min (measurableMax hc ha j')).sub
      ((measurableMax ha hc (j + 1)).max (measurableMax hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc maxInProof_34 p a c j j' μ ≤ maxInProof_29 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ maxInProof_29 p a c 0 μ := antitoneGtMax ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [maxInProof_29, if_true]
        exact max_le_max ((leRflZeroMulLe _ μ).trans (hA 0 μ)) ((leRflZeroMulLe _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [maxInProof_34, maxInProof_29, mulIdentity_65, hμ, MinDefCoeMaxTheory.minMax_4]

section ValuationFilterCondition
variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

theorem valueEqZero_761 {j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : S.G 0 n j E = 0 := by
  have h := S.powIdentity_10 (IsWindowRangeWeight.aevalIff (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, RadialMetricAction.zero_smul']

theorem submoduleZMod_77 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ windowRange p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (spanRange S n a) (spanRange S n c) := by
  have hγ : ∀ j j', IsWindowRangeWeight p (maxInProof_34 p a c j j') := filterMax ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), IsWindowRangeWeight p γ → l ≤ n → ∀ E : MixedSampleSpace → ZMod (p ^ n),
      Cone (S.rangeEqTop n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine IsDenseHjTheory.LeShift.congr (submoduleGtSpan S (Finset.range (n + 1))
    (x := fun j E => boxSum (Finset.range (n + 1)) fun j' => S.G (maxInProof_34 p a c j j') n j E)
    (y := fun j E => boxSum (Finset.range (n + 1)) fun j' => S.G (maxInProof_34 p a c j j') n j' E)
    (fun j hj E hE => spanMemK (S.coneMatrixCondition hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => spanMemK (S.coneMatrixCondition hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => submoduleGtSpan S (Finset.range (n + 1)) (x := fun j' => S.G (maxInProof_34 p a c j j') n j)
      (y := fun j' => S.G (maxInProof_34 p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases hjj : j ≤ j' + i
    · exact (S.sh (maxInProof_34 p a c j j') n j j' i (hγ j j') (by omega) (by omega) hjj).mul χ
    · rw [maxEqZero_4 ha h (by omega)]
      intro E E' hE
      rw [valueEqZero_761 S (by omega) (IsDenseHjTheory.addGt_4 hE _).computableGt, valueEqZero_761 S (by omega) hE.computableGt,
        valueEqZero_761 S (by omega) hE.snd]
  · intro E hE
    have hK := (S.coneMatrixCondition hE).1
    rw [spanIdentity_25 hK (g := fun j => boxSum (Finset.range (n + 1)) fun j' => S.G (maxInProof_34 p a c j j') n j E) n
      fun j hj => spanMemK hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [LevelLift.spanEqZero_4 (s := Finset.range (n + 1)) (u := fun j' => S.G (maxInProof_34 p a c 0 j') n 0 E)
      fun j' _ => S.valueEqZero_21 (hγ _ _) hE, xIdentity]
    unfold spanRange
    refine ResidueGeometry.spanIdentity fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [addEqRange_4 ha hc m, S.sumEqSpan (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.coneMatrixCondition hE).1
    rw [spanIdentity_48 hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (maxInProof_34 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [spanIdentity_25 hK (g := fun j' => boxSum (Finset.range (n + 1)) fun j => S.G (maxInProof_34 p a c j j') n j' E) n
      fun j' hj' => spanMemK hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [LevelLift.spanEqZero_4 (s := Finset.range (n + 1)) (u := fun j => S.G (maxInProof_34 p a c j 0) n 0 E)
      fun j _ => S.valueEqZero_21 (hγ _ _) hE, xIdentity]
    unfold spanRange
    refine ResidueGeometry.spanIdentity fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [addEqRange_6 ha hc m, S.sumEqSpan (fun j _ => hγ _ _) (by omega) hE]

end ValuationFilterCondition

end ZeroFreeHalfPlane.Cone.Order
