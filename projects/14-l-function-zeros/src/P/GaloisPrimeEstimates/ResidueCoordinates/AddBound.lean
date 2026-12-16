module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Lam
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem numberFieldLeCard (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem addBound_222 {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    eventProbability (fun ω => lieLeNorm b (expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ≠ lieLeNorm b (G.X k ω) + G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (expIdentity D G.B₀ × expIdentity D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → expIdentity D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × expIdentity D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have hUe : IsUniformLocal fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω)) := ExportDependsOnTheory.submoduleIndep G.valuationIdentity_2 e
  obtain ⟨hBoundedDegreeIdentity, -, hind⟩ := (indepIff
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω))).2)).mp hUe
  have hF : IsDeterminedBy (fun ω => G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.unpairPair j ω = G.unpairPair j ω' := h2
    show G.icoInProof k * lieLeNorm b (G.unpairPair j ω) = G.icoInProof k * lieLeNorm b (G.unpairPair j ω')
    rw [hR]
  have hDepth_3 : IsUniformLocal (G.X k) := hBoundedDegreeIdentity
  have overIndep_2 : Indep (G.X k) (fun ω => G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.submoduleInProof_18 k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have hComputableGt : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have hOneLeReal_2 : 0 ≤ G.realInProof_12 := by linarith [G.hOneLeReal]
  have hPi : NumberField.house ((G.icoInProof k : 𝓞 L) : L) ≤ G.realInProof_12 ^ (G.n - k) := by
    have := numberFieldLeCard (Finset.Ico k G.n) G.π hOneLeReal_2 G.normLeHeight
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg hOneLeReal_2 _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, univSup_2 b (G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) ≤ ⌊c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (univSup_2 b (lieLeNorm b (G.unpairPair j ω)) : ℝ) ≤ (G.MatrixTraceCondition : ℝ) := by
      exact_mod_cast (univSupLtQ b (G.unpairPair j ω)).le
    calc (univSup_2 b (G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.icoInProof k : 𝓞 L) : L) * univSup_2 b (lieLeNorm b (G.unpairPair j ω)) :=
          G.law.univSupLeNumberField _ _
      _ ≤ c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg hOneLeReal_2 _))
  have hKu : c ^ 4 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ) * (G.u : ℝ) ≤ (G.submoduleInProof_18 k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have integerInProof_15 : (G.submoduleInProof_18 k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [BasisPrimesNeZeroData.submoduleInProof_18, BasisPrimesNeZeroData.u, BasisPrimesNeZeroData.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.realInProof_12 * (G.MatrixTraceCondition : ℝ) ≤ (G.B₀ : ℝ) := G.hRealBound_3
    have valuationAeval : G.realInProof_12 ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.realInProof_12 ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have hsuImpl : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [BasisPrimesNeZeroData.s, BasisPrimesNeZeroData.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [hsuImpl]
      nlinarith
    have hpowImpl : G.realInProof_12 ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ hOneLeReal_2 (valuationAeval.trans hus) m
    rw [integerInProof_15, hm, pow_succ]
    calc c ^ 4 * (G.realInProof_12 ^ m * G.realInProof_12) * (G.MatrixTraceCondition : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.realInProof_12 * (G.MatrixTraceCondition : ℝ)) * (G.realInProof_12 ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right hpowImpl hu.le)
            (mul_nonneg (pow_nonneg hOneLeReal_2 _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (addLeCard_2 b hDepth_3 overIndep_2 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hComputableGt hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.realInProof_12 ^ (G.n - k) * (G.MatrixTraceCondition : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.submoduleInProof_18 k : ℝ) := hKu
    _ = 1 * (G.submoduleInProof_18 k : ℝ) := by ring

end ZeroFreeHalfPlane.Field.BasisLamTheory
