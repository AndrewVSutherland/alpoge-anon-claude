import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

open scoped NNReal
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
open Arithmetic.E.LeFloorIffPrimesTheory (subringMembership leCeilPrimes PrimesResLargeErrData)
open ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition (cardFactorialLinearIndependent)

theorem existsLam_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ} (h : LamCondition_5 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, ResidueGeometry.window η l ⊆ PrimePowerModules.windowRange p)
    (card : Λ.card * ResidueGeometry.windowMass η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, ResidueGeometry.hiEnd η l ≤ lam) :
    ∃ (ζ' : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n),
      PrimeNeZeroLamSideData η Λ lam ζ' (tendstoGtElimDistinct 𝒥) ∧ ModFibreTransportBotData ζ' ξ (zetaInProof η Λ) lam := by
  obtain ⟨ζ', ξ, lamInProof_3, cont, isOpenMemTarget⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨lamInProof_3, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((isOpenMemTarget E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem ModFibreTransportBotData.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : BotStepLinesCases W n} {ξ finiteIndexInProof : SubmoduleZModCarrier W n} (h : ModFibreTransportBotData ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @finiteIndexInProof = @ξ) : ModFibreTransportBotData ζ' finiteIndexInProof κ lam := by
  subst hζ hξ
  exact h

theorem primesRes_2 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * subringMembership t < 1 - θ)
    (range : t ^ b ≤ J) (hJImpl : 2 ≤ J)
    (matrixNeZero : Arithmetic.ScaleRegime.resLog d (fun p _ _ _ 𝒥 => LamCondition_5 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, SubmoduleZModCarrier (p := P) (A.res P) n),
      PrimesResLargeErrData d b C J t (cardFactorialLinearIndependent θ (subringMembership t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrimeNeZeroLamSideData (subringMembership t) (cardFactorialLinearIndependent θ (subringMembership t) (t ^ b)) (leCeilPrimes b t) (ζ' P) (ζ P) ∧
        ModFibreTransportBotData (ζ' P) (ξ P) (zetaInProof (subringMembership t) (cardFactorialLinearIndependent θ (subringMembership t) (t ^ b))) (leCeilPrimes b t) := by
  set Λ := cardFactorialLinearIndependent θ (subringMembership t) (t ^ b)
  obtain ⟨hη, existsCongr⟩ := Arithmetic.E.LeFloorIffPrimesTheory.valueNonneg_19 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := BoundedDegreeCondition.memImagePosMem h0 h1 hη existsCongr hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matrixNeZero Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (BoundedDegreeCondition.hlMemImageMem h0 hη existsCongr hL)
  have hlowImpl : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have hAddBound_17 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let StepCondition (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hComapSubmoduleIdentity_2 hcont using fun (P : Nat.Primes) (h : StepCondition P) =>
    existsLam_3 (hKN P h.1 h.2).2 hη.le (nonemptyIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowIooSubsetIooSubset h0 h1 hη existsCongr hlowImpl (hAddBound_17.trans h.1)) (cardBound_21 h0 h1 hη existsCongr)
      (lam := leCeilPrimes b t) fun l hl => (hmem l hl).2.trans Arithmetic.E.LeFloorIffPrimesTheory.logBound_17
  refine ⟨fun P => if h : StepCondition P then tendstoGtElimDistinct (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : StepCondition P then ζ' P h else fun _ _ => 0,
    fun P => if h : StepCondition P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (BoundedDegreeCondition.cardBound_16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [subringMembership, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (hComapSubmoduleIdentity_2 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end Arithmetic.AllDegreesForm
