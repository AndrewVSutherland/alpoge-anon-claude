module
public import P.GaloisReductionEstimates.EquivariantFamilies.FamZMod
public import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SubmoduleCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {κ m N : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]

omit [∀ i, NeZero (Q i)] in
private theorem lastBound_3 {ρ : ℝ} (hρ : 1 ≤ ρ) (hF : UnivFilterCondition_2 ρ Q) (j : Fin (m + 1)) :
    (Q (Fin.last m) : ℝ) ≤ Q j := by
  by_cases hj : j = Fin.last m
  · rw [hj]
  · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
    have h := hF j
    have hmem : Fin.last m ∈ Finset.univ.filter (fun l : Fin (m + 1) => j < l) := by simp [hlt]
    have hsingle := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
      ((l : ℕ).choose j : ℝ) * 3 ^ ((l : ℕ) - j) * Q l * ρ)
      (fun l _ => by positivity) hmem
    have h1 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by exact_mod_cast hlt.le)
    have h2 : (1 : ℝ) ≤ 3 ^ ((Fin.last m : ℕ) - j) := one_le_pow₀ (by norm_num)
    have hAevalGtElim : (0 : ℝ) ≤ Q (Fin.last m) := by positivity
    have : (Q (Fin.last m) : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) *
        Q (Fin.last m) * ρ := by
      have h12 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) := by nlinarith
      have h3 := le_mul_of_one_le_left hAevalGtElim h12
      have h4 : ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) ≤
          ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) * ρ :=
        le_mul_of_one_le_right (by positivity) hρ
      linarith
    linarith

private theorem aevalIdentityEqUniv (a : ℤ) (Z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    aevalIdentity_6 a Z i = Z i + ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℤ) * a ^ ((l : ℕ) - i) * Z l := by
  classical
  simp only [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  congr 1
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl'
    have hNeInProof := (Finset.mem_erase.1 hl).1
    have hlt : (l : ℕ) < i := lt_of_le_of_ne (by exact_mod_cast hl') (fun h => hNeInProof (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

omit [∀ i, NeZero (Q i)] in
private theorem aevalIdentityLeMul {ρ qInProof : ℝ} (hρ : 1 ≤ ρ) (hF : UnivFilterCondition_2 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (Z : Fin (m + 1) → ℤ) (hZImpl : ∀ l, |(Z l : ℝ)| ≤ qInProof) (hb : |(b : ℝ)| * qInProof * ρ ≤ Q (Fin.last m))
    (i : Fin (m + 1)) : |((b * aevalIdentity_6 a Z i : ℤ) : ℝ)| ≤ 2 * Q i / ρ := by
  have kInProof : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hR0Impl : 0 ≤ qInProof := le_trans (abs_nonneg _) (hZImpl 0)
  have finiteIndexInProof_16 : ∀ l, |(b : ℝ)| * qInProof ≤ Q l / ρ := fun l => by
    rw [le_div_iff₀ kInProof]; exact hb.trans (lastBound_3 hρ hF l)
  have hMulEqMulNonneg_61 : 0 ≤ |(b : ℝ)| * qInProof := mul_nonneg (abs_nonneg _) hR0Impl
  set s := Finset.univ.filter (fun l : Fin (m + 1) => i < l) with hs
  have hsum := hF i
  rw [aevalIdentityEqUniv]
  push_cast
  rw [abs_mul]
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have htermImpl : ∀ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by
    intro l _
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |(a : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) :=
      pow_le_pow_left₀ (abs_nonneg _) (ha'.trans (by norm_num)) _
    have h2 : |(b : ℝ)| * |(Z l : ℝ)| ≤ Q l / ρ :=
      (mul_le_mul_of_nonneg_left (hZImpl l) (abs_nonneg _)).trans (finiteIndexInProof_16 l)
    have hc0 : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) := by positivity
    calc |(b : ℝ)| * (((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * |(Z l : ℝ)|)
        = ((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * (|(b : ℝ)| * |(Z l : ℝ)|) := by ring
      _ ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (Q l / ρ) := by
        gcongr
      _ = ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by ring
  have hS : |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      Q i / ρ := by
    calc |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
        ≤ |(b : ℝ)| * ∑ l ∈ s, |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := Finset.sum_le_sum htermImpl
      _ = (∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * ρ) / ρ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ Q i / ρ ^ 2 := by gcongr
      _ ≤ Q i / ρ := by
          gcongr
          · exact le_self_pow₀ hρ (by norm_num)
  have hI : |(b : ℝ)| * |(Z i : ℝ)| ≤ Q i / ρ := (mul_le_mul_of_nonneg_left (hZImpl i) (abs_nonneg _)).trans (finiteIndexInProof_16 i)
  calc |(b : ℝ)| * |(Z i : ℝ) + ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
      ≤ |(b : ℝ)| * (|(Z i : ℝ)| + |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ Q i / ρ + Q i / ρ := by rw [mul_add]; exact add_le_add hI hS
    _ = 2 * Q i / ρ := by ring

theorem submoduleMatrix_119 [NeZero N] {ρ qInProof : ℝ} (hρ : 1 ≤ ρ) (hF : UnivFilterCondition_2 ρ Q) (b : ℤ)
    (hT : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hb : |(b : ℝ)| * qInProof * ρ ≤ Q (Fin.last m))
    (A : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (modInProof : IsUniformLocal (pairVariables A X)) (α : matrixInProof_2 κ m) :
    eventProbability (fun o => lieLeNorm (fun o => matrixZMod_12 (A o) α +
             ((b * matrixInProof_47 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ZMod (Q (Fin.rev α.2)))) o ≠
      b * matrixInProof_47 𝓔 N (X o) (α.1, Fin.rev α.2) + lieLeNorm (fun o => matrixZMod_12 (A o) α) o) ≤ 1 / ρ := by
  obtain ⟨hA, -, hIndepIff_5⟩ := indepIff.1 modInProof
  have kInProof : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hY : IsUniformLocal (fun o => A o (α.1, Fin.rev α.2)) :=
    ((iffCardSubmoduleIndep (E := fun β o => A o β)).1 hA).1 (α.1, Fin.rev α.2)
  have hI : Indep (fun o => A o (α.1, Fin.rev α.2)) (fun o => b * matrixInProof_47 𝓔 N (X o) (α.1, Fin.rev α.2)) :=
    hIndepIff_5.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * matrixInProof_47 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ |(b : ℝ)| * qInProof := by
    intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
  have hw := submoduleZModLePow hY hI hV
  have hQPos : (0 : ℝ) < Q (Fin.rev α.2) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ := lastBound_3 hρ hF (Fin.rev α.2)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [lieLeNorm, mvPolynomialPolynomial_2, matrixZMod_12, add_comm]
  · rw [div_le_div_iff₀ hQPos kInProof, one_mul]
    linarith

theorem submoduleMatrix_128 [NeZero N] {ρ qInProof : ℝ} (hρ : 1 ≤ ρ) (hF : UnivFilterCondition_2 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hb : |(b : ℝ)| * qInProof * ρ ≤ Q (Fin.last m))
    (A : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (modInProof : IsUniformLocal (pairVariables A X)) (α : matrixInProof_2 κ m) :
    eventProbability (fun o => lieLeNorm (fun o => existsEquivPerm a (A o) α +
             ((b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o ≠
      b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 + lieLeNorm (fun o => existsEquivPerm a (A o) α) o) ≤ 2 / ρ := by
  obtain ⟨hA, -, hIndepIff_5⟩ := indepIff.1 modInProof
  have kInProof : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hC : IsUniformLocal (fun o => existsEquivPerm a (A o)) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveInProof (κ := κ) (Q := Q) a))) A hA
  have hY : IsUniformLocal (fun o => existsEquivPerm a (A o) α) :=
    ((iffCardSubmoduleIndep (E := fun β o => existsEquivPerm a (A o) β)).1 hC).1 α
  have hI : Indep (fun o => existsEquivPerm a (A o) α) (fun o => b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2) :=
    hIndepIff_5.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ℝ)| ≤ 2 * Q α.2 / ρ :=
    fun o => aevalIdentityLeMul hρ hF a b ha _ (fun l => hT _ _) hb α.2
  have hw := submoduleZModLePow hY hI hV
  have hQPos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [lieLeNorm, mvPolynomialPolynomial_2, add_comm]
  · rw [div_div, mul_comm ρ, ← div_div, mul_div_assoc, div_self hQPos.ne', mul_one]

theorem submoduleMatrix_121 [NeZero N] {ρ qInProof : ℝ} (hρ : 1 ≤ ρ) (hF : UnivFilterCondition_2 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hb : |(b : ℝ)| * qInProof * ρ ≤ Q (Fin.last m))
    (A : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (modInProof : IsUniformLocal (pairVariables A X)) (α : matrixInProof_2 κ m) :
    eventProbability (fun o => lieLeNorm (fun o => existsEquivPerm a (zMod_19 b (A o) (X o)) α) o ≠
      lieLeNorm (fun o => existsEquivPerm a (A o) α +
        ((b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o) ≤ m / ρ := by
  classical
  obtain ⟨hA, -, hIndepIff_5⟩ := indepIff.1 modInProof
  have kInProof : 0 < ρ := lt_of_lt_of_le one_pos hρ
  set s := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l) with hs
  let W : Fin (m + 1) → MixedSampleSpace → Prop := fun l o =>
    (((A o (α.1, l) + ((b * matrixInProof_47 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ) ≠
      (((A o (α.1, l)).val : ℕ) : ℤ) + b * matrixInProof_47 𝓔 N (X o) (α.1, l)
  have lenInProof_12 : ∀ o, (∀ l ∈ s, ¬ W l o) → existsEquivPerm a (zMod_19 b (A o) (X o)) α =
      existsEquivPerm a (A o) α + ((b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2)) := by
    intro o h
    have hsum : (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) *
        (((A o (α.1, l) + ((b * matrixInProof_47 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ)) =
        (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * (((A o (α.1, l)).val : ℕ) : ℤ)) +
        b * ∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * matrixInProof_47 𝓔 N (X o) (α.1, l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := not_not.1 (h l hl)
      rw [hl']
      ring
    simp only [existsEquivPerm, zMod_19]
    rw [hsum, aevalIdentityEqUniv]
    push_cast
    ring
  have hW : ∀ l ∈ s, eventProbability (W l) ≤ 1 / ρ := by
    intro l _
    have hY : IsUniformLocal (fun o => A o (α.1, l)) := ((iffCardSubmoduleIndep (E := fun β o => A o β)).1 hA).1 (α.1, l)
    have hI : Indep (fun o => A o (α.1, l)) (fun o => b * matrixInProof_47 𝓔 N (X o) (α.1, l)) :=
      hIndepIff_5.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hV : ∀ o, |((b * matrixInProof_47 𝓔 N (X o) (α.1, l) : ℤ) : ℝ)| ≤ |(b : ℝ)| * qInProof := by
      intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
    have hw := AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hY hI hV
    have hQPos : (0 : ℝ) < Q l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQ := lastBound_3 hρ hF l
    refine hw.trans ?_
    rw [div_le_div_iff₀ hQPos kInProof, one_mul]
    linarith
  have hcard : (s.card : ℝ) ≤ m := by
    have h1 : s ⊆ Finset.univ.erase α.2 := fun l hl => by
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast (by omega : s.card ≤ m)
  calc eventProbability (fun o => lieLeNorm (fun o => existsEquivPerm a (zMod_19 b (A o) (X o)) α) o ≠
        lieLeNorm (fun o => existsEquivPerm a (A o) α +
          ((b * aevalIdentity_6 a (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o)
      ≤ productUniformMeasure.real (⋃ l ∈ s, {o | W l o}) := by
        unfold eventProbability
        refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at ho
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        by_contra hno
        push Not at hno
        exact ho (by simp only [lieLeNorm]; rw [lenInProof_12 o hno])
    _ ≤ ∑ l ∈ s, productUniformMeasure.real {o | W l o} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ s, (1 / ρ) := Finset.sum_le_sum fun l hl => hW l hl
    _ = s.card / ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m / ρ := by gcongr


omit [∀ i, NeZero (Q i)] in
private theorem matrixUnfold_3 (a : ℤ) {B B' : AffineHeightSubfieldCondition (κ := κ) Q} (α : matrixInProof_2 κ m)
    (hhi : ∀ l : Fin (m + 1), α.2 < l → B (α.1, l) = B' (α.1, l)) (h : existsEquivPerm a B α = existsEquivPerm a B' α) :
    B α = B' α := by
  unfold existsEquivPerm at h
  have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l)) rfl
    (f := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ))
    (g := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B' (α.1, l)).val : ℤ))
    (fun l hl => by simp only [hhi l (Finset.mem_filter.1 hl).2])
  rw [hs] at h
  exact add_right_cancel h

theorem injectiveInProof_108 (a b : ℤ) (S : Finset (matrixInProof_2 κ m)) (x : CoeffEvalCondition 𝓔 N) :
    Function.Injective fun A : AffineHeightSubfieldCondition (κ := κ) Q => zMod_121 (existsEquivPerm a) (zMod_19 (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  have hc : ∀ α, zMod_121 (existsEquivPerm a) (zMod_19 (𝓔 := 𝓔) (N := N) b) S A x α =
      zMod_121 (existsEquivPerm a) (zMod_19 (𝓔 := 𝓔) (N := N) b) S A' x α := fun α => congrFun h α
  have key : ∀ d : ℕ, ∀ (φ : Fin κ) (l : Fin (m + 1)), m + 1 - d ≤ (l : ℕ) → A (φ, l) = A' (φ, l) := by
    intro d
    induction d with
    | zero => intro φ l hl; exfalso; have := l.2; omega
    | succ d ih =>
      intro φ l hl
      by_cases hl' : m + 1 - d ≤ (l : ℕ)
      · exact ih φ l hl'
      · have hhi : ∀ l' : Fin (m + 1), l < l' → A (φ, l') = A' (φ, l') := fun l' hll' =>
          ih φ l' (by have : (l : ℕ) < l' := hll'; omega)
        have hα := hc (φ, l)
        unfold zMod_121 at hα
        split_ifs at hα with hS
        · have h1 := matrixUnfold_3 (B := zMod_19 (𝓔 := 𝓔) (N := N) b A x)
            (B' := zMod_19 (𝓔 := 𝓔) (N := N) b A' x) a (φ, l)
            (fun l' hll' => by simp only [zMod_19, hhi l' hll']) hα
          simp only [zMod_19] at h1
          exact add_right_cancel h1
        · exact matrixUnfold_3 a (φ, l) hhi hα
  funext α
  exact key (m + 1) α.1 α.2 (by omega)

theorem injectiveInProof_151 (b : ℤ) (S : Finset (matrixInProof_2 κ m)) (x : CoeffEvalCondition 𝓔 N) :
    Function.Injective fun A : AffineHeightSubfieldCondition (κ := κ) Q => zMod_121 matrixZMod_12 (zMod_19 (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  funext β
  obtain ⟨φ, i⟩ := β
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.rev j := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  have hα := congrFun h (φ, j)
  simp only [zMod_121, matrixZMod_12, zMod_19] at hα
  split_ifs at hα
  · exact add_right_cancel hα
  · exact hα

end ArtinLSeries.SubmoduleCondition_2
