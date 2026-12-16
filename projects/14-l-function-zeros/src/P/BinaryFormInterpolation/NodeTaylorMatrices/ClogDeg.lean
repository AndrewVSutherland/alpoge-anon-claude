module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

open Polynomial in
def subInProof_59 {A : ArithmeticGaussianGeometry} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  SubmoduleSystem.Sub.comap (intMatrixCast ℚ (BinaryForms.polyMulMatrix (X ^ q : ℤ[X]) (r - q) r)) G

def subInProof_27 {A : ArithmeticGaussianGeometry} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  ArithmeticGaussianGeometry.rationalImage (BinaryForms.coordImpl ℤ (r - i) 0) (subInProof_59 i G)

variable {A : ArithmeticGaussianGeometry}

def inrInProof_14 (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem arithmeticActionEqInr (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (BinaryForms.polyMulMatrix (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = inrInProof_14 q x := by
  funext j
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  simp only [intMatrixCast, Matrix.map_apply, BinaryForms.polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold inrInProof_14
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem arithmeticActionToF {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (BinaryForms.coordImpl ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  simp only [intMatrixCast, Matrix.map_apply, BinaryForms.coordImpl]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem inrIff_9 {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (subInProof_59 q G).1 ↔ inrInProof_14 q x ∈ G.1 := by
  unfold subInProof_59
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionEqInr]

theorem iffUnfoldEvalDistinct {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (subInProof_27 i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold subInProof_27 ArithmeticGaussianGeometry.rationalImage
  rw [SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [inrIff_9] at hx
    refine ⟨inrInProof_14 i x, hx, fun j hj => ?_, ?_⟩
    · simp [inrInProof_14, not_le.mpr hj]
    · rw [arithmeticActionToF (by omega)]
      simp [inrInProof_14]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [inrIff_9]
      convert hg using 1
      funext j
      unfold inrInProof_14
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [arithmeticActionToF (by omega)]
      funext u
      simpa using hc

def zMod_72 (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem inlIdentity_49 {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    zMod_72 a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [zMod_72]

theorem inrEqAdd_2 {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    zMod_72 a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [zMod_72]

theorem inlIdentity_41 {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (zMod_72 a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, inlIdentity_49]

theorem flatIdentity_10 {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    ArithmeticGaussianGeometry.flat (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r h).symm G) = subInProof_59 a G := by
  refine ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.sIdentity_6 fun x => ?_
  rw [ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.flatIffElim, ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.iffSub, inrIff_9]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (zMod_72 a r h).symm) = inrInProof_14 a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (zMod_72 a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [inlIdentity_49, inrInProof_14]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [inrEqAdd_2, inrInProof_14]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem matrixIdentity_508 {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    subInProof_27 i (ArithmeticGaussianGeometry.firstProjection (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r h).symm G)) = subInProof_27 i G := by
  refine ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.sIdentity_6 fun c => ?_
  rw [iffUnfoldEvalDistinct hi, iffUnfoldEvalDistinct (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.castRingHomIffElim] at hg
    obtain ⟨z, hz⟩ := hg
    rw [ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.iffSub] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, inlIdentity_41 h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, inlIdentity_41 h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ zMod_72 a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.castRingHomIffElim]
      refine ⟨g ∘ zMod_72 a r h ∘ Sum.inr, ?_⟩
      rw [ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.iffSub]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (zMod_72 a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, inlIdentity_49]
      exact h0 _ hj
    · simp only [Function.comp_apply, inlIdentity_49]
      exact hc

theorem addIdentity_302 {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    subInProof_27 j (subInProof_59 a G) = subInProof_27 (a + j) G := by
  refine ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.sIdentity_6 fun c => ?_
  rw [iffUnfoldEvalDistinct hj, iffUnfoldEvalDistinct (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [inrIff_9] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold inrInProof_14
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold inrInProof_14
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [inrIff_9]
      convert hg using 1
      funext t
      unfold inrInProof_14
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem finOneEquivIdentity (G : A.M.Sub (Fin 1)) : subInProof_27 0 G = ArithmeticGaussianGeometry.reindexSubspace finOneEquiv G := by
  refine ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.sIdentity_6 fun c => ?_
  rw [iffUnfoldEvalDistinct (by norm_num), ArithmeticGaussianGeometry.AnalyticOnNhdBallMapsToKroneckerData.iffSub]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem valueNonneg_407 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.globalImageDefect t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem degLeRange_3 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.IsStepGenerated G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (subInProof_27 i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [finOneEquivIdentity, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have completionEqZero : a ≤ r := by omega
    have ha1Impl : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.IsStepGenerated (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r completionEqZero).symm G) := ArithmeticGaussianGeometry.subInProof_16 _ hG
    have hdegImpl : d.deg (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r completionEqZero).symm G) = d.deg G := d.reindex _ _ hG
    have hCutEqMin := d.cut _ hG'
    have hUnfoldIdentity := valueNonneg_407 (A := A) (projLeftMatrix (Fin a) (Fin (r - a))) (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r completionEqZero).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' completionEqZero]
    rw [flatIdentity_10, hdegImpl, hcard] at hCutEqMin
    have h1 := ih a ha1Impl (G := ArithmeticGaussianGeometry.firstProjection (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r completionEqZero).symm G))
      (ArithmeticGaussianGeometry.subInProof_16 (intMatrixCast ℚ (projLeftMatrix (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := subInProof_59 a G) (ArithmeticGaussianGeometry.comapSubmoduleSub _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (subInProof_27 i (ArithmeticGaussianGeometry.firstProjection (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 a r completionEqZero).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (subInProof_27 i G) :=
      Finset.sum_congr rfl fun i hi => by rw [matrixIdentity_508 completionEqZero (Finset.mem_range.1 hi)]
    have hs2Impl : ∑ j ∈ Finset.range (r - a), d.deg (subInProof_27 j (subInProof_59 a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (subInProof_27 (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [addIdentity_302 completionEqZero (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (subInProof_27 i G)) a (r - a)
    rw [Nat.add_sub_cancel' completionEqZero] at hsplit
    rw [hs1] at h1
    rw [hs2Impl] at h2
    rw [hsplit]
    have logInProof_162 : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have hClogEqClogMonoRight : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCastSubIdentity : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub completionEqZero]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast hClogEqClogMonoRight
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have hexpImpl : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [logInProof_162]
      push_cast
      rw [hCastSubIdentity]
      ring
    linarith

theorem degLeRange_2 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.IsStepGenerated G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (subInProof_27 i G) + d.deg (subInProof_59 q G) := by
  have hG' : A.IsStepGenerated (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 q r hq).symm G) := ArithmeticGaussianGeometry.subInProof_16 _ hG
  have hdegImpl : d.deg (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have hCutEqMin := d.cut _ hG'
  have hUnfoldIdentity := valueNonneg_407 (A := A) (projLeftMatrix (Fin q) (Fin (r - q))) (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [flatIdentity_10, hdegImpl, hcard] at hCutEqMin
  have h1 := degLeRange_3 d (ArithmeticGaussianGeometry.subInProof_16 (intMatrixCast ℚ (projLeftMatrix (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (subInProof_27 i (ArithmeticGaussianGeometry.firstProjection (ArithmeticGaussianGeometry.reindexSubspace (zMod_72 q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (subInProof_27 i G) :=
    Finset.sum_congr rfl fun i hi => by rw [matrixIdentity_508 hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logInProof_162 : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have h0Impl : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr logInProof_162 h0Impl (Nat.cast_nonneg _)) hL.le
  have hexpImpl : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end ZeroFreeHalfPlane
