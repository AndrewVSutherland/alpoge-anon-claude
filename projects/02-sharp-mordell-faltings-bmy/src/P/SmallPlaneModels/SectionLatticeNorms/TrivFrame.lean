module
public import P.SmallPlaneModels.SectionLatticeNorms.Points
public import P.SmallPlaneModels.ChartEquations.ContinuousOnPtsCondition

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure FrameFrameHeightOneSpectrumTrivData where
  frame : Φ → Frame F K
  heightOneSpectrum_8 : HeightOneSpectrum (𝓞 F) → Set Φ
  infinitePlaceInProof_4 : InfinitePlace F → Set Φ
  trivInProof : ∀ l, (heightOneSpectrum_8 l).Nonempty
  infinitePlaceInProof_15 : ∀ v, (infinitePlaceInProof_4 v).Nonempty

def Frame.modularFormInProof_2 (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.aevalIdentityTrace (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace FrameFrameHeightOneSpectrumTrivData

variable (S : FrameFrameHeightOneSpectrumTrivData F K Φ)

def tailGt (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.heightOneSpectrum_8 l, (S.frame c).triv k s ∈ (S.frame c).abc_and_logarithmicRadicalBound l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.abcAndLogarithmicRadicalBound_2 (l.valuation_le_one a) (h.2 c hc)⟩

def iffLinearIndependentSubmodule (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.tailGt E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.infinitePlaceInProof_4 v, (S.frame c).univSup v B ((S.frame c).triv k s)

structure SubmoduleDegreeLeFrameTrivData (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).transcendentalEqFinrank ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem tailGtIffFrame : s ∈ S.tailGt E k l ↔
    s ∈ E ∧ ∀ c ∈ S.heightOneSpectrum_8 l, (S.frame c).triv k s ∈ (S.frame c).abc_and_logarithmicRadicalBound l := Iff.rfl

theorem tailGtIff : s ∈ S.iffLinearIndependentSubmodule E k ↔ ∀ l, s ∈ S.tailGt E k l := Submodule.mem_iInf _

private theorem heightOneSpectrum_32 : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem sMemE (h : s ∈ S.iffLinearIndependentSubmodule E k) : s ∈ E := by
  obtain ⟨l⟩ := heightOneSpectrum_32 (F := F)
  exact (tailGtIff.1 h l).1

theorem tailGtMembership {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.tailGt E k l) : c • s ∈ S.tailGt E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.abcAndLogarithmicRadicalBound_2 hc (h.2 c' hc')⟩

theorem mulMemTailGt (h : s ∈ S.tailGt E k l) (h' : t ∈ S.tailGt E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.tailGt E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.trivIdentity_2]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem trivIdentity_3 (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem prodMemMul_3 {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.iffLinearIndependentSubmodule E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.iffLinearIndependentSubmodule E' (k * m) := by
  refine tailGtIff.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [trivIdentity_3]
  exact Subring.prod_mem _ fun i _ => (tailGtIff.1 (h i) l).2 c hc

theorem tailGtIffFrame_2 {c : Φ} (hc : S.heightOneSpectrum_8 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).ContinuousOnPtsCondition l W y G) {n D : ℕ} (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) :
    s ∈ S.tailGt E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [tailGtIffFrame, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.uMemW, hW.abcAndLogarithmicRadicalBoundIffIs (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem frameLeNorm {c : Φ} (hc : c ∈ S.infinitePlaceInProof_4 v) (s : K) :
    (S.frame c).univSup v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.infinitePlaceInProof_4 v => (S.frame c).univSup v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem normEqFrame (s : K) :
    ∃ c ∈ S.infinitePlaceInProof_4 v, S.norm B k v s = (S.frame c).univSup v B ((S.frame c).triv k s) := by
  have := (S.infinitePlaceInProof_15 v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.infinitePlaceInProof_4 v => (S.frame c).univSup v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem normNonneg (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.normEqFrame (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.univSupNonneg _

theorem normLeBound (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.normEqFrame (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.univSupBound_5 _ _).trans (add_le_add (frameLeNorm hc s) (frameLeNorm hc t))

omit [NumberField F] [Finite Φ] in
theorem normIdentity_16 (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.univSupIdentity]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem normBoundInProof_32 (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.normEqFrame (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.trivIdentity_2]
  exact (Frame.univSupBound_3 _ _).trans
    (mul_le_mul (frameLeNorm hc s) (frameLeNorm hc t) (Frame.univSupNonneg _) (normNonneg s))

theorem normBoundInProof_24 {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.normEqFrame (B := B) (k := 0) (v := v) 1
    have h1 := Frame.univSupIdentity_2 (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (normBoundInProof_32 _ _).trans (mul_le_mul_of_nonneg_left (ih _) (normNonneg _))

end FrameFrameHeightOneSpectrumTrivData

end Arithmetic.CurveReduction
