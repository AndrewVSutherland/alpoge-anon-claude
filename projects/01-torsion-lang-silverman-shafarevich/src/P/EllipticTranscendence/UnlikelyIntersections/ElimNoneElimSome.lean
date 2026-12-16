import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.ExistsSubringMvPolynomial
import P.EllipticTranscendence.PeriodLattices.SpecialLinearGroupWithBot
import P.EllipticTranscendence.UnlikelyIntersections.Derivation
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.B

open Filter Topology MvPolynomial
open UnlikelyIntersections.Z (subringInProof_2 IooCarrier)

noncomputable section

def tA (f : subringInProof_2) (s : IooCarrier) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : IooCarrier → ℂ) s / 12

def elimInProof_16 {n : ℕ} (z : Fin n → subringInProof_2) (o : Option (Fin n)) (s : IooCarrier) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => tA (z b) s

theorem denNeZero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem existsMatrix_31 {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : JInvariantUnlikelyIntersections.DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex a) (UnlikelyIntersections.upperHalfPlaneOfComplex b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, JInvariantUnlikelyIntersections.DetCondition M b a := by
  have hN := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.nPos_2 h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := JInvariantUnlikelyIntersections.J.periodPair_11 τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := JInvariantUnlikelyIntersections.J.periodPair_11 τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : JInvariantUnlikelyIntersections.DetCondition ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.invSmulSmul β τ'
    rwa [← hβ] at this
  have prodEqMul : JInvariantUnlikelyIntersections.DetCondition (UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory.specialLinearGroup_6 (JInvariantUnlikelyIntersections.J.ringHomEqSupport N)) τ' τ :=
    UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory.detCondition_5 (by rw [hτ']; exact JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.detCondition_2 N hN τ)
  have maxLeMaxRightMap : JInvariantUnlikelyIntersections.DetCondition (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.propImPos α τ
    rwa [← hα] at this
  exact ⟨_, JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 (JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 m1 prodEqMul) maxLeMaxRightMap⟩

theorem existsMatrix_36 {N : ℕ} (z w : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) (hw : ∀ s, 0 < ((w : IooCarrier → ℂ) s).im)
    (h : ∀ s, JInvariantUnlikelyIntersections.DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex ((z : IooCarrier → ℂ) s)) (UnlikelyIntersections.upperHalfPlaneOfComplex ((w : IooCarrier → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, JInvariantUnlikelyIntersections.DetCondition M ((w : IooCarrier → ℂ) s) ((z : IooCarrier → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory.existsCountable UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory.notUnivIooCarrier
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | JInvariantUnlikelyIntersections.DetCondition M ((w : IooCarrier → ℂ) s) ((z : IooCarrier → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := existsMatrix_31 (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory.detCondition_8 UnlikelyIntersections.Z.CoeCoeRingHomEqOnOfDerivEqTheory.hFIoo w.2 z.2 M _ hM fun s hs => hs⟩

theorem aevalIff_86 (hΦ : MvPolynomialAevalCondition_5) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ JInvariantUnlikelyIntersections.DiscriminantCondition N (y i) (y a) := by
  obtain ⟨Φ, -, latticeInProof_18⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, latticeInProof_18]

theorem elimDistinct_5 (hΦ : MvPolynomialAevalCondition_5) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : ElimInrCondition_2 k x J T1 I) :
    ∃ z : Fin n → subringInProof_2, (∀ i s, 0 < ((z i : IooCarrier → ℂ) s).im) ∧
      (∀ i, (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex ((z i : IooCarrier → ℂ) s)) ∈ subringInProof_2) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex ((z i : IooCarrier → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : IooCarrier → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 c3Impl : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * elimInProof_16 z o s + c3Impl ≠ 0 ∧ tA (z i) s * (c2 * elimInProof_16 z o s + c3Impl) = c0 * elimInProof_16 z o s + c1 := by
  obtain ⟨z, himImpl, hj, hrel, haff, hcst⟩ := existsSubringMvPolynomial k x J T1 I hP
  refine ⟨z, himImpl, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, haTImpl, N, hN⟩ := hP.ackGt i hi
  obtain ⟨G, hG⟩ := aevalIff_86 hΦ k i a N (JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.nPos_2 hN)
  obtain ⟨M, hM⟩ := existsMatrix_36 (z i) (z a) (himImpl i) (himImpl a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : IooCarrier → ℂ) s + M 1 1 ≠ 0 := fun s => denNeZero (hM s).1 (himImpl a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := haff a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * elimInProof_16 z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : IooCarrier → ℂ) s + M 1 1 := by
      rw [huv]; simp only [elimInProof_16, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [elimInProof_16, Option.elim_none, tA]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨haTImpl, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * elimInProof_16 z (some a) s + M 1 1 =
        M 1 0 * (z a : IooCarrier → ℂ) s + M 1 1 := by
      simp only [elimInProof_16, Option.elim_some, tA]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : IooCarrier → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : IooCarrier → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [elimInProof_16, Option.elim_some, tA]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end ModularOptimalSubvarieties.B
