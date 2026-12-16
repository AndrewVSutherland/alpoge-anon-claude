module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.ResidueDistinct
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K)

omit [Infinite K] in
private theorem appLeStep_3 {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (t : ℝ≥0) (a : ℝ) :
    π.app Unit ((t • x).step a) ≤ (t • y).step a := by
  rw [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.zModEqCone, L2Filtration.zModEqCone]
  split_ifs <;> simp [L2Filtration.constEqBot, h]
  split_ifs <;> simp [π.appEqBot]

omit [Infinite K] in
theorem appLeZIdentity {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((roundedTruncation R x).step a) ≤ (roundedTruncation R y).step a := by
  simp only [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs <;> simp [h, π.appEqBot]

theorem appLeStep_2 {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') (Λ : Frobenius K) (z' : OnePoint K → OneCoordFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((frobeniusFiber Λ N z s f).step a) ≤ (frobeniusFiber Λ N z' s f).step a := by
  refine appLeStep_3 π (fun b => π.appLeStep _ _ rfl (fun v c => ?_) (valueNeZero_4 _) b) _ a
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.down f)).equivFin.symm v).2
  refine appLeZIdentity π (appLeStep_3 π (hz _ ?_) _) _ c
  rwa [← hwv, Frobenius.sIdentity_5]

theorem lax {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') (z' : OnePoint K → OneCoordFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((frobeniusLimit p N z s).step a) ≤ (frobeniusLimit p N z' s).step a :=
  L2Filtration.stepBoundInProof_29 (π.app Unit).monotone (fun _ _ h => π.evalBoundInProof h) (tendstoAtTop_5 p N z s)
    (tendstoAtTop_5 p N z' s) (fun f b => appLeStep_2 N z s π _ z' hz f b) a

theorem matrixBound_63 (V : OneCoordFiltration M) : ∑ v ∈ N, conePairing V (z v) ≤ conePairing V (frobeniusLimit p N z s) := by
  have h := matrixBound_6 p N z s V
  rwa [matrixIdentity (frobeniusLimit p N z s), Finset.sum_congr rfl fun v _ => matrixIdentity (z v) V] at h

theorem botLeIdentity (A : OneCoordSub M) (hA : conePairing (L2Filtration.ofLatticeElement A) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement A) (z v)) :
    frobeniusLimit p N (fun v => constantCoeffMemRange A ⊥ bot_le (z v)) s = constantCoeffMemRange A ⊥ bot_le (frobeniusLimit p N z s) := by
  refine L2Filtration.xEqY_7 (fun a => ?_)
    (by simpa only [sumIdentity_12, matrixIdentity_347, L2Filtration.botEqZero, matrixEqZero_2, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := subIdentity_56 A
  have e : ∀ T, finrankBound A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := surjectiveFinrankBound A ⊥ bot_le Unit T; rw [hπ Unit, uIdentity, finrankBoundIdentity_12]
  rw [stepEqFinrankBound, ← e ((frobeniusLimit p N _ s).step a)]
  exact (finrankBound A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [stepEqFinrankBound, hπ Unit]; exact inf_le_left) a)

theorem stepBoundInProof_31 {M' : FiniteMassSubmoduleSystem.{0} K} {J : Type} (A : J → OneCoordSub M) (ρ : ∀ j, AppSubMatrixAppData (sNeMass (A j) ⊥ bot_le) M')
    (grImpl : OneCoordSub M → OneCoordSub M') (hgr : ∀ S H, grImpl S ≤ H ↔ ∀ j, (ρ j).app Unit (finrankBound (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, conePairing (L2Filtration.ofLatticeElement (A j)) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement (A j)) (z v))
    (z' : OnePoint K → OneCoordFiltration M') (hz : ∀ v a, (z' v).step a = grImpl ((z v).step a)) (a : ℝ) :
    grImpl ((frobeniusLimit p N z s).step a) ≤ (frobeniusLimit p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← stepEqFinrankBound, ← botLeIdentity p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => by rw [hz, stepEqFinrankBound]; exact (hgr _ _).1 le_rfl j) a

theorem cardInProof_58 {R : ℝ} (hz : ∀ v ∈ N, (z v).LowStepFtopData R) : (frobeniusLimit p N z s).LowStepFtopData (N.card * R) := by
  have hc : ∀ c : ℝ, frobeniusLimit p N (fun _ => (L2Filtration.const c : OneCoordFiltration M)) s = L2Filtration.const (N.card * c) := fun c => by
    simpa only [L2Filtration.natAbsEqConst, valueEqZero_45, Finset.sum_const, nsmul_eq_mul]
      using natAbsIdentity_7 p N (fun _ => (0 : OneCoordFiltration M)) s fun _ => c
  refine L2Filtration.constIff.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using stepBoundInProof_9 p N _ z s (fun v hvImpl => (L2Filtration.constIff.1 (hz v hvImpl)).1) a
  · simpa only [hc] using stepBoundInProof_9 p N z _ s (fun v hvImpl => (L2Filtration.constIff.1 (hz v hvImpl)).2) a

theorem distLeCard_14 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).LowStepFtopData R) (O : OneCoordSub M) :
    dist (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z s)) (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, radius (z v)) * √(FiniteMassSubmoduleSystem.rank O) := by
  obtain ⟨π, hπ⟩ := appEqFinrankBound O
  have hd := L2Filtration.distLeMul_38 (lowInProof_6 ⊤ O le_top (cardInProof_58 p N z s hz))
    (cardInProof_58 p N _ s fun v hvImpl => lowInProof_6 ⊤ O le_top (hz v hvImpl)) fun a => by
      rw [stepEqFinrankBound, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by rw [hπ Unit, stepEqFinrankBound]) a
  simp only [sumIdentity_12, matrixIdentity_347, L2Filtration.topIdentity_3, Finset.sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement O) (z v) ≤ radius (L2Filtration.ofLatticeElement O) * ∑ v ∈ N, radius (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (matrixLeMul _ _)
  have hD : ∑ v ∈ N, (z v).firstMoment - ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement O) (z v) - (∑ v ∈ N, (z v).firstMoment -
      conePairing (L2Filtration.ofLatticeElement O) (frobeniusLimit p N z s)) ≤ (2 * ∑ v ∈ N, radius (z v)) * radius (L2Filtration.ofLatticeElement O) := by
    linarith [(le_abs_self _).trans (matrixLeMul (L2Filtration.ofLatticeElement O) (frobeniusLimit p N z s)),
      mul_le_mul_of_nonneg_left (sumBound_5 p N z s) (valueNonneg (L2Filtration.ofLatticeElement O))]
  have hO : radius (L2Filtration.ofLatticeElement O) = √(FiniteMassSubmoduleSystem.rank O) := by
    rw [← Real.sqrt_sq (valueNonneg (L2Filtration.ofLatticeElement O)), L2Filtration.powIdentity_5]; rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD
    (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR))).trans_eq (by ring))

omit [Infinite K] in
theorem distBound_29 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).truncate A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => L2Filtration.tendstoGtDist_2 (z v)).eventually
    (gt_mem_nhds (by rwa [Finset.sum_const_zero]))).exists
  exact ⟨n, hn⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
