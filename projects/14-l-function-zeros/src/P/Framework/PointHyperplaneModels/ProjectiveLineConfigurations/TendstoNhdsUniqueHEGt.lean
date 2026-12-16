module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Indep
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.BotIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms TendstoNatFloorMulDivAtTopTendstoTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) (s : OnePoint K)

omit [Infinite K] in
private theorem powStrictBound_2 (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (algebraMapNeZero_3 p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem powIdentity_469 (f : ℕ) (x : OneCoordFiltration M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem smulContLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (s') :
    radius (frobeniusLimit p N z s) ≤ radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s') := by
  have key : ∀ f, radius (frobeniusLimit p N (fun v => lab p f (z v)) s) ≤
      radius (frobeniusLimit p N (fun v => d.mapFiltration (lab p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := labGt p N f z
    obtain ⟨D', hD'⟩ := existsInjInjective p N f (y := fun v => d.mapFiltration (lab p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.continuousContinuousEq_2]; exact TendstoNatFloorMulDivAtTopTendstoTheory.botIdentity_12 d (labGe p f (z v))⟩
    have h := dataIdentityDataLe d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.continuousContinuousEq_2])
      _ _ (valueNeZero_4 (pNeNatDegree p f s)) (valueNeZero_4 (pNeNatDegree p f s'))
    rw [hD.fib, hD'.fib, valuationIdentity_3, valuationIdentity_3] at h
    exact le_of_mul_le_mul_left h (powStrictBound_2 p f)
  have cn : Continuous (radius : OneCoordFiltration M → ℝ) := continuous_id.dist continuous_const
  have hContinuousIdIdentity : Continuous (radius : OneCoordFiltration M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (tendstoGtLab_2 p N z s)
  have hi := (hContinuousIdIdentity.tendsto _).comp (tendstoGtAtTop_25 p N (y := fun f v => d.mapFiltration (lab p f (z v)))
    (fun v _ => (d.lipschitzWithInProof_2.continuous.tendsto _).comp (tendstoGtLab p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem onePointLab {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) :
    L2Filtration.PairingsCancelOnSteps n n' (frobeniusLimit p N z s) := fun a =>
  stepMembership_4 p N (𝒟 := {S | L2Filtration.PairingsCancelAt n n' S}) hn.supClosedInclusion.2.1 hn.supClosedInclusion.1
    hn.supClosedInclusion.2.2.2.2 (fun D hD q hq b =>
        wordSubmoduleSystem n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem stepIdentity_93 {φ : ℝ → ℝ} (h : L2Filtration.PrimesPminLogPminData φ) (x : OneCoordFiltration M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (L2Filtration.comp φ h x).step a = x.step c := by
  rw [L2Filtration.comp_step]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem negLeNegMonoGt {φ : ℝ → ℝ} (h : L2Filtration.PrimesPminLogPminData φ) : L2Filtration.PrimesPminLogPminData fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.rankLePow.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem castLeFloorMonoGt : L2Filtration.PrimesPminLogPminData fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem mulGt_9 (t : ℝ≥0) : L2Filtration.PrimesPminLogPminData fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem maxGt_4 (A : ℝ≥0) : L2Filtration.PrimesPminLogPminData fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem inlBoundIdentity (x : OneCoordFiltration M) : x.discretize 1 0 one_pos = L2Filtration.comp _ castLeFloorMonoGt x :=
  L2Filtration.ext (funext fun a => by
    rw [L2Filtration.inlBoundEqStep, stepIdentity_93 _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem powIdentity_1166 (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := algebraMapNeZero_3 p f
  rw [pow_add]
  field_simp

private theorem labIdentity_22 {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    frobeniusLimit p N (fun v => lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) s =
      frobeniusLimit p N (fun v => lab p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • lab p f n := by
  have l₁ := mulGt_9 ((p : ℝ≥0) ^ f)
  have l₂ := maxGt_4 ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • lab p f n = L2Filtration.comp _ castLeFloorMonoGt (L2Filtration.comp _ l₂ (L2Filtration.comp _ l₁ n)) := by
    rw [labEqZIdentity, roundedTruncation, inlBoundIdentity, L2Filtration.stepIdentityLeMaxLeftEq _ l₂, L2Filtration.maxMinEq _ l₁]
  have o₁ := hn.comp _ l₁ (negLeNegMonoGt l₁)
  have o₂ := o₁.comp _ l₂ (negLeNegMonoGt l₂)
  have topInProof := o₂.comp _ castLeFloorMonoGt (negLeNegMonoGt castLeFloorMonoGt)
  rw [← e] at topInProof
  let c : TopIntSmulSubData M := ⟨_, _, p ^ f * f, topInProof, labGe p f n⟩
  have sub : ∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S := fun S hS => by
    show L2Filtration.PairingsCancelAt ((p : ℝ≥0) ^ f • lab p f n) _ S
    rw [e]
    exact o₂.shiftConst _ _ (negLeNegMonoGt castLeFloorMonoGt)
      (o₁.shiftConst _ _ (negLeNegMonoGt l₂) (hn.shiftConst _ _ (negLeNegMonoGt l₁) hS))
  have mulLeCast : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps c.z c.z' (lab p f (z v)) := fun v hvImpl a =>
    labMembership p (𝒟 := {S | L2Filtration.PairingsCancelAt c.z c.z' S}) topInProof.supClosedInclusion.2.1
        topInProof.supClosedInclusion.1
      (fun b => sub _ (hk v hvImpl b)) f a
  have eyImpl : ∀ v, (p : ℝ≥0) ^ (f + f) • (lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) =
      (p : ℝ≥0) ^ (f + f) • lab p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • lab p f n)
    rw [boxIdentity, smul_smul, smul_smul, powIdentity_1166]
  obtain ⟨D, hD⟩ := existsInjInjective p N (f + f) (y := fun v => lab p f (z v)) fun v _ =>
    ⟨_, by rw [powIdentity_469]; exact (labGe p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := existsInjInjective p N (f + f)
    (y := fun v => lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) fun v _ =>
    ⟨_, by rw [eyImpl, powIdentity_469]; exact ((labGe p f (z v)).smul
        _).box ((labGe p f n).smul _)⟩
  have box := sumIdentity_84 c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.topInProof.smulStep (mulLeCast _ (algebraMapMemI N v)) _)
    (fun v => m (existsIdealMvPolynomial N v)) (fun v => by rw [hD'.z v, hD.z v]; exact eyImpl _) _
        (valueNeZero_4 (pNeNatDegree p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine xEqY_20 (algebraMapNeZero_3 p (f + f)) ?_
  rw [box, boxIdentity]
  congr 1
  have hs : ∑ v, ((m (existsIdealMvPolynomial N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := sumIdentity_148 N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • lab p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, powIdentity_1166]

theorem sumIdentity_6 {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    frobeniusLimit p N (fun v => z v ⊞₂ a v • n) s = frobeniusLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := tendstoGtAtTop_25 p N (y := fun f v => lab p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • lab p f n) (fun v _ => TendstoNatFloorMulDivAtTopTendstoTheory.tendstoGeDist
    (tendstoGtLab p (z v)) (TendstoNatFloorMulDivAtTopTendstoTheory.tendstoGt_17 (tendstoGtAtTop_37 p (a v)) (tendstoGtLab p n))) s
  have rhs := TendstoNatFloorMulDivAtTopTendstoTheory.tendstoGeDist (tendstoGtLab_2 p N z s) (TendstoNatFloorMulDivAtTopTendstoTheory.tendstoGt_17
    (tendsto_finsetSum N fun v _ => tendstoGtAtTop_37 p (a v)) (tendstoGtLab p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (labIdentity_22 p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem submoduleSystemStep_3 {𝒱 : Set (OneCoordSub M)} {y : OnePoint K → OneCoordFiltration M}
    (hy : ∀ v ∈ N, ∀ a, SubmoduleSystem.GeneratedBy 𝒱 Unit ((y v).step a)) {f : ℕ} {D : Data M N.card}
        (hD : CharZeroCondition_2 p N f (fun v => lab p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    SubmoduleSystem.GeneratedBy 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, L2Filtration.stepBoundInProof (algebraMapNeZero_3 p f)]
  exact labMembership p (𝒟 := {S | SubmoduleSystem.GeneratedBy 𝒱 Unit S}) (SubmoduleSystem.GeneratedBy.top Unit) (SubmoduleSystem.GeneratedBy.bot Unit)
    (hy _ (algebraMapMemI N v)) f _

theorem tendstoNhdsUniqueHEGt {𝒰 𝒰' : Set (OneCoordSub M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, SubmoduleSystem.GeneratedBy 𝒰' Unit ((z' v).step a)) :
    frobeniusLimit p N (fun v => z v ⊞₂ z' v) s = frobeniusLimit p N z s ⊞₂ frobeniusLimit p N z' s := by
  have key : ∀ f, frobeniusLimit p N (fun v => lab p f (z v) ⊞₂ lab p f (z' v)) s =
      frobeniusLimit p N (fun v => lab p f (z v)) s ⊞₂ frobeniusLimit p N (fun v => lab p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := labGt p N f z
    obtain ⟨E', hEImpl⟩ := labGt p N f z'
    obtain ⟨E'', hE''⟩ := existsInjInjective p N f
        (y := fun v => lab p f (z v) ⊞₂ lab p f (z' v)) fun v _ =>
      ⟨_, by rw [boxIdentity]; exact (labGe p f (z v)).box (labGe p f (z' v))⟩
    have sum := BinaryForms.add h E E' E'' (submoduleSystemStep_3 p N hz hE) (submoduleSystemStep_3 p N hz' hEImpl)
      ⟨hEImpl.g.trans hE.g.symm, hE''.g.trans hE.g.symm⟩
          (fun v => by rw [hE''.z, hE.z, hEImpl.z, boxIdentity])
      _ (valueNeZero_4 (pNeNatDegree p f s))
    rw [hE''.fib, hE.fib, hEImpl.fib, ← boxIdentity] at sum
    exact xEqY_20 (algebraMapNeZero_3 p f) sum
  exact tendsto_nhds_unique (tendstoGtAtTop_25 p N
      (fun v _ => TendstoNatFloorMulDivAtTopTendstoTheory.tendstoGeDist (tendstoGtLab p (z v))
      (tendstoGtLab p (z' v))) s)
    ((TendstoNatFloorMulDivAtTopTendstoTheory.tendstoGeDist (tendstoGtLab_2 p N z s) (tendstoGtLab_2 p N z' s)).congr
        fun f => (key f).symm)

end ArithmeticProofFramework.ResidueGeometry
