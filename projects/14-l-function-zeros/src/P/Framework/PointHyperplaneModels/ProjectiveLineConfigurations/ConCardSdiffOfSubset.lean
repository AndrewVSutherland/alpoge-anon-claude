module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → OneCoordFiltration M} {n n' : ℝ} {w w' : MonotoneCharZeroCondition p M}

structure OnePointTopNormConData (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (n : ℝ) : Prop where
  topInProof : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → L2Filtration.IsOpposite (z a) (z b)
  norm : ∀ a ∈ N, radius (z a) = n
omit [Infinite K] in
theorem OnePointTopNormConData.mono (h : OnePointTopNormConData N z n) (hT : T ⊆ N) : OnePointTopNormConData T z n :=
  ⟨fun a ha b hb hab => h.topInProof a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem nNonneg (h : OnePointTopNormConData N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ valueNonneg _

private theorem submonoidEndIdentity_20 (ξ : MonotoneCharZeroCondition p M) : submonoidEnd.TotalDegreeTopCondition N z ξ = ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) ξ - ξ.ringHomEqSupport := rfl

theorem addBound_427 {a b : OnePoint K} (hab : a ≠ b) {x y : OneCoordFiltration M} (h : L2Filtration.IsOpposite x y)
    {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ ≤ ξ.ringHomEqSupport := by
  have key := addLeMatrix p hab x y hξ
  have h0 : submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (0 : OneCoordFiltration M) = 0 := by
    rw [← iffDistEqZeroDistIdentity, ← submonoidEnd.matrixIdentityMatrixEq _ OnePoint.infty, submonoidEnd.zIdentity_3, valueEqZero_8]
  rw [show x ⊞₂ y = 0 from h, h0, matrixEqZero] at key
  linarith

theorem mulBoundInProof_159 (s : OnePoint K) (x : OneCoordFiltration M) (ξ : MonotoneCharZeroCondition p M) : submonoidEnd.isIntegralToSubring s x ξ ≤ radius x * radius ξ :=
  (submonoidEnd.matrixBound_3 ξ s x).trans <| (le_abs_self _).trans <|
    (matrixLeMul x (ξ.ringHomBound s)).trans_eq (by rw [submonoidEnd.matrixIdentityMatrixEq])

theorem starIdentity_5 (a : ℝ≥0) (ξ : MonotoneCharZeroCondition p M) : submonoidEnd.ringHomEqSupport (a • ξ) = a * ξ.ringHomEqSupport := by
  unfold submonoidEnd.ringHomEqSupport
  rw [submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem OnePointTopNormConData.submonoidEndLeMatrix (h : OnePointTopNormConData N z n) {v} (hvImpl : v ∈ N) (ξ : MonotoneCharZeroCondition p M) :
    submonoidEnd.isIntegralToSubring v (z v) ξ ≤ n * radius ξ := h.norm v hvImpl ▸ mulBoundInProof_159 v (z v) ξ

open Classical in
private theorem OnePointTopNormConData.infinitePlaceLeLogHeight (h : OnePointTopNormConData N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    radius (submoduleInProof_34 p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * radius (submoduleInProof_34 p N z) -
      submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z)) ≤ (N.card - 2) * n * radius (submoduleInProof_34 p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * radius (submoduleInProof_34 p N z) - submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z) := by
  have H := submoduleInProof_52 p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z)) hb'
  have h3 := addBound_427 hab (h.topInProof a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v hvImpl => sub_nonneg.2 (h.submonoidEndLeMatrix (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hvImpl)) _)⟩
  rw [submonoidEndIdentity_20] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem OnePointTopNormConData.cardBound_34 (h : OnePointTopNormConData N z n) (h2 : 2 ≤ N.card) :
    radius (submoduleInProof_34 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := nNonneg h ⟨a, ha⟩
  have := h.infinitePlaceLeLogHeight ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure submoduleInProof_80 (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (n : ℝ) (w : MonotoneCharZeroCondition p M) :
    Prop where
  fin : w.MatrixSubmonoidEndCondition
  norm : radius w = n
  con : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) w = n ^ 2
  dg : w.ringHomEqSupport = 2 * n ^ 2
theorem submoduleInProof_80.mono (h : submoduleInProof_80 N z n w) (hT : T ⊆ N) : submoduleInProof_80 T z n w :=
  ⟨h.fin, h.norm, fun v hvImpl => h.con v (hT hvImpl), h.dg⟩

theorem submoduleInProof_80.asIdealEqP (h : submoduleInProof_80 N z n w) : submonoidEnd.TotalDegreeTopCondition N z w = (N.card - 2) * n ^ 2 := by
  rw [submonoidEndIdentity_20, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem submoduleInProof_80.ringHomBound (h : submoduleInProof_80 N z n w) {v} (hvImpl : v ∈ N) (hn : radius (z v) = n) :
    w.ringHomBound v = z v := by
  have h1 : n ^ 2 ≤ conePairing (z v) (w.ringHomBound v) := h.con v hvImpl ▸ submonoidEnd.matrixBound_3 w v (z v)
  have hd := integrableOnEqIoi (w.ringHomBound v) (z v)
  rw [submonoidEnd.matrixIdentityMatrixEq, h.norm, hn, matrixIdentity] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem subIdentity_307 {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem OnePointTopNormConData.subIdentity_13 (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card)
    (hS : radius (submoduleInProof_34 p N z) = (N.card - 2) * n) {v} (hvImpl : v ∈ N) :
    submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z) = n * radius (submoduleInProof_34 p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem hvImpl]; omega : 1 < (N.erase v).card)
  have hvT : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, hvImpl⟩⟩
  obtain ⟨h1, h2⟩ := h.infinitePlaceLeLogHeight (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : radius (submoduleInProof_34 p N z) ^ 2 = (N.card - 2) * n * radius (submoduleInProof_34 p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v hvT
  linarith

theorem OnePointTopNormConData.submoduleGtSetoid (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ radius (submoduleInProof_34 p N z)) : ∃ w : MonotoneCharZeroCondition p M, submoduleInProof_80 N z n w := by
  have H := submoduleInProof_52 p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.cardBound_34 (by omega)) hS
  have torsionPoints : (submoduleInProof_34 p N z).ringHomEqSupport = 2 * (n * radius (submoduleInProof_34 p N z)) := by
    have heq := H.eq
    rw [submonoidEndIdentity_20, Finset.sum_congr rfl fun v hvImpl => h.subIdentity_13 h3 hnorm hvImpl, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • submoduleInProof_34 p N z, H.fin.smul _, ?_, fun v hvImpl => ?_, ?_⟩
  on_goal 1 => rw [valuationIdentity_3]
  on_goal 2 => rw [submonoidEnd.mulIdentity_37, h.subIdentity_13 h3 hnorm hvImpl]
  on_goal 3 => rw [starIdentity_5, torsionPoints]
  all_goals rw [hnorm, NNReal.coe_inv, subIdentity_307 (by omega)]; field_simp

theorem powLeSubmodule_5 {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) (c : ℝ≥0) {r : ℝ} (h₁ : radius ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ submonoidEnd.TotalDegreeTopCondition N z ξ) : c ^ 2 * r ≤ radius (submoduleInProof_34 p N z) ^ 2 := by
  have H := (submoduleInProof_52 p N z).powLeDist (hξ.smul c)
  rw [submonoidEnd.mulIdentity_38, valuationIdentity_3] at H
  nlinarith [sq_nonneg (dist (c • ξ) (submoduleInProof_34 p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem submoduleInProof_80.submoduleEqCard_2 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h2 : 2 ≤ N.card) :
    submoduleInProof_34 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((submoduleInProof_52 p N z).sIdentity_3 (hw.fin.smul _) ?_).symm
  rw [submonoidEnd.mulIdentity_38, valuationIdentity_3, hw.asIdealEqP, hw.norm, subIdentity_307 h2]
  nlinarith [pow_le_pow_left₀ (valueNonneg _) (h.cardBound_34 h2) 2]

theorem submoduleInProof_80.mvPolynomialEqLam (hw : submoduleInProof_80 N z n w) {v} (hvImpl : v ∈ N) (hn : radius (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : MonotoneCharZeroCondition p M) :
    (1 - θ) * conePairing w η ≤ submonoidEnd.isIntegralToSubring v (z v) η - submonoidEnd.isIntegralToSubring v (θ • z v) η := by
  have hIcoMembership : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := integrableOnEqIoi (θ • z v) (z v)
    rw [valuationIdentity_3, hn, matrixIdentity_4, matrixEqPow, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have finsuppSingle_53 : submonoidEnd.isIntegralToSubring v (θ • z v) w ≤ θ * n ^ 2 := (submonoidEnd.matrixBound_3 w v _).trans_eq <| by
    rw [hw.ringHomBound hvImpl hn, matrixIdentity_4, matrixEqPow, hn]
  have logInProof_154 := submonoidEnd.matrixLeGam (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v hvImpl]
    nlinarith)
  rw [hdist, hw.norm] at logInProof_154
  exact le_of_mul_le_mul_left (by linarith) h0

theorem submoduleInProof_80.cardBound_183 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : MonotoneCharZeroCondition p M} (hη : η.MatrixSubmonoidEndCondition) :
    submonoidEnd.TotalDegreeTopCondition N (fun v => θ • z v) η ≤ (N.card * θ - 2) * conePairing w η := by
  have hle := (submoduleInProof_52 p N z).le η hη
  rw [hw.submoduleEqCard_2 h h2, matrixIdentity_2, subIdentity_307 h2, matrixIdentity] at hle
  have hsum := Finset.sum_le_sum fun v (hvImpl : v ∈ N) => hw.mvPolynomialEqLam hvImpl (h.norm v hvImpl) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [submonoidEndIdentity_20] at hle ⊢
  nlinarith

theorem OnePointTopNormConData.submoduleEqZero_7 (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ radius (submoduleInProof_34 p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    radius (submoduleInProof_34 p N fun v => θ • z v) = 0 := by
  have H := submoduleInProof_52 p N fun v => θ • z v
  have hdegImpl : submonoidEnd.TotalDegreeTopCondition N (fun v => θ • z v) (submoduleInProof_34 p N fun v => θ • z v) ≤ 0 := by
    rcases (nNonneg h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | hzeroImpl
    · obtain ⟨w, hw⟩ := h.submoduleGtSetoid h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.cardBound_183 h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [submonoidEndIdentity_20, sub_nonpos]
      exact (Finset.sum_nonpos fun v hvImpl => by
        simpa [valuationIdentity_3, h.norm v hvImpl, ← hzeroImpl] using
          mulBoundInProof_159 v (θ • z v) (submoduleInProof_34 p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at hdegImpl
  nlinarith [valueNonneg (submoduleInProof_34 p N fun v => θ • z v)]

theorem submoduleInProof_80.matrixNonneg_44 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card)
    {y : OneCoordFiltration M} (hy : 0 ≤ ∑ v ∈ N, conePairing (z v) y) : 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ y) w := by
  have hle := (submoduleInProof_52 p N z).le (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) y) (by simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9])
  rw [submonoidEnd.matrixIdentity_49, hw.submoduleEqCard_2 h (by omega), matrixIdentity_2, subIdentity_307 (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem submoduleInProof_80.cardBound_151 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v hvImpl => by
      linarith [hw.con v hvImpl, submonoidEnd.addBound_8 (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.matrixNonneg_44 h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v hvImpl).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [submonoidEndIdentity_20, hw.dg]
  linarith

theorem submoduleInProof_80.cardLeSubmodule_2 (hw : submoduleInProof_80 N z n w) (hw' : submoduleInProof_80 N z' n' w') (h : OnePointTopNormConData N z n)
    (h' : OnePointTopNormConData N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ radius (submoduleInProof_34 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.cardBound_151 h h3 h0
  have hd' := hw'.cardBound_151 (z' := z) h' h3 fun a ha b hb =>
    (matrixIdentity _ _).trans (h0 b hb a ha)
  simp only [boxMidIdentityEq (z' _)] at hd'
  have hsup := submonoidEnd.addBound_18 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : conePairing w w' ≤ 0 := by
    have := submonoidEnd.matrixBound_5 w w' a
    rwa [hw.ringHomBound ha (h.norm a ha), hw'.ringHomBound ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : radius (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [powEqMatrix, hw.norm, hw'.norm]
    linarith
  have key := powLeSubmodule_5 (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [subIdentity_307 (by omega)]; linarith)
  rwa [subIdentity_307 (by omega)] at key

end ArithmeticProofFramework.ResidueGeometry
