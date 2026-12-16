module
public import P.PrimeDigitModels.StableGLModPrimePower.Cone

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry BinaryForms

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

omit [IsCompleteCAT0 X] in
theorem uEqW {u w : X} (h : radius u ^ 2 ≤ radius w ^ 2) (h' : radius w ^ 2 ≤ conePairing u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), integrableOnEqIoi u w])

theorem xEqY_26 {x y : X} {r : ℝ} (hx : radius x ^ 2 ≤ r) (hy : radius y ^ 2 ≤ r)
    (h : r ≤ radius (IsCompleteCAT0.mid x y) ^ 2) : x = y := by
  have cn := IsCompleteCAT0.distBound_20 x y 0
  simp only [dist_comm (0 : X), radius] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem midLeR {x y : X} {r : ℝ} (hx : radius x ^ 2 ≤ r) (hy : radius y ^ 2 ≤ r) :
    radius (IsCompleteCAT0.mid x y) ^ 2 ≤ r := by
  have cn := IsCompleteCAT0.distBound_20 x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [radius] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem rLeMatrix_3 {z x y : X} {r : ℝ} (hx : r ≤ conePairing z x) (hy : r ≤ conePairing z y) :
    r ≤ conePairing z (IsCompleteCAT0.mid x y) := by
  have := matrixInProof_147 z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [IsCompleteCAT0.mid]
  linarith

theorem powLeMatrix_6 {t u y : X} {δ : ℝ} (h : radius t ^ 2 ≤ conePairing t u) (isOpenMemTarget : dist t y ≤ δ) :
    radius y ^ 2 - 3 * radius u * δ - δ ^ 2 ≤ conePairing u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans isOpenMemTarget
  have submoduleInProof_36 : radius t ≤ radius u := by
    nlinarith [abs_le.1 (matrixLeMul t u), valueNonneg t, valueNonneg u]
  have hy : radius y ≤ radius t + δ := by unfold radius; linarith [dist_triangle y t 0, dist_comm y t]
  rw [matrixIdentity] at h
  nlinarith [matrixLeDist u t y, mul_le_mul_of_nonneg_left isOpenMemTarget (valueNonneg u), valueNonneg y]

omit [IsCompleteCAT0 X] in
theorem powLeMatrix_9 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * radius w' ^ 2 ≤ conePairing u w') :
    radius w ^ 2 ≤ conePairing u w := by
  choose! w' isOpenMemTarget bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => isOpenMemTarget t ht.1 ht.2) lin
  have ci : Continuous fun x : X => conePairing u x :=
    continuousGtMatrix.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => radius x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section MvPolynomialPolynomialConstBallData
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem updateInsertSubsetIffLe {z : OnePoint K → M.F} (topInProof : L2Filtration.IsOpposite (z a) (z c)) (s : OnePoint K) :
    radius (frobeniusLimit p {a, b, c} z s) ≤ radius (z b) := by
  set z₀ := Function.update z b 0
  have zero : frobeniusLimit p {a, b, c} z₀ s = 0 := by
    rw [offRangeConditionEq p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v hvImpl hn => by
      obtain rfl : v = b := by simp at hvImpl hn; tauto
      simp [z₀], injInjectiveEq p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact topInProof
  simpa [hab, hac, hbc, z₀, radius, hbc.symm, zero] using distBound_8 p {a, b, c} z z₀ s

theorem cardBound_34 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : L2Filtration.IsOpposite V V')
    (topInProof : L2Filtration.IsOpposite (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), L2Filtration.PairingsCancelOnSteps V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : radius (submoduleInProof_34 p {a, b, c} z') ≤ radius (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := frobeniusLimit p N z a
  have shift : frobeniusLimit p N z' a = h ⊞₂ V := by
    have e := sumIdentity_6 p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine rangeConditionOnePointEq p N z' _ a fun v hvImpl => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl | rfl <;> simp [*]
  have sum := matrixBound_6 p N z a V'
  have topIdentity := matrixBound V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from topInProof, show conePairing V (0 : M.F) = 0 by simp [conePairing, radius]] at topIdentity
  simp [N, hab, hac, hbc] at sum
  have prod : conePairing h V ≤ conePairing (z b) V := by
    linarith [(hV.sEqStep _).1 (hk a (by simp [N])), (hV.sEqStep _).1 (hk b (by simp [N])),
      (hV.sEqStep _).1 (hk c (by simp [N])), matrixIdentity V (z a),
      matrixIdentity V (z c), matrixNonpos_2 hV h]
  rw [submoduleIdentity_7 p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 ?_
  rw [powEqMatrix, powEqMatrix, matrixIdentity V (z b)]
  nlinarith [valueNonneg h, updateInsertSubsetIffLe p hab hac hbc topInProof a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem powLeMatrix_7 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ conePairing (r v) (frobeniusLimit p N z s)) :
    radius (submoduleInProof_34 p N z) ^ 2 ≤ conePairing (submoduleInProof_34 p N z) (submoduleInProof_34 p N z') := by
  have H := submoduleInProof_52 p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have hMatrixIdentity_79 : ∀ v ∈ N, 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ (r v)) (submoduleInProof_34 p N z) := fun v hvImpl =>
    ge_of_tendsto' (submonoidEnd.tendstoGtMatrix _ _) fun s => by
      rw [submonoidEnd.zIdentity_3, submoduleIdentity_2]; exact pos v hvImpl s
  have step : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z) ≤ submonoidEnd.isIntegralToSubring v (z' v) (submoduleInProof_34 p N z) := fun v hvImpl => by
    rw [e v hvImpl]; linarith [submonoidEnd.addBound_8 (submoduleInProof_34 p N z) v (z v) (r v), hMatrixIdentity_79 v hvImpl]
  have deg : submonoidEnd.TotalDegreeTopCondition N z (submoduleInProof_34 p N z) ≤ submonoidEnd.TotalDegreeTopCondition N z' (submoduleInProof_34 p N z) := by
    unfold submonoidEnd.TotalDegreeTopCondition; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (submoduleInProof_52 p N z').le _ H.fin]

end MvPolynomialPolynomialConstBallData

section CoprimeCardCondition
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem subfieldDistinct : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem subfieldEqA : onePointZMod_8 a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := by
  simp [onePointZMod_8]

theorem subfieldEqB : onePointZMod_8 a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by
  simp [onePointZMod_8]

theorem onePointEqC : onePointZMod_8 a b c OnePoint.infty = c := by
  simp [onePointZMod_8]

variable {a b c}
theorem unfoldOnePoint {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (PrimeFieldClosure p)) :
    P (onePointZMod_8 a b c v) := by
  unfold onePointZMod_8; split_ifs <;> assumption

theorem unfoldEqInProof_2 (a' b' c' : M.F) (v : OnePoint (PrimeFieldClosure p)) :
    onePointZMod_8 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = onePointZMod_8 a b c v ⊞₂ onePointZMod_8 a' b' c' v := by
  unfold onePointZMod_8; split_ifs <;> rfl

variable {V V' : M.F} (hV : L2Filtration.IsOpposite V V') (isNonarchimedeanFactorial : L2Filtration.PairingsCancelOnSteps V V' a) (cardFactorial : L2Filtration.PairingsCancelOnSteps V V' b)
  (toSubringInProof : L2Filtration.PairingsCancelOnSteps V V' c)
include hV isNonarchimedeanFactorial cardFactorial toSubringInProof

theorem cardBoundSubfieldDistinctLe (topInProof : L2Filtration.IsOpposite a c) :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 a b (c ⊞₂ V))) ≤ radius (V ⊞₂ b) := by
  classical
  have := cardBound_34 p subfieldDistinct (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := onePointZMod_8 a b c) (z' := onePointZMod_8 a b (c ⊞₂ V)) hV (by rwa [subfieldEqA, onePointEqC])
    (fun v _ => unfoldOnePoint isNonarchimedeanFactorial cardFactorial toSubringInProof v) (by simp [onePointZMod_8]) (by simp [onePointZMod_8]) (by simp [onePointZMod_8])
  rw [subfieldEqB] at this
  convert this using 4
  unfold onePointZMod_3; rfl

theorem cardBoundSubfieldDistinctLe_2 (topInProof : L2Filtration.IsOpposite b c) :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 a b (c ⊞₂ V))) ≤ radius (V ⊞₂ a) := by
  classical
  have := cardBound_34 p subfieldDistinct.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := onePointZMod_8 a b c) (z' := onePointZMod_8 a b (c ⊞₂ V)) hV (by rwa [subfieldEqB, onePointEqC])
    (fun v _ => unfoldOnePoint isNonarchimedeanFactorial cardFactorial toSubringInProof v) (by simp [onePointZMod_8]) (by simp [onePointZMod_8]) (by simp [onePointZMod_8])
  rw [subfieldEqA, Finset.insert_comm] at this
  convert this using 4
  unfold onePointZMod_3; rfl

end CoprimeCardCondition

theorem submoduleMatrix_32 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} {Z : MixedSampleSpace → Γ}
    {N : Finset (OnePoint (PrimeFieldClosure p))} {z : OnePoint (PrimeFieldClosure p) → W.M.F} (hz : ∀ v ∈ N, IsFixedByStabilizer Z (z v))
    (s) : IsFixedByStabilizer Z (frobeniusLimit p N z s) := fun g hg =>
  (appRangeCondition p N z s (W.act.hom g) (W.rank_act g Unit)).symm.trans
    (rangeConditionOnePointEq p N _ _ s fun v hvImpl => hz v hvImpl g hg)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
