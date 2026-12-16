module
public import P.GaussianGeometryMethod.UltralimitSequences.TowerConstants
public import P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition
import P.GaussianGeometryMethod.UltralimitSequences.SqrtBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

private theorem distStrictBound (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ depthInProof_6 n r ≤ 1 ∧ c * depthInProof_6 n r ≤ ε := by
  have hc : Tendsto (fun r => c * depthInProof_6 n r) atTop (𝓝 0) := by
    simpa using (tendstoAtTop_8 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendstoAtTop_8 n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, hvImpl, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, hvImpl, h₁, h₂⟩

private theorem powBoundInProof_174 {m v T : ℝ} (hm : 0 ≤ m) (hvImpl : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm hvImpl.le, mul_assoc, ← Real.rpow_add hvImpl]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm hvImpl.le) h (by norm_num))
    (Real.rpow_nonneg hvImpl.le _)

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
set_option linter.unusedVariables false in
theorem filterLeMvPolynomial (hn : 0 < R.n) (d : BaseRedAlgebraMapOnFunData R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.FilterExpCondition_2 (coeffEqSupport N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toConeActMulActionDepthData.CharZeroInjectiveCondition, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.submoduleRatFunc d x - ε * idealEqLog x ≤ τ.mvPolynomialInProof_4 x := by
  set S := ∑ k, idealEqLog (AsymptoticsMeasureRealNonnegTheory.subringIdentity W d k)
  set T := ∑ k, d.t k
  set q := √W.toConeActMulActionDepthData.z2Impl
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.valuePos_5 k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN inlInr ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := distStrictBound R.n (T * q) (half_pos hε)
  obtain ⟨v, hvImpl, hvSImpl, algebraMapInProof_153⟩ := powPos_3 S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, hValuationSubringBound, hSphereMembership⟩ := AsymptoticsMeasureRealNonnegTheory.tNeZMod W d hN inlInr hr hvImpl
  have he : 0 ≤ depthInProof_6 R.n r := by unfold depthInProof_6; positivity
  have algebraMapInProof_147 : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) hvImpl.le
  have hSqImpl : S + depthInProof_6 R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + depthInProof_6 R.n r * q) := by
          rw [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hValuationSubringBound]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (powBoundInProof_174 (Nat.cast_nonneg _) hvImpl hm) (by norm_num))
            hSqImpl (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg hvImpl.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + depthInProof_6 R.n r * q) := by rw [hValuationSubringBound]; ring
      _ ≤ T * (S + q) := mul_le_mul hm hSqImpl (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (depthInProof_6 R.n r * q) ≤ ε := by
      have : T * (depthInProof_6 R.n r * q) = T * q * depthInProof_6 R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ idealEqLog x)
    linarith [hSphereMembership x]

theorem distNonnegLeOfForallPosLeAddLe_2 (hn : 0 < R.n) (d : BaseRedAlgebraMapOnFunData R) (x : W.X) : W.submoduleRatFunc d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filterLeMvPolynomial hn d
  have one : R.FilterExpCondition_2 (coeffEqSupport fun _ => 1) := by
    have e : coeffEqSupport (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact UltrafilterFilterAtTopUniformOnData.cGt 1
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  have isOpenMemTarget : ∀ ε > 0, W.submoduleRatFunc d x ≤ W.D x + 2 * ε * idealEqLog x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.hMvPolynomialLeBound τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * idealEqLog x + 1 := by linarith
  have h := isOpenMemTarget (δ / (2 * idealEqLog x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * idealEqLog x + 1)) * idealEqLog x ≤ δ := by
    rw [show 2 * (δ / (2 * idealEqLog x + 1)) * idealEqLog x = δ * (2 * idealEqLog x) / (2 * idealEqLog x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem matrixBound_68 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MeasureUniformOnCondition (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.logHeightLeFinrank_2 (z α)) (hu : R.subfieldInProof_2 Z t) (x : W.X) :
    ∑ α, t α * matrixInProof x (W.toConeActMulActionDepthData.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : BaseRedAlgebraMapOnFunData R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, detEqFromCols := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, valuePos_5 := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      hElimGt := fun k => by
        have hZImpl : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.LocMeasureCondition_2 (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [hZImpl, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      valuePos_32 := fun α => α.2.trans_le (ht α.1).2
      valuationIdentity_2 := fun Q hQ elimInProof_170 =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (elimInProof_170 k).1)
          fun k => Or.inr (elimInProof_170 k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.toConeActMulActionDepthData.ζ 1 (Z k.1) := by
    intro k
    have hZImpl : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [hZImpl]
    exact W.toConeActMulActionDepthData.toEmbeddingAbsurdGt (ConeActMulActionDepthData.FamImpl.famInProof_2 (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.submoduleRatFunc d x = ∑ α, t α * matrixInProof x (W.toConeActMulActionDepthData.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hNeInProof =>
      lt_of_le_of_ne (ht α).1 fun h0 => hNeInProof (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.distNonnegLeOfForallPosLeAddLe_2 hn d x

theorem sumIdentity_75 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logHeightLeFinrank_2 (z α) := by
  refine le_antisymm (W.toConeActMulActionDepthData.sumBound_48 h.addGtLog (ConeActMulActionDepthData.FamImpl.famInProof_2 h).2 w) ?_
  have low := W.matrixBound_68 hn h.addGtLog (fun α => ⟨(h.2.1 α).valueNonneg_55.1, le_rfl⟩) h.detNeAlgebraMap (W.K Z w)
  calc ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logHeightLeFinrank_2 (z α)
      = ∑ α, R.logHeightLeFinrank_2 (z α) * matrixInProof (W.K Z w) (W.toConeActMulActionDepthData.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.toConeActMulActionDepthData.matrixIdentity_218 (ConeActMulActionDepthData.FamImpl.famInProof_2 h), mul_comm]
    _ ≤ _ := low

theorem univInProof_4 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) : W.toConeActMulActionDepthData.RangeValuationSubringCondition 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := ConeActMulActionDepthData.FamImpl.famInProof_2 hc
  refine W.toConeActMulActionDepthData.boundSubsingleton h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.toConeActMulActionDepthData.combIdentityFamEq hF, ← W.toConeActMulActionDepthData.addIdentity_24 hF, W.sumIdentity_75 hn hc, W.sumIdentity_75 hn hc,
    W.sumIdentity_75 hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [eNNRealLeMetric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end DistGtValuationSubringFilterDepth

end ArithmeticProofFramework.Ultralimits
