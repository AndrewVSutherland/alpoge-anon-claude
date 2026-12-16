module

public import P.Framework.TensorValuations.LiouvilleFlats.LiouvilleCondition
public import P.Framework.TensorValuations.LiouvilleFlats.LenIntegral

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlane} {e : weierstrassCurveSubmodule → Λ}

open Classical in
noncomputable def liouvilleInProof_71 (e : weierstrassCurveSubmodule → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ LiouvilleCondition e z.1 z.2}

theorem liouvilleIff {p q : Λ} : (p, q) ∈ liouvilleInProof_71 e ↔ p ≠ q ∧ LiouvilleCondition e p q := by
  simp [liouvilleInProof_71]

theorem injectivePos (he : ∀ l, pos (e l) = euclideanSpaceSingle l) : (liouvilleInProof_71 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), liouvilleIff.2 ⟨fun h => ?_, injectiveZeroNeOne he true true⟩⟩
  have := injectiveInProof_36 ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem pushCutAndInteriorCoordinates (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (evalEqNatDegree : ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ liouvilleInProof_71 e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (labelledTensor (ℓ i) id) + ρ i * s ≤ f.val (labelledTensor b id))
    (h : ∀ f : TensorValuation Λ, f.MemUnivCondition → (∀ p q, LiouvilleCondition e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (labelledTensor (ℓ i) id) + ρ i ≤ f.val (labelledTensor b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (labelledTensor x id) +
          f.val (labelledTensor b id)) :
    MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates Q)) (tensorKroneckerProduct x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine MemExpCondition.expBound_12 (hx.1.kroneckerMapEqTrace hb.1) (valueNeZero_9 hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (polynomialLeLog_2 f e Q).trans ?_
  obtain ⟨s, hs, hd, hvImpl⟩ := evalEqNatDegree f
  have hd' : ∀ p q, LiouvilleCondition e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | hNeInProof
    · simp [f.valueEqZero_35]
    · exact hd (p, q) (liouvilleIff.2 ⟨hNeInProof, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [sumLeMul_6 he f le_rfl hd', f.valueNonneg_3 (labelledTensor x id), f.valueNonneg_3 (labelledTensor b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.evalIff _ hsi)
    (fun p q hpq => by rw [TensorValuation.evalIffEqMul, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [TensorValuation.evalIffEqMul_2]
      linarith [mul_le_mul_of_nonneg_left (hvImpl i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [TensorValuation.evalIffEqMul, TensorValuation.evalIffEqMul_2, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem logBound_397 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem expBound_14 {ι : Type} [Fintype ι] (l : ι → LabelledTensor EuclideanPlane) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).logCard_3) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).logCard_3 := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).logCard_3 + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, hm2Impl⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).logCard_3 + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem integralBound_5 (F : Flat) (hF : F.MemUnivCondition) (hF' : F.IsPositivelyHomogeneous) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → LabelledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : weierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanSpaceSingle l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabelledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCard_3 ≤ N
          →
        (∀ G : Flat, G.MemUnivCondition → G.IsPositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates (Fin w))) (tensorKroneckerProduct (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (labelledTensor b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', hInfinitePlaceEqLeMaxLeft, sideInProof_6⟩ := expBound_14 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := distBound_133 F l hl hκ' sideInProof_6
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := distLePos hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, hMultiplicative, hValueNonneg_25, hIdealInclusionEqDifPos⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : TensorValuation Λ) i, G.val (labelledTensor (ℓ i) id) = G.val (labelledTensor (l i).T (π ∘ (l i).y)) := by
    choose q hq hLogLePow_13 using fun i => cNeNatAbs (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (hLogLePow_13 i).push _,
      fun i hi => pushNeZero (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have hComapSubmoduleEqPolynomial : ∀ i, (F.comapSubmodule pos).val (labelledTensor (ℓ i) id) = F.val (labelledTensor (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => hIdealInclusionEqDifPos _ i
  obtain ⟨c, hc, hcat⟩ := polynomialBound_16 (F.comapSubmodule pos)
    (injectivePos he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (liouvilleIff.1 hz).1))
    (fun z _ => by rw [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist])
    hMultiplicative (hValueNonneg_25 i₀ h₀)
  obtain ⟨ϱ, hLamBound_3⟩ := exists_nat_gt (2 * c / κ)
  have hValueNonneg_43 : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt hLamBound_3
  have hMulEqDivLtIff : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 hLamBound_3
  obtain ⟨M, hFLeM_2⟩ := Finite.exists_le fun i => F.val (labelledTensor (l i).T (pos ∘ π ∘ (l i).y))
  have hM0Impl : 0 ≤ M := (F.valueNonneg_3 _).trans (hFLeM_2 i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have hPush : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have ht0Impl : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 hM0Impl]
  have hcKImpl : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast hValueNonneg_43, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN hxNImpl hvImpl
  have inlInr : 0 ≤ N := by linarith
  have hNMembership : v ≤ N := (hvImpl F hF hF' fun i => by linarith).trans <| by
    simpa using F.mulBoundInProof_29 (x.univMemUniv.mono hxNImpl) 0 zero_le_one fun u => by
      rw [F.d_eq_dist, dist_zero_left]; exact hxy u
  obtain ⟨w, hw2Impl, hwl, hwu⟩ := logBound_397 (mul_pos ht0Impl (by linarith : 0 < N))
  have hNormEqLtOfLeOfLt : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have hLogEqBy_36 : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 hM0Impl) inlInr, mul_nonneg hValueNonneg_43.le inlInr]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have hMulEqGcongr : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le inlInr (by linarith [mul_nonneg hκ'.le inlInr])) hValueNonneg_43.le
  obtain ⟨a, ha1Impl, ha2Impl⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, hbIImpl, hb0Impl, hAlgebraMapEqHb, hbz, hbF, hbs⟩ := hcat a Γ fun i => by
    rw [hComapSubmoduleEqPolynomial]
    linarith [mul_le_mul ha2Impl (hFLeM_2 i) (F.valueNonneg_3 _) (mul_nonneg hα0 inlInr),
      div_nonneg (mul_nonneg hValueNonneg_43.le inlInr) hγ.le,
      mul_nonneg (mul_nonneg hα0 hM0Impl) inlInr, mul_nonneg hValueNonneg_43.le inlInr]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg hValueNonneg_43.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) ht0Impl.le) inlInr]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, hw2Impl, hbIImpl, pushCutAndInteriorCoordinates he (Fin w)
    ⟨(hxI.push _).finrankEqSubmodule _, valueNeZero_8 (pushNeZero hx0 _) _⟩ ⟨hbIImpl, hb0Impl⟩ ℓ a
    _ hbs fun f hf hd expLeExp_5 => ?_, hAlgebraMapEqHb.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) inlInr,
      mul_nonneg hcKImpl inlInr], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := sumLeMul_6 he f zero_le_one (by simpa using hd)
    have hb := expLeExp_5 i₀ (hValueNonneg_25 i₀ h₀)
    rw [hComapSubmoduleEqPolynomial, F.const _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg hValueNonneg_43.le (f.valueNonneg_3 (labelledTensor x.T (π ∘ x.y)))
    have hGrpOverIdentity_10 : Γ ≤ f.val (labelledTensor b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.valueNonneg_3 (labelledTensor (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy hxNImpl hvImpl f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := expLeExp_5 i (hValueNonneg_25 i hTi)
      rw [hIdealInclusionEqDifPos, hComapSubmoduleEqPolynomial] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.valueNonneg_3 _) h3 : u ≤ _) hValueNonneg_43.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [TensorValuation.comapSubmoduleIdentity_14, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 hValueNonneg_43.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) hValueNonneg_43.le) inlInr,
      le_mul_of_one_le_right (mul_nonneg hValueNonneg_43.le hκ.le) hN]

end Liouville

end ArithmeticProofFramework
