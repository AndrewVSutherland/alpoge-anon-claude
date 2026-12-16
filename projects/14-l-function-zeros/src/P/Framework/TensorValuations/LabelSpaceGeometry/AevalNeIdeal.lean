module

public import P.Framework.TensorValuations.LabelSpaceGeometry.DistCondition
public import P.Framework.TensorValuations.LabelSpaceGeometry.DataAt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type} {G : IccMaxData P}

theorem tendstoGtHyperfilter_3 {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem addIdentity_573 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aMemIntermediateField (G.aMemIntermediateField a b r) b τ) = G.d q (G.aMemIntermediateField a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine convexIccEq _ (valueEqZero_238 G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.addBound_12 a (G.aMemIntermediateField a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [mulIdentity_108 G a b hr, mulIdentity_108 G _ b hτ, mulIdentity_118 G a b hr]; ring
  · rw [mulIdentity_118 G _ b hτ, mulIdentity_118 G a b hr]; ring

theorem mulIdentity_761 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aMemIntermediateField (G.aMemIntermediateField a b r) a τ) = G.d q (G.aMemIntermediateField a b (r - τ * r)) := by
  have hza : G.d (G.aMemIntermediateField a b r) a = r * G.d a b := by rw [G.orCommEq, mulIdentity_108 G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine convexIccEq _ (valueEqZero_238 G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.addBound_12 _ (G.aMemIntermediateField a b r) b).trans_eq ?_)) q
  · rw [G.orCommEq, mulIdentity_118 G _ a hτ, hza]; ring
  · rw [G.orCommEq _ (G.aMemIntermediateField a b r), mulIdentity_108 G _ a hτ, hza, mulIdentity_118 G a b hr]; ring

noncomputable def aevalNeIdeal {Q : Type} (mvPolynomialEqLam : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then mvPolynomialEqLam b (t / β) else mvPolynomialEqLam a (-t / α)

namespace SmulBoxSpanDisjointUnionRightData
variable {Q : Type} {G₁ : TensorValuation Q} {mvPolynomialEqLam : P → ℝ → Q}

theorem srcEqConst {z a b : P} (h : SmulBoxSpanDisjointUnionRightData G z G₁ mvPolynomialEqLam) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (aevalNeIdeal mvPolynomialEqLam a b (G.d z a) (G.d z b) s) (aevalNeIdeal mvPolynomialEqLam a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (mvPolynomialEqLam b (u / G.d z b)) (mvPolynomialEqLam a (-v / G.d z a)) = |u - v| := fun u v hu hvImpl => by
    rw [G₁.orCommEq, h.addIdentity_203 hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold aevalNeIdeal
  split_ifs with hs ht ht
  · rw [h.mulIdentity_261 _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.orCommEq, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.mulIdentity_261 _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem powBoundInProof_831 {a b q : P} {r κ : ℝ} (h : SmulBoxSpanDisjointUnionRightData G (G.aMemIntermediateField a b r) G₁ mvPolynomialEqLam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (mvPolynomialEqLam q s) (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.aMemIntermediateField a b r)) * κ * t + (s * G.d q (G.aMemIntermediateField a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := tendstoGtHyperfilter_3 hd (t / G.d a b)
  have hZcLeLog_2 : G.d (G.aMemIntermediateField a b r) q = G.d q (G.aMemIntermediateField a b r) := G.orCommEq ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold aevalNeIdeal
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.powBoundInProof_286 b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [iccDistinct (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [addIdentity_573 a b q hr' hm, hZcLeLog_2]
      congr 4; field_simp
    · rw [mulIdentity_118 G a b hr', div_mul_cancel₀ _ hβ.ne', hZcLeLog_2]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.powBoundInProof_286 a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [iccDistinct ht'] with n ⟨hn, hm⟩
      rw [mulIdentity_761 a b q hr' hm, hZcLeLog_2]
      congr 4; field_simp; ring
    · rw [G.orCommEq _ a, mulIdentity_108 G a b hr', div_mul_cancel₀ _ hα.ne', hZcLeLog_2]; field_simp; ring

theorem cosSin_2 {a b q : P} {r θ : ℝ} (h : SmulBoxSpanDisjointUnionRightData G (G.aMemIntermediateField a b r) G₁ mvPolynomialEqLam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    DistCondition_5 G₁ (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b)) (mvPolynomialEqLam q s)
      (s • G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.aMemIntermediateField a b r)) * Real.cos θ * t + (s * G.d q (G.aMemIntermediateField a b r)) ^ 2 :=
    fun t => by
      rw [distEqPow_7]; simp
      linear_combination (s * G.d q (G.aMemIntermediateField a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine distCondition G₁ hγ (fun t => (h.powBoundInProof_831 hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.valueNonneg_14 ..) dist_nonneg two_ne_zero, hX, aevalNeIdeal, if_pos le_rfl, zero_div,
    G₁.orCommEq, h.mulIdentity_276 _ _ hs, G.orCommEq]
  ring

end SmulBoxSpanDisjointUnionRightData

theorem distEqZero_2 {Q₁ : Type} {G₁ : IccMaxData Q₁} {mvPolynomialEqLam : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : SmulBoxSpanDisjointUnionRightData G (G.aMemIntermediateField a b r) G₁.toTensorValuation mvPolynomialEqLam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r) {A B Q : EuclideanPlane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) (hQ1Impl : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : EuclideanPlane → Q₁, (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (mvPolynomialEqLam (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.aMemIntermediateField a b r) a = r * G.d a b := by rw [G.orCommEq, mulIdentity_108 G a b hr']
  have hzb := mulIdentity_118 G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.srcEqConst (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have hT0Impl : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := existsDifferentiableOnExp G₁ hγ (q := mvPolynomialEqLam q T) (Q := T • Q) (mul_pos hT0Impl hQ1Impl)
    (by rw [hQ]; exact h.cosSin_2 hr hd hab hγ hT0Impl.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.aMemIntermediateField (aevalNeIdeal mvPolynomialEqLam a b _ _ s) (mvPolynomialEqLam q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have coefficientNormInProof : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (mvPolynomialEqLam a 1) = 0
    rw [hA, e0, aevalNeIdeal, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact leftMemIccZeroLeOneEq G₁ _ _
  · show G₁.d (f B) (mvPolynomialEqLam b 1) = 0
    rw [hB, e0, aevalNeIdeal, if_pos hβ.le, div_self hβ.ne']
    exact leftMemIccZeroLeOneEq G₁ _ _
  · have e := hf' 0 T⁻¹ coefficientNormInProof
    rw [smul_smul, inv_mul_cancel₀ hT0Impl.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : EuclideanPlane) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (mvPolynomialEqLam q 1) = 0
    rw [e, aevalNeIdeal, if_pos le_rfl, zero_div, G₁.orCommEq]
    refine valueEqZero_238 G₁ ⟨(inv_pos.2 hT0Impl).le, coefficientNormInProof.le⟩ ?_ ?_
    · rw [h.mulIdentity_276 _ _ zero_le_one, h.mulIdentity_276 _ _ hT0Impl.le, one_mul, inv_mul_cancel_left₀ hT0Impl.ne']
    · rw [h.mulIdentity_261 _ zero_le_one hT0Impl.le, h.mulIdentity_276 _ _ hT0Impl.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem convexBound (h : ℝ) : Convex ℝ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : EuclideanPlane => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem funPropContinuousMem {h : ℝ} {c : EuclideanPlane} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : EuclideanPlane →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

theorem distNonneg (G : IccMaxData P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.aMemIntermediateField a b r))
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧
      ∀ (x : LabelledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.SupportBoxLogCardLE N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, mvPolynomialEqLam, hmodImpl, hvalImpl, hcone⟩ := blowupImpl G (G.aMemIntermediateField a b r)
  have hQ1Impl : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, hAlgebraMapIdentity_28⟩ := distEqZero_2 hcone hr hab hd hA hB hQ hQ1Impl
    (lt_add_of_pos_right 1 (div_pos hc hQ1Impl))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, hQ1Impl.le] <;> linarith
  obtain ⟨F', hhom, discriminantInProof_6, hle⟩ := G₁.existsFlat_2 f _ (convexBound _) c
    (funPropContinuousMem hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => discriminantInProof_6 O (hmodImpl O hO), fun x N ε l hN hε hl hvar => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (convexBound _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => mvPolynomialEqLam (x.y v) 1 } + ε * N :=
      G₁.logBoundAddLeAdd (x := { x with y := fun v => mvPolynomialEqLam (x.y v) 1 }) hN _ hε fun v => by
        refine bBound_3 _ hε ((sumLeDist_2 _ f _ (convexBound _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (hvar v)))
        rw [convexIccEq _ (hAlgebraMapIdentity_28 i)]
        exact pow_le_pow_left₀ (G₁.valueNonneg_14 ..) (hcone.leOfTendstoZeroLeOneLe _ _) 2
    _ ≤ G.val x + ε * N := by linarith [hvalImpl x]

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
