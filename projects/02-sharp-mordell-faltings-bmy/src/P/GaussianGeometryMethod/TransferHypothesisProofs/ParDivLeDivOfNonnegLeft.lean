import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

private theorem monoInProof_23 (parInProof_21 : NumberFieldCondition_3) (lamInProof_85 : SubmoduleDecCondition) (S : SubReadSurjReadData A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → submoduleInProof_16} {w : σ → 𝒜 → A.idealMvPowerSeries}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.SubmoduleFinrankBoundCondition Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.SubmoduleFinrankBoundCondition Z w a y e' p' m' := by
  classical
  exact (parInProof_21 S).mono h hm fun P hP hR =>
    (lamInProof_85 S P Z w a y e p hP hR).isOpenMemTarget y e' p' (by simpa using he) hp

private theorem arithmeticAllDegreesForm_63 {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.FamIsClosedIInterData R D y) (hD : D ≤ D') :
    A.FamIsClosedIInterData R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem powBoundInProof_555 {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hLogBound_46 : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) hLogBound_46

private theorem powBoundInProof_875 {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hJImpl : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hJ0Impl : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le hJImpl
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := hJImpl
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add hJ0Impl, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem powLeJ {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (hJImpl : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (hJ0Impl : 0 ≤ J) : t ^ 49 ≤ J := by
  have ht1Impl : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have hPowEqPowBound_2 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := hJImpl
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one hJ0Impl (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) ht1Impl]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := hPowEqPowBound_2
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem powLeU_2 {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 245 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 245 * Q ^ 3 * Q ^ 95 = 245 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (35 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 245 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 245 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem powBoundInProof_694 {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (hvImpl : 0 ≤ v) (hJImpl : 0 ≤ J) (hValueNonneg_22 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have hq0Impl : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have eqnsInProof_3 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have hPowEqLeSelfPow_4 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem singleSingleApply (j : Fin n) :
    (cardIffValuationIdentity (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [cardIffValuationIdentity, Pi.single_apply, Fin.ext_iff]

theorem parInProof_8 : ArithmeticAllDegreesFormCondition_46 := by
  intro parInProof_21 cardFinset_4 lamInProof_85 wittVector_117 logHeightInProof_8 finrankInProof_26 hScEqBy A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := finrankInProof_26 hP
  have hF := hScEqBy hP
  have hpb := logHeightInProof_8 hP
  have hParIdentity_2 : 100 ≤ Q := hP.par.hLe_4.1
  have hNLeQ : n ≤ Q := hP.par.hLe_4.2.2.1
  have hParIdentity : 8 ≤ V := hP.par.hLe_4.2.2.2.1
  have hQV : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have hOneLeMul_4 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have hFinrankIdentity_8 : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hParIdentity_2
  have hq1Impl : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast hParIdentity
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hQV
    exact_mod_cast this
  have extInProof : (1 : ℝ) ≤ U := (one_le_pow₀ hq1Impl).trans hU
  have hfg : 0 ≤ indicatorIdentity_3 A.F n := by unfold indicatorIdentity_3; positivity
  have hsum : (Q : ℝ) ^ 100 * indicatorIdentity_3 A.F n ≤ J := hP.par.size.2.2.2.2
  have hJ0Impl : 0 ≤ J := le_trans (mul_nonneg (by positivity) hfg) hsum
  have hPowIdentity_229 : t ^ 49 ≤ J :=
    powLeJ extInProof hP.par.hLe_4.2.2.2.2 hpb.1 hpb.2.1 hJ0Impl
  have hLeTransIdentity_19 : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ hq1Impl (by norm_num)).trans hU)).trans
      ((le_self_pow₀ extInProof (by norm_num)).trans hP.par.hLe_4.2.2.2.2)
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hPowIdentity_237 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ extInProof (by norm_num)
      _ ≤ t := hP.par.hLe_4.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ ht1Impl (by norm_num)
      _ ≤ J := hPowIdentity_229
  have ht2Impl : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ ht1Impl (by norm_num)
      _ ≤ J := hPowIdentity_229
  have hValueNonneg_22 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  have hx0 : 0 ≤ Ω.x := (Real.log_nonneg (le_max_left _ _)).trans (Ω.le.1 ∅)
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (by positivity) hPowIdentity_229
  refine ⟨fun b z j W hsize elimInProof_171 => ?_, fun y z hy hz hx => ?_⟩
  · have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have fixInProof_2 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans hNLeQ
    have hz : t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ (b = false → t ^ 2 + Ω.x ≤ z) := by
      obtain ⟨rfl, rfl⟩ | ⟨i, hi, hr, rfl⟩ : (b = true ∧ z = t ^ 2) ∨ ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          (b = false → ⌈2 * Ω.x / (J / (Q : ℝ) ^ 13)⌉₊ ≤ i) ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      · exact ⟨le_rfl, by linarith, fun h => absurd h (by decide)⟩
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have hPowEqDivNonneg : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJ0Impl (by norm_num) (hq.trans (le_self_pow₀ hq1Impl (by norm_num)))
      have hPowIdentity_257 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJ0Impl (by norm_num) (hq.trans (le_self_pow₀ hq1Impl (by norm_num)))
      have hIMemRange : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have hi0Impl : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have h12 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have ht0Impl := sq_nonneg t
      refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [(div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 (hr h))]
    have hint : ∀ N : ℤ, |(N : ℝ)| ≤ 1 → varLocalHeight (N : 𝓞 A.F) ≤ 0 := fun N h =>
      (cardFinset_4 (F := A.F) 0 0).2.2.2.2.2.2.1 N 0 le_rfl (by rwa [Real.exp_zero])
    have honeImpl : varLocalHeight (1 : 𝓞 A.F) ≤ 0 := by simpa using hint 1 (by simp)
    have hzeroImpl : varLocalHeight (0 : 𝓞 A.F) ≤ 0 := by simpa using hint 0 (by simp)
    have mulLeAdd : ∀ I : Finset (Fin Ω.r), RedBaseCondition n ((insertRangeSubmodule S Q V U j₀ J t Ω).row b I) ∧
        max (t ^ 2) (z - if I = ∅ then 0 else Ω.x) + varLocalHeight ((insertRangeSubmodule S Q V U j₀ J t Ω).row b I) ≤ z := by
      intro I
      by_cases hI : I = ∅
      · have e : (insertRangeSubmodule S Q V U j₀ J t Ω).row b I = 1 := by
          subst hI
          cases b
          exacts [Ω.one, if_pos rfl]
        rw [e, if_pos hI, sub_zero, max_eq_right hz.1]
        exact ⟨Ω.one ▸ Ω.flat ∅, by linarith⟩
      rw [if_neg hI]
      cases b
      · have := max_le (le_sub_iff_add_le.2 (hz.2.2 rfl)) (le_refl (z - Ω.x))
        exact ⟨Ω.flat I, (add_le_add this (Ω.le.1 I)).trans_eq (sub_add_cancel _ _)⟩
      · have e : (insertRangeSubmodule S Q V U j₀ J t Ω).row true I = 0 := if_neg hI
        rw [e]
        exact ⟨fun _ _ _ => ⟨0, by simp⟩, by linarith [max_le hz.1 (sub_le_self z hx0)]⟩
    have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (expLogFinrank S V U J t).N := by
      show _ ≤ 2 ^ (U + 2)
      have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hFinrankIdentity_8
      have h3 : 2 ≤ 2 ^ U :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
      rw [Fintype.card_finset, Fintype.card_fin, pow_add]
      omega
    set c : ℕ := ((j : ℕ) + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with hCEqAdd
    have hS := wittVector_117 (expLogFinrank S V U J t) hL G _ hF ((insertRangeSubmodule S Q V U j₀ J t Ω).row b)
      (fun I => max (t ^ 2) (z - if I = ∅ then 0 else Ω.x)) z ⟨∅, by cases b; exacts [Ω.one, if_pos rfl]⟩
      (fun I => (mulLeAdd I).1) (fun I => ⟨le_max_left _ _, (mulLeAdd I).2⟩) hcard
      (show _ ≤ (V : ℝ) * J by nlinarith [hz.2.1]) ((j : ℕ) + 1) hj
    unfold LiftData.CosSinDistCondition at hS
    rw [singleSingleApply] at hS
    obtain ⟨y, hy1, hy2⟩ := hS W elimInProof_171
    have cardInProof_126 : c * V * Q ^ 95 ≤ U := powLeU_2 hParIdentity_2 hj hNLeQ (hP.par.count G.r G.r_le)
    have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast cardInProof_126
    have hcU : (c : ℝ) ≤ U := by
      have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq1Impl)
      have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
        rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      linarith
    have hX : indicatorIdentity_3 A.F n * (Q : ℝ) ^ 95 ≤ 3 * J := by
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1Impl (show 95 ≤ 100 by norm_num)) hfg]
    refine ⟨y, arithmeticAllDegreesForm_63 hy1 ?_, monoInProof_23 parInProof_21 lamInProof_85 S hy2 (powBoundInProof_555 hq1Impl hU (NNReal.coe_nonneg _) hcU)
      le_rfl (powBoundInProof_875 hq1Impl hU hPowIdentity_237 hcU)⟩
    have key := powBoundInProof_694 (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J) (κ := S.κ) (c := c)
      (a := ((j : ℕ) : ℝ) + 1) (z := z) hq extInProof hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ0Impl hValueNonneg_22 hL.lam.2.2 ha0 fixInProof_2 hX
    rw [Nat.cast_succ]
    exact key
  · obtain ⟨c, h1, h2, h3⟩ := Ω.hCIdentity y z hy hz hx
    refine ⟨c, h1, h2, fun I => (h3 I).trans (Real.exp_le_exp.2 ?_)⟩
    have h : logFinrank_5 A.F ≤ J / (Q : ℝ) ^ 13 := by
      have elimInProof_170 : (Q : ℝ) ^ 13 ≤ t := ((pow_le_pow_right₀ hq1Impl (by norm_num)).trans hU).trans
        ((le_self_pow₀ extInProof (by norm_num)).trans hP.par.hLe_4.2.2.2.2)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul hP.par.degree.2 elimInProof_170 (by positivity) (by linarith)]
    exact sub_le_sub_right (add_le_add le_rfl h) _

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
