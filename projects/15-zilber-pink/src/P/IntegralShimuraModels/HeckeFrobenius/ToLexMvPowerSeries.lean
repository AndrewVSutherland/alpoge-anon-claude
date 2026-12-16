import Mathlib

set_option autoImplicit false

namespace PureShimura.distLeAdd.T
open MvPowerSeries Finsupp

variable {n : ℕ} {K : Type*} [CommRing K] {v : AbsoluteValue K ℝ} (sumLeMul : IsNonarchimedean v) {ρ : ℝ} (hρ : 0 < ρ)
noncomputable def logHeightLeFinrank_2 (v : AbsoluteValue K ℝ) (ρ : ℝ) (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : ℝ :=
  v (coeff I f) * ρ ^ I.degree
include sumLeMul

theorem sumEqRange_2 {ι : Type*} (s : Finset ι) (F : ι → K) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (h : ∀ x ∈ s, v (F x) * w < b) :
    v (∑ x ∈ s, F x) * w < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (mul_le_mul_of_nonneg_right (sumLeMul _ _) hw).trans_lt ?_
    rw [max_mul_of_nonneg _ _ hw]
    exact max_lt (h a (Finset.mem_insert_self ..)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem infinitePlaceLeLogHeight {ι : Type*} (s : Finset ι) (F : ι → K) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (h : ∀ x ∈ s, v (F x) * w ≤ b) :
    v (∑ x ∈ s, F x) * w ≤ b :=
  le_of_forall_gt fun _ hc => sumEqRange_2 sumLeMul s F hw (hb.trans_lt hc) fun x hx => (h x hx).trans_lt hc
include hρ

omit sumLeMul in
theorem valueNonneg_55 (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : 0 ≤ logHeightLeFinrank_2 v ρ f I :=
  mul_nonneg (v.nonneg _) (pow_pos hρ _).le

omit sumLeMul hρ in
theorem coeffEqMul_4 (f g : MvPowerSeries (Fin n) K) {I : Fin n →₀ ℕ} {x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
    (hx : x.1 + x.2 = I) : v (coeff x.1 f * coeff x.2 g) * ρ ^ I.degree = logHeightLeFinrank_2 v ρ f x.1 * logHeightLeFinrank_2 v ρ g x.2 := by
  rw [← hx, map_add, pow_add, map_mul, logHeightLeFinrank_2, logHeightLeFinrank_2]; ring

theorem mulLeAdd_9 {f g : MvPowerSeries (Fin n) K} {b c : ℝ} {I : Fin n →₀ ℕ} (hf : ∀ J, J.degree ≤ I.degree → logHeightLeFinrank_2 v ρ f J ≤ b)
    (hg : ∀ J, J.degree ≤ I.degree → logHeightLeFinrank_2 v ρ g J ≤ c) : logHeightLeFinrank_2 v ρ (f * g) I ≤ b * c := by
  have hb := (valueNonneg_55 hρ f I).trans (hf I le_rfl)
  rw [logHeightLeFinrank_2, coeff_mul]
  refine infinitePlaceLeLogHeight sumLeMul _ _ (pow_pos hρ _).le (mul_nonneg hb ((valueNonneg_55 hρ g I).trans (hg I le_rfl))) fun x hx => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have d : x.1.degree + x.2.degree = I.degree := by rw [← e, map_add]
  rw [coeffEqMul_4 f g e]
  exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (valueNonneg_55 hρ _ _) hb

omit sumLeMul hρ in
theorem mvPowerSeriesIdentity_34 [Nontrivial K] [NoZeroDivisors K] (I : Fin n →₀ ℕ) : logHeightLeFinrank_2 v ρ (1 : MvPowerSeries (Fin n) K) I = if I = 0 then 1 else 0 := by
  rw [logHeightLeFinrank_2, coeff_one]; split_ifs with h <;> simp [h]

variable [Nontrivial K] [NoZeroDivisors K]
theorem powBoundInProof_1576 {f : MvPowerSeries (Fin n) K} {b : ℝ} (hf : ∀ J, logHeightLeFinrank_2 v ρ f J ≤ b) (k : ℕ) : ∀ I, logHeightLeFinrank_2 v ρ (f ^ k) I ≤ b ^ k := by
  induction k with
  | zero => intro I; rw [pow_zero, mvPowerSeriesIdentity_34]; split_ifs <;> simp
  | succ k ih => intro I; rw [pow_succ, pow_succ]; exact mulLeAdd_9 sumLeMul hρ (fun J _ => ih J) fun J _ => hf J

theorem prodLeDegree {a : Fin n → MvPowerSeries (Fin n) K} {b : ℝ} (ha : ∀ s J, logHeightLeFinrank_2 v ρ (a s) J ≤ b) (d : Fin n →₀ ℕ) :
    ∀ I, logHeightLeFinrank_2 v ρ (d.prod fun s e => a s ^ e) I ≤ b ^ d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => intro I; rw [prod_zero_index, mvPowerSeriesIdentity_34]; split_ifs <;> simp
  | add d e hd he =>
    intro I
    rw [prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, map_add, pow_add]
    exact mulLeAdd_9 sumLeMul hρ (fun J _ => hd J) fun J _ => he J
  | single s e => intro I; rw [prod_single_index (h := fun s e => a s ^ e) (pow_zero _), degree_single]; exact powBoundInProof_1576 sumLeMul hρ (ha s) e I

theorem cBound_34 {a : Fin n → MvPowerSeries (Fin n) K} (a0 : ∀ s, constantCoeff (a s) = 0) {b c : ℝ}
    (ha : ∀ s J, logHeightLeFinrank_2 v ρ (a s) J ≤ b) {f : MvPowerSeries (Fin n) K} {I : Fin n →₀ ℕ} (hc : 0 ≤ c)
    (hf : ∀ J, J.degree ≤ I.degree → logHeightLeFinrank_2 v b f J ≤ c) : logHeightLeFinrank_2 v ρ (subst a f) I ≤ c := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero a0
  rw [logHeightLeFinrank_2, coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f I)]
  refine infinitePlaceLeLogHeight sumLeMul _ _ (pow_pos hρ _).le hc fun d _ => ?_
  rw [smul_eq_mul, map_mul, mul_assoc]
  by_cases hd : d.degree ≤ I.degree
  · exact (mul_le_mul_of_nonneg_left (prodLeDegree sumLeMul hρ ha d I) (v.nonneg _)).trans (hf d hd)
  · have o : (d.degree : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
      refine le_trans ?_ (le_order_prod _ _)
      rw [degree_apply, Nat.cast_sum]
      exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (a0 s)
    rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast not_le.mp hd) o)]
    simpa using hc

theorem tLeLog (h1 : ρ < 1) {a : Fin n → MvPowerSeries (Fin n) K} (a0 : ∀ s, constantCoeff (a s) = 0) {ε C : ℝ} (hε : ε < 1)
    (a1 : ∀ s J, v (coeff J (a s)) ≤ 1 ∧ (J.degree = 1 → v (coeff J (a s)) ≤ ε)) {ι : Type*} [Fintype ι]
    {f : ι → MvPowerSeries (Fin n) K} {A : ι → ι → MvPowerSeries (Fin n) K} (hA : ∀ i j J, v (coeff J (A i j)) ≤ C)
    (hf : ∀ i, f i = ∑ j, A i j * subst a (f j)) : ∃ c, ∀ i I, logHeightLeFinrank_2 v ρ (f i) I ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have valuationBound : ∀ k : ℕ, ∃ i I, I.degree ≤ k ∧ ∀ j J, J.degree ≤ k → logHeightLeFinrank_2 v ρ (f j) J ≤ logHeightLeFinrank_2 v ρ (f i) I := fun k => by
    obtain ⟨x, hx, h⟩ := Set.exists_max_image _ (fun x : ι × (Fin n →₀ ℕ) => logHeightLeFinrank_2 v ρ (f x.1) x.2)
      ((Set.finite_univ (α := ι)).prod (finite_of_degree_le k)) ⟨(i₀, 0), trivial, by simp⟩
    exact ⟨x.1, x.2, hx.2, fun j J hJImpl => h (j, J) ⟨trivial, hJImpl⟩⟩
  have hC : 0 ≤ C := (v.nonneg _).trans (hA i₀ i₀ 0)
  set q := max ε ρ
  have q0 : 0 < q := lt_max_of_lt_right hρ
  have q1Impl : q < 1 := max_lt hε h1
  obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by linarith : 0 < C + 1)) q1Impl
  have hk' : C * q ^ k₀ < 1 := by
    rw [lt_inv_comm₀ (pow_pos q0 _) (by linarith), ← one_div, lt_div_iff₀ (pow_pos q0 _)] at hk
    nlinarith [pow_pos q0 k₀]
  have ha : ∀ s J, logHeightLeFinrank_2 v ρ (a s) J ≤ q * ρ := fun s J => by
    rw [logHeightLeFinrank_2]
    rcases h : J.degree with _ | _ | m
    · rw [(degree_eq_zero_iff J).mp h, coeff_zero_eq_constantCoeff_apply, a0]; simpa using (mul_pos q0 hρ).le
    · rw [zero_add, pow_one]; exact mul_le_mul_of_nonneg_right (((a1 s J).2 h).trans (le_max_left ..)) hρ.le
    · rw [pow_succ, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (pow_pos hρ _).le (a1 s J).1).trans ?_) hρ.le
      exact (pow_le_of_le_one hρ.le h1.le (by omega)).trans (le_max_right ..)
  obtain ⟨i₁, I₁, -, m₁⟩ := valuationBound k₀
  refine ⟨C * logHeightLeFinrank_2 v ρ (f i₁) I₁, fun j J => ?_⟩
  obtain ⟨i, I, hI, m⟩ := valuationBound J.degree
  refine (m j J le_rfl).trans (not_lt.mp fun hlt => ?_)
  have n₁ := valueNonneg_55 (v := v) hρ (f i₁) I₁
  have M0 : 0 < logHeightLeFinrank_2 v ρ (f i) I := (mul_nonneg hC n₁).trans_lt hlt
  have key : logHeightLeFinrank_2 v ρ (∑ j, A i j * subst a (f j)) I ≤ C * max (logHeightLeFinrank_2 v ρ (f i₁) I₁) (q ^ k₀ * logHeightLeFinrank_2 v ρ (f i) I) := by
    rw [logHeightLeFinrank_2, map_sum]
    refine infinitePlaceLeLogHeight sumLeMul _ _ (pow_pos hρ _).le (mul_nonneg hC (le_max_of_le_left n₁)) fun l _ => ?_
    refine mulLeAdd_9 sumLeMul hρ (fun L _ => (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hρ.le h1.le)).trans (hA ..))
      fun L hL => cBound_34 sumLeMul hρ a0 ha (le_max_of_le_left n₁) fun L' hL' => ?_
    have e : logHeightLeFinrank_2 v (q * ρ) (f l) L' = q ^ L'.degree * logHeightLeFinrank_2 v ρ (f l) L' := by rw [logHeightLeFinrank_2, logHeightLeFinrank_2, mul_pow]; ring
    rw [e]
    rcases le_total L'.degree k₀ with h | h
    · exact le_max_of_le_left ((mul_le_of_le_one_left (valueNonneg_55 hρ _ _) (pow_le_one₀ q0.le q1Impl.le)).trans (m₁ l L' h))
    · exact le_max_of_le_right (mul_le_mul (pow_le_pow_of_le_one q0.le q1Impl.le h) (m l L' (by omega)) (valueNonneg_55 hρ _ _)
        (pow_pos q0 _).le)
  rw [← hf, mul_max_of_nonneg _ _ hC, ← mul_assoc] at key
  exact (key.trans_lt (max_lt hlt (mul_lt_of_lt_one_left M0 hk'))).false

def Ext (v : AbsoluteValue K ℝ) (ρ c : ℝ) (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : Prop :=
  (∀ J, logHeightLeFinrank_2 v ρ f J ≤ c) ∧ c ≤ logHeightLeFinrank_2 v ρ f I ∧ ∀ J, toLex J < toLex I → logHeightLeFinrank_2 v ρ f J < c

omit [Nontrivial K] [NoZeroDivisors K] in
theorem Ext.mul {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {f g : MvPowerSeries (Fin n) K} {I J : Fin n →₀ ℕ}
    (hf : Ext v ρ b f I) (hg : Ext v ρ c g J) : Ext v ρ (b * c) (f * g) (I + J) := by
  have t : ∀ L, toLex L ≤ toLex (I + J) → ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal L).erase (I, J),
      v (coeff x.1 f * coeff x.2 g) * ρ ^ L.degree < b * c := fun L hL x hx => by
    obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [coeffEqMul_4 f g e]
    rcases lt_or_ge (toLex x.1) (toLex I) with h | h
    · exact (mul_le_mul_of_nonneg_left (hg.1 _) (valueNonneg_55 hρ _ _)).trans_lt (mul_lt_mul_of_pos_right (hf.2.2 _ h) hc)
    rcases lt_or_ge (toLex x.2) (toLex J) with h' | h'
    · exact (mul_le_mul_of_nonneg_right (hf.1 _) (valueNonneg_55 hρ _ _)).trans_lt (mul_lt_mul_of_pos_left (hg.2.2 _ h') hb)
    rw [← e, toLex_add, toLex_add] at hL
    have e1 : toLex x.1 = toLex I := le_antisymm (not_lt.mp fun k => (add_lt_add_of_lt_of_le k h').not_ge hL) h
    have e2 : toLex x.2 = toLex J := le_antisymm (not_lt.mp fun k => (add_lt_add_of_le_of_lt h k).not_ge hL) h'
    exact (ne (Prod.ext (toLex.injective e1) (toLex.injective e2))).elim
  have w := fun L : Fin n →₀ ℕ => (pow_pos hρ L.degree).le
  refine ⟨fun L => mulLeAdd_9 sumLeMul hρ (fun _ _ => hf.1 _) fun _ _ => hg.1 _, not_lt.mp fun h => ?_, fun L hL => ?_⟩
  · have s := sumEqRange_2 sumLeMul _ _ (w _) (mul_pos hb hc) (t _ le_rfl)
    have e := Finset.add_sum_erase _ (fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => coeff x.1 f * coeff x.2 g)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl : (I, J) ∈ Finset.HasAntidiagonal.antidiagonal (I + J))
    have l := mul_le_mul hf.2.1 hg.2.1 hc.le (valueNonneg_55 hρ _ _)
    rw [← coeffEqMul_4 f g (x := (I, J)) rfl, eq_add_neg_of_add_eq e, ← coeff_mul] at l
    have := l.trans (mul_le_mul_of_nonneg_right (sumLeMul _ _) (w _))
    rw [max_mul_of_nonneg _ _ (w _), v.map_neg] at this
    exact (this.trans_lt (max_lt h s)).false
  · rw [logHeightLeFinrank_2, coeff_mul]
    refine sumEqRange_2 sumLeMul _ _ (w _) (mul_pos hb hc) fun x hx => t L hL.le x (Finset.mem_erase.mpr ⟨?_, hx⟩)
    rintro rfl
    exact hL.ne (congrArg toLex (Finset.HasAntidiagonal.mem_antidiagonal.mp hx).symm)

omit hρ in
theorem coeffLeOne_3 {f : MvPowerSeries (Fin n) K} (hf : ∀ ρ, 0 < ρ → ρ < 1 → ∃ c, ∀ I, logHeightLeFinrank_2 v ρ f I ≤ c)
    {P : Polynomial (MvPowerSeries (Fin n) K)} (hP : P.Monic) (hc : ∀ i J, v (coeff J (P.coeff i)) ≤ 1)
    (h0 : P.eval f = 0) (I : Fin n →₀ ℕ) : v (coeff I f) ≤ 1 := by
  have main : ∀ ρ, 0 < ρ → ρ < 1 → logHeightLeFinrank_2 v ρ f I ≤ 1 := fun ρ hρ h1 => not_lt.mp fun hI => by
    have s0 := Real.sqrt_pos.mpr hρ
    have s1 : √ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
    obtain ⟨c, hb⟩ := hf _ s0 s1
    have c0 : 0 < c + 1 := by linarith [(valueNonneg_55 s0 f I).trans (hb I)]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr c0) s1
    have fin : {J | 1 < logHeightLeFinrank_2 v ρ f J}.Finite := (finite_of_degree_le k).subset fun J hJImpl => not_lt.mp fun l : k < J.degree => by
      have e : logHeightLeFinrank_2 v ρ f J = √ρ ^ J.degree * logHeightLeFinrank_2 v √ρ f J := by
        rw [logHeightLeFinrank_2, logHeightLeFinrank_2, mul_left_comm, ← mul_pow, Real.mul_self_sqrt hρ.le]
      have := mul_le_mul ((pow_le_pow_of_le_one s0.le s1.le l.le).trans hk.le) ((hb J).trans (le_add_of_nonneg_right zero_le_one))
        (valueNonneg_55 s0 _ _) (inv_pos.mpr c0).le
      rw [← e, inv_mul_cancel₀ c0.ne'] at this
      exact this.not_gt hJImpl
    obtain ⟨M, hM, m⟩ := Set.exists_max_image _ (logHeightLeFinrank_2 v ρ f) fin ⟨I, hI⟩
    have hM : 1 < logHeightLeFinrank_2 v ρ f M := hM
    obtain ⟨L, hL, l⟩ := Set.exists_min_image {J | logHeightLeFinrank_2 v ρ f M ≤ logHeightLeFinrank_2 v ρ f J} toLex (fin.subset fun J hJImpl => hM.trans_le hJImpl)
      ⟨M, le_refl (logHeightLeFinrank_2 v ρ f M)⟩
    have M0 := one_pos.trans hM
    have E : Ext v ρ (logHeightLeFinrank_2 v ρ f M) f L := ⟨fun J => (le_or_gt (logHeightLeFinrank_2 v ρ f J) 1).elim (·.trans hM.le) (m J), hL,
      fun J hJImpl => not_le.mp fun h => hJImpl.not_ge (l J h)⟩
    have ackIterateSuccApply : ∀ k : ℕ, Ext v ρ (logHeightLeFinrank_2 v ρ f M ^ k) (f ^ k) (k • L) := fun k => by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, zero_smul]
        refine ⟨fun J => ?_, by simp [mvPowerSeriesIdentity_34], fun J hJImpl => ?_⟩
        · rw [mvPowerSeriesIdentity_34]; split_ifs <;> simp
        · rw [mvPowerSeriesIdentity_34, if_neg fun e => hJImpl.ne (congrArg toLex e)]; exact one_pos
      | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul sumLeMul hρ (pow_pos M0 _) M0 E
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h0
    have : _ ≤ v (coeff _ _) * _ := (ackIterateSuccApply P.natDegree).2.1
    rw [eq_neg_of_add_eq_zero_right h0, map_neg, v.map_neg, map_sum] at this
    refine this.not_gt (sumEqRange_2 sumLeMul _ _ (pow_pos hρ _).le (pow_pos M0 _) fun i hi => ?_)
    refine (mulLeAdd_9 sumLeMul hρ (fun J _ => mul_le_one₀ (hc i J) (pow_pos hρ _).le (pow_le_one₀ hρ.le h1.le))
      fun J _ => (ackIterateSuccApply i).1 J).trans_lt ?_
    rw [one_mul]; exact pow_lt_pow_right₀ hM (Finset.mem_range.mp hi)
  have addBound_2 : Filter.Tendsto (fun ρ => logHeightLeFinrank_2 v ρ f I) (nhdsWithin 1 (Set.Iio 1)) (nhds (logHeightLeFinrank_2 v 1 f I)) :=
    ((continuous_const.mul (continuous_pow _)).tendsto 1).mono_left nhdsWithin_le_nhds
  simpa [logHeightLeFinrank_2] using le_of_tendsto addBound_2 (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) fun ρ h => main ρ h.1 h.2)

end PureShimura.distLeAdd.T
