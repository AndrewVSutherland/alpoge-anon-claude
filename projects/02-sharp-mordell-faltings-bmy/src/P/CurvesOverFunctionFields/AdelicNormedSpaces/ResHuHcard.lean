import P.CurvesOverFunctionFields.AdelicNormedSpaces.HuHcard
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal Classical

namespace LeDegreeOfMemSuppMulAddEmodSelfTheory

open Polynomial

theorem xEqY_22 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) : x = y :=
  NNReal.eq (Real.log_injOn_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx)) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy))
    (neg_injective h))

theorem negLtNegLogLtLogLt {x y : ℝ≥0} (hx : x ≠ 0) (h : x < y) : logLeNatAbs y < logLeNatAbs x :=
  neg_lt_neg (Real.log_lt_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx)) h)

theorem powEqMul_6 (x : ℝ≥0) (n : ℤ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by simp [logLeNatAbs, Real.log_zpow]

theorem sumEqSup {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) (s : Finset ℕ) (x : ℕ → Ω)
    (h : Set.InjOn (fun i => b (x i)) s) : b (∑ i ∈ s, x i) = s.sup fun i => b (x i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup s hs fun i => b (x i)
  rw [e]
  refine b.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
  exact lt_of_le_of_ne (e ▸ Finset.le_sup (f := fun i => b (x i)) h1) fun h' =>
    h2 (Finset.mem_singleton.2 (h h1 hj h'))

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem algebraMapIdentity_40 {N : GenElimCondition L t} (g : Ω ≃ₐ[N.1] Ω) (x : L) : g (algebraMap L Ω x) = algebraMap L Ω x :=
  g.commutes ⟨_, N.1.algebraMap_mem (algebraMap L _ x)⟩

theorem logBound_5 (b : FieldPointAbsoluteValueStrictData L t) (x : L) : b.1 (algebraMap L Ω x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (b.2.1 x h).le

theorem aevalIdentity_3 (b : FieldPointAbsoluteValueStrictData L t) (res : ∀ a, b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1) {N : GenElimCondition L t}
    (g : Ω ≃ₐ[N.1] Ω) (hg : b.MatrixAlgCondition g b) {u : Ω} (hu : u ≠ 0) {η : L} (hη : g u = algebraMap L Ω η * u) {h : Ω}
    {n : ℤ} (hn : b.1 h = b.1 (u ^ n)) : b.1 (g h - algebraMap L Ω (η ^ n) * h) < b.1 h := by
  have un := zpow_ne_zero n hu
  have normIff := (Valuation.ne_zero_iff b.1).2 un
  obtain ⟨a, rfl⟩ : ∃ a, h = a * u ^ n := ⟨h / u ^ n, by field_simp⟩
  have h1 : b.1 a = 1 := mul_right_cancel₀ normIff (by rw [← map_mul, hn, one_mul])
  obtain ⟨x, hx⟩ := res a h1.le
  have e1 : g (a * u ^ n) - algebraMap L Ω (η ^ n) * (a * u ^ n) =
      algebraMap L Ω (η ^ n) * (g (a - algebraMap L Ω x) - (a - algebraMap L Ω x)) * u ^ n := by
    rw [map_mul, map_zpow₀, hη, map_sub, algebraMapIdentity_40, mul_zpow, map_zpow₀]
    ring
  rw [e1, hn, map_mul, map_mul]
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 normIff) (mul_lt_one_of_nonneg_of_lt_one_right (logBound_5 b _) zero_le
    (b.1.map_sub_lt ((hg _).symm.trans_lt hx) hx))

theorem powEquivInProof {b : FieldPointAbsoluteValueStrictData L t} {N : GenElimCondition L t} {g : Ω ≃ₐ[N.1] Ω} (hg : b.MatrixAlgCondition g b) (k : ℕ) :
    b.MatrixAlgCondition (g ^ k : Ω ≃ₐ[N.1] Ω) b := by
  induction k with
  | zero => exact fun a => rfl
  | succ k ih => exact fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← hg, ← ih]

theorem existsHsSym (hb : ElimInrCondition L t) {N : GenElimCondition L t} (g : Ω ≃ₐ[N.1] Ω) (a : Ω) : ∃ m, 0 < m ∧ (g ^ m) a = a := by
  have := hb.alg
  obtain ⟨p, p0, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := L⟮t⟯) a).tower_top N.1
  obtain ⟨i, j, hij, e⟩ := (p.rootSet_finite Ω).exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (g ^ k) a)
    fun k => mem_rootSet.2 ⟨p0, by rw [aeval_algHom_apply, hp, map_zero]⟩
  refine ⟨j - i, by omega, (g ^ i).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
  exact e.symm

theorem algebraMapIdentity_95 (hU : ArithmeticCondition_332) (hJImpl : ReadConditionCondition_6) (hb : ElimInrCondition L t) (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) {u : Ω} {e : ℕ}
    (he : 0 < e) (hw : u ^ e ∈ N.1) (hu : e * logLeNatAbs (b.1 u) = b.mvPolynomialIdentity N) {ζ : L} (hζ : ζ ^ e = 1) :
    ∃ γ : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ b ∧ γ u = algebraMap L Ω ζ * u := by
  have := hb.alg
  have := hb.closed
  obtain ⟨h0, -, hi⟩ := hU L Ω t hb N b
  have ul : logLeNatAbs (b.1 u) ≠ 0 := fun h => h0.ne (by rw [← hu, h, mul_zero])
  have u0 : b.1 u ≠ 0 := fun h => ul (by rw [h, valueEqZero_57])
  have key : ∀ q : N.1[X], b.1 (aeval (algebraMap L Ω ζ * u) q) = b.1 (aeval u q) := fun q => by
    have hm : (X ^ e - C (⟨_, hw⟩ : N.1)).Monic := monic_X_pow_sub_C _ he.ne'
    have red : ∀ y : Ω, y ^ e = u ^ e → b.1 y = b.1 u → b.1 (aeval y q) = (q %ₘ (X ^ e - C ⟨_, hw⟩)).support.sup
        fun i => b.1 ((q %ₘ (X ^ e - C ⟨_, hw⟩)).coeff i : N.1) * b.1 u ^ i := fun y h1 h2 => by
      have hd := degree_modByMonic_lt q hm
      rw [← aeval_modByMonic_eq_self_of_root (q := X ^ e - C ⟨_, hw⟩) (by simp [h1])]
      rw [degree_X_pow_sub_C he] at hd
      generalize q %ₘ (X ^ e - C ⟨_, hw⟩) = r at hd
      rw [aeval_def, eval₂_eq_sum, Polynomial.sum, sumEqSup] <;> simp only [map_mul, map_pow, h2]
      · rfl
      intro i h3 j h4 h5
      have c : ∀ i ∈ r.support, i < e ∧ ∃ n : ℤ, logLeNatAbs (b.1 (algebraMap N.1 Ω (r.coeff i)) * b.1 u ^ i) =
          (n * e + i) * logLeNatAbs (b.1 u) := fun i h => by
        obtain ⟨n, hn⟩ := hi _ (r.coeff i).2
        refine ⟨by exact_mod_cast (le_degree_of_mem_supp i h).trans_lt hd, n, ?_⟩
        rw [mulBoundInProof_5 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (mem_support_iff.1 h))) (pow_ne_zero _ u0),
          subEqCard_2, add_mul, mul_assoc, hu, ← hn]
        rfl
      obtain ⟨a1, n, a2⟩ := c i h3
      obtain ⟨a3, m, a4Impl⟩ := c j h4
      have h6Impl : n * e + i = m * e + j := by
        exact_mod_cast mul_right_cancel₀ ul (a2.symm.trans ((congrArg logLeNatAbs h5).trans a4Impl))
      have h7 : (i : ℤ) % e = j % e := by rw [← Int.mul_add_emod_self_right n, h6Impl, Int.mul_add_emod_self_right]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h7
      omega
    rw [red u rfl rfl, red _ (by rw [mul_pow, ← map_pow, hζ, map_one, one_mul]) (by
      rw [map_mul, b.2.1 ζ (ne_zero_pow he.ne' (hζ ▸ one_ne_zero)), one_mul])]
  have alg : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
  have : IsAlgClosure N.1 Ω := ⟨hb.closed, alg⟩
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (K := N.1) (x := algebraMap L Ω ζ * u) (alg.isAlgebraic u)
    ((Valuation.zero_iff b.1).1 (by rw [key, minpoly.aeval, map_zero]))
  have gt : g t = t := g.commutes ⟨_, N.1.algebraMap_mem ⟨t, mem_adjoin_simple_self L t⟩⟩
  let b' : FieldPointAbsoluteValueStrictData L t := ⟨b.1.comap g.toRingEquiv.toRingHom, fun a ha => (congrArg b.1 (algebraMapIdentity_40 g a)).trans (b.2.1 a ha),
    b.2.2.imp (fun h => (congrArg (fun x => logLeNatAbs (b.1 x)) gt).trans h) fun ⟨c, h⟩ =>
      ⟨c, (congrArg (fun x => logLeNatAbs (b.1 x)) (show g _ = _ by rw [map_sub, gt, algebraMapIdentity_40])).trans h⟩⟩
  have f1 := N.2
  have f2 := adjoin.finiteDimensional (alg.isAlgebraic u).isIntegral
  let N₁ : GenElimCondition L t := ⟨restrictScalars L⟮t⟯ N.1⟮u⟯, Module.Finite.trans (R := L⟮t⟯) N.1 N.1⟮u⟯⟩
  obtain ⟨δ, hδ⟩ := hJImpl L Ω t hb N₁ b b' fun a ha => by
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff N.1 a).1 ha
    change _ = b.1 (g _)
    rw [map_div₀ g, ← aeval_algHom_apply, ← aeval_algHom_apply, hg, map_div₀, map_div₀, key, key]
  refine ⟨g * AlgEquiv.ofRingEquiv (R := N.1) (f := δ.symm.toRingEquiv) fun x =>
    δ.symm.commutes ⟨x, N.1⟮u⟯.algebraMap_mem x⟩,
    fun a => ((hδ (δ.symm a)).trans (congrArg b.1 (δ.apply_symm_apply a))).symm, ?_⟩
  exact (congrArg g (δ.symm.commutes ⟨u, mem_adjoin_simple_self N.1 u⟩)).trans hg

end LeDegreeOfMemSuppMulAddEmodSelfTheory

open LeDegreeOfMemSuppMulAddEmodSelfTheory in
theorem resHuHcard : NumberFieldMvPolynomialCondition_11 := by
  intro hC hL hR hU hJImpl L Ω _ _ _ t hb N N' b w hw hwu
  have res := huHcard hC hR L Ω t hb b
  have := hb.char
  have := hb.isAlgClosedInProof_2
  have := hb.closed
  have : Normal L⟮t⟯ Ω := normal_iff.2 fun x => ⟨(hb.alg.isAlgebraic x).isIntegral, hb.closed.splits _⟩
  have f1 := N.2
  have f2 := N'.2
  obtain ⟨M, hM, -, overSpec⟩ := hL L Ω t hb ⟨N.1 ⊔ N'.1, inferInstance⟩ ∅
  have h1 : N.1 ≤ M.1 := le_sup_left.trans hM
  have h2 : N'.1 ≤ M.1 := le_sup_right.trans hM
  obtain ⟨m0, -, auxTerm⟩ := hU L Ω t hb M b
  have n0 := (hU L Ω t hb N b).1
  obtain ⟨e, he⟩ := auxTerm w (h1 hw)
  have e0 : (0 : ℝ) < e := pos_of_mul_pos_left (he ▸ hwu ▸ n0) m0.le
  lift e to ℕ using by exact_mod_cast e0.le
  rw [Int.cast_natCast] at he e0
  have e1 : 0 < e := by exact_mod_cast e0
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w e1
  have : NeZero (e : L) := ⟨by exact_mod_cast e1.ne'⟩
  have : NeZero e := ⟨e1.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L e
  rw [map_pow, subEqCard_2] at he hwu
  rw [← mul_left_cancel₀ e0.ne' he] at m0 auxTerm
  have bu : b.1 u ≠ 0 := fun h => m0.ne' (by rw [h, valueEqZero_57])
  have u0 := (Valuation.ne_zero_iff _).1 bu
  obtain ⟨γ, g1, g2⟩ := algebraMapIdentity_95 hU hJImpl hb N b e1 hw hwu hζ.pow_eq_one
  have val : ∀ h ∈ M.1, h ≠ 0 → ∃ n : ℤ, b.1 h = b.1 (u ^ n) := fun h hh h0 =>
    (auxTerm h hh).imp fun n hn => xEqY_22 ((Valuation.ne_zero_iff _).2 h0)
      ((Valuation.ne_zero_iff _).2 (zpow_ne_zero n u0)) (by rw [hn, map_zpow₀, powEqMul_6])
  have gMemA : ∀ g : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition g b → g u = u → ∀ a ∈ M.1, g a = a := fun g k1Impl k2Impl a ha => by
    by_contra h
    have h0 := sub_ne_zero.2 h
    obtain ⟨n, hn⟩ := val _ (sub_mem (normal_iff_forall_map_le'.1 overSpec.to_normal (g.restrictScalars L⟮t⟯)
      ⟨a, ha, rfl⟩) ha) h0
    obtain ⟨m, k3, k4⟩ := existsHsSym hb g a
    have k5 : ∀ i : ℕ, (g ^ i) u = algebraMap L Ω 1 * u := fun i => by
      rw [map_one, one_mul, AlgEquiv.coe_pow]
      exact Function.iterate_fixed k2Impl i
    have k6 := b.1.map_sum_lt (s := Finset.range m) ((Valuation.ne_zero_iff _).2 h0) fun i _ =>
      aevalIdentity_3 b res _ (powEquivInProof k1Impl i) u0 (k5 i) hn
    simp only [one_zpow, map_one, one_mul, map_sub, ← AlgEquiv.mul_apply, ← pow_succ] at k6
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub fun i => (g ^ i) a, k4, pow_zero, AlgEquiv.one_apply, sub_self,
      zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul,
      ← map_natCast (algebraMap L Ω), b.2.1 _ (by exact_mod_cast k3.ne'), one_mul] at k6
    exact k6.false
  have finrankEqSubmodule : ∀ k : ℕ, (γ ^ k) u = algebraMap L Ω ζ ^ k * u := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, algebraMapIdentity_40, g2, pow_succ, mul_assoc]
  have hζ' := hζ.map_of_injective (algebraMap L Ω).injective
  refine ⟨e, u, ζ, γ, e1, rfl, hζ, g1, g2, fun a ha => gMemA _ (powEquivInProof g1 e) (by rw [finrankEqSubmodule, hζ'.pow_eq_one, one_mul]) a
    (h2 ha), fun a ha => auxTerm a (h2 ha), fun g hg => ?_, fun a ha hfix s hs => ?_⟩
  · obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one (ξ := g u / u) (by
      rw [div_pow, ← map_pow, show g (u ^ e) = u ^ e from g.commutes ⟨_, hw⟩, div_self (pow_ne_zero _ u0)])
    refine ⟨j, fun a ha => ?_⟩
    have := gMemA ((γ ^ j)⁻¹ * g) (fun a => by
      rw [hg a, powEquivInProof g1 j (((γ ^ j)⁻¹ * g) a), ← AlgEquiv.mul_apply, mul_inv_cancel_left])
      ((γ ^ j).injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, finrankEqSubmodule, hj, div_mul_cancel₀ _ u0])) a (h2 ha)
    conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
  · have u1 : b.1 u < 1 := lt_of_not_ge fun h => (negLeNegIffLogLeLogLe one_pos h).not_gt (by rwa [valueEqZero_15])
    have step : ∀ h ∈ M.1, γ h = h → ∃ a' ∈ N.1, b.1 (h - a') ≤ b.1 h * b.1 u := fun h hh hf => by
      rcases eq_or_ne h 0 with rfl | h0
      · exact ⟨0, zero_mem _, by simp⟩
      have b0Impl := (Valuation.ne_zero_iff b.1).2 h0
      obtain ⟨n, hn⟩ := val h hh h0
      have k1Impl := aevalIdentity_3 b res γ g1 u0 g2 hn
      obtain ⟨m, rfl⟩ := (hζ.zpow_eq_one_iff_dvd n).1 (by_contra fun k2Impl => by
        rw [hf, ← one_sub_mul, ← map_one (algebraMap L Ω), ← map_sub, map_mul,
          b.2.1 _ (sub_ne_zero.2 (Ne.symm k2Impl)), one_mul] at k1Impl
        exact k1Impl.false)
      have un := zpow_ne_zero (e * m) u0
      obtain ⟨c, hc⟩ := res (h / u ^ (e * m)) (by rw [map_div₀, hn]; exact div_self_le_one _)
      have k3 : algebraMap L Ω c * u ^ (e * m) ∈ N.1 :=
        mul_mem (N.1.algebraMap_mem (algebraMap L _ c)) (by rw [zpow_mul, zpow_natCast]; exact zpow_mem hw m)
      refine ⟨_, k3, ?_⟩
      have k4 : b.1 (h - algebraMap L Ω c * u ^ (e * m)) < b.1 h := by
        rw [← div_mul_cancel₀ h un, ← sub_mul, div_mul_cancel₀ h un, map_mul, ← hn]
        exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 b0Impl) hc
      rcases eq_or_ne (h - algebraMap L Ω c * u ^ (e * m)) 0 with k5 | k5
      · simp [k5]
      obtain ⟨n', hn'⟩ := val _ (sub_mem hh (h1 k3)) k5
      rw [hn, hn', map_zpow₀, map_zpow₀] at k4 ⊢
      rw [← zpow_add_one₀ bu]
      exact zpow_le_zpow_right_of_le_one₀ (pos_iff_ne_zero.2 bu) u1.le
        ((zpow_lt_zpow_iff_right_of_lt_one₀ (pos_iff_ne_zero.2 bu) u1).1 k4)
    have all : ∀ k : ℕ, ∃ a' ∈ N.1, b.1 (a - a') ≤ b.1 a * b.1 u ^ k := fun k => by
      induction k with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | succ k ih =>
        obtain ⟨a', k1Impl, k2Impl⟩ := ih
        obtain ⟨a'', k3, k4⟩ := step _ (sub_mem (h2 ha) (h1 k1Impl)) (by
          rw [map_sub, hfix, show γ a' = a' from γ.commutes ⟨_, k1Impl⟩])
        refine ⟨a' + a'', add_mem k1Impl k3, ?_⟩
        rw [← sub_sub, pow_succ, ← mul_assoc]
        exact k4.trans (mul_le_mul_left k2Impl _)
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hs (add_pos_of_nonneg_of_pos (zero_le (a := b.1 a))
      one_pos)) u1
    obtain ⟨a', k1Impl, k2Impl⟩ := all k
    refine ⟨a', k1Impl, k2Impl.trans_lt (lt_of_le_of_lt ?_ ((lt_div_iff₀' (by positivity)).1 hk))⟩
    exact mul_le_mul_left le_self_add _

end Arithmetic.FunctionFieldCurves
